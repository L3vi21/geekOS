/*
 * Physical memory allocation
 * Copyright (c) 2001,2003,2004 David H. Hovemeyer <daveho@cs.umd.edu>
 * Copyright (c) 2003,2013,2014 Jeffrey K. Hollingsworth <hollings@cs.umd.edu>
 *
 * All rights reserved.
 *
 * This code may not be resdistributed without the permission of the copyright holders.
 * Any student solutions using any of this code base constitute derviced work and may
 * not be redistributed in any form.  This includes (but is not limited to) posting on
 * public forums or web sites, providing copies to (past, present, or future) students
 * enrolled in similar operating systems courses the University of Maryland's CMSC412 course.
 *
 * $Revision: 1.45 $
 *
 */

#include <geekos/defs.h>
#include <geekos/ktypes.h>
#include <geekos/kassert.h>
#include <geekos/kthread.h>
#include <geekos/bootinfo.h>
#include <geekos/gdt.h>
#include <geekos/user.h>
#include <geekos/screen.h>
#include <geekos/int.h>
#include <geekos/malloc.h>
#include <geekos/string.h>
#include <geekos/paging.h>
#include <geekos/mem.h>
#include <geekos/smp.h>
#include <geekos/projects.h>

struct Page *g_pageList;
uint_t g_freePageCount = 0;
bool debugFreeList = false;
static unsigned int s_clockHand = 0;
static struct Page_List s_freeList;
int unsigned g_numPages;

extern int debugFaults;
#define Debug(args...) \
    if (debugFaults)   \
    Print(args)

static void Add_Page_Range(ulong_t start, ulong_t end, int flags)
{
    ulong_t addr;

    KASSERT(Is_Page_Multiple(start));
    KASSERT(Is_Page_Multiple(end));
    KASSERT(start < end);

    for (addr = start; addr < end; addr += PAGE_SIZE)
    {
        struct Page *page = Get_Page(addr);

        page->flags = flags;

        if (flags == PAGE_AVAIL)
        {
            Unchecked_Add_To_Back_Of_Page_List(&s_freeList, page);
            ++g_freePageCount;
        }
        else
        {
            Set_Next_In_Page_List(page, 0);
            Set_Prev_In_Page_List(page, 0);
        }

        page->clock = 0;
        page->vaddr = 0;
        page->context = NULL;
        page->entry = 0;
    }
}

static void *Alloc_Page_Frame(void)
{
    struct Page *page = Remove_From_Front_Of_Page_List(&s_freeList);
    void *addr = 0;

    if (page)
    {
        KASSERT(!(page->flags & PAGE_ALLOCATED));
        KASSERT(!(page->flags & PAGE_PAGEABLE));

        page->flags |= PAGE_ALLOCATED;
        g_freePageCount--;

        addr = (void *)Get_Page_Address(page);
        memset(addr, 0, PAGE_SIZE);
    }
    return addr;
}

/*
 * Choose a page to evict.
 */
static struct Page *Find_Page_To_Page_Out(void)
{
    unsigned int i;

    for (i = 0; i < g_numPages * 2; i++)
    {
        struct Page *p = &g_pageList[s_clockHand];

        if ((p->flags & PAGE_ALLOCATED) &&
            (p->flags & PAGE_PAGEABLE) &&
            p->entry != NULL)
        {
            if (!p->entry->accessed)
                return p;

            p->entry->accessed = 0;
        }

        s_clockHand = (s_clockHand + 1) % g_numPages;
    }

    for (i = 0; i < g_numPages; i++)
    {
        struct Page *p = &g_pageList[i];

        if ((p->flags & PAGE_ALLOCATED) &&
            (p->flags & PAGE_PAGEABLE) &&
            p->entry != NULL)
        {
            s_clockHand = (i + 1) % g_numPages;
            return p;
        }
    }

    return NULL;
}

void Lock_Page(struct Page *page)
{
    KASSERT(page->flags & PAGE_ALLOCATED);
    KASSERT(!(page->flags & PAGE_LOCKED));
    page->flags |= (PAGE_LOCKED);
}

void Unlock_Page(struct Page *page)
{
    if (!(page->flags & PAGE_ALLOCATED))
    {
        page->entry = 0;
        page->context = (void *)0xbad10000;

        if (debugFreeList)
            Add_To_Back_Of_Page_List(&s_freeList, page);
        else
            Unchecked_Add_To_Back_Of_Page_List(&s_freeList, page);

        g_freePageCount++;
    }
    page->flags &= ~(PAGE_LOCKED);
}

/**
 * Allocate a page of pageable physical memory, to be mapped
 * into a user address space.
 */
static void *Alloc_Or_Reclaim_Page(pte_t *entry, ulong_t vaddr,
                                   bool pinnedPage)
{
    void *paddr = 0;
    struct Page *page = 0;
    bool gotFreshPage = false;

    KASSERT(Interrupts_Enabled());
    KASSERT(Is_Page_Multiple(vaddr));

    paddr = Alloc_Page_Frame();
    if (paddr != 0)
    {
        gotFreshPage = true;
    }

    if (gotFreshPage)
    {
        page = Get_Page((ulong_t)paddr);
        KASSERT(page != NULL);
        KASSERT((page->flags & PAGE_PAGEABLE) == 0);
    }
    else
    {
        Debug("About to hunt for a page to page out\n");
        page = Find_Page_To_Page_Out();
        KASSERT(page != NULL);
        KASSERT(page->flags & PAGE_PAGEABLE);

        paddr = (void *)Get_Page_Address(page);
        Debug("Selected page at addr %p (age = %d)\n", paddr, page->clock);

        page->flags &= ~(PAGE_PAGEABLE);

        Debug("locking page at %p for writing\n", paddr);
        Lock_Page(page);

        pte_t *oldEntry = page->entry;
        ulong_t oldVaddr = page->vaddr;
        struct User_Context *oldContext = page->context;

        if (oldContext != NULL)
        {
            if (Is_Mmaped_Page(oldContext, oldVaddr))
            {

                Write_Out_Mmaped_Page(oldContext, oldVaddr);
            }
            else
            {
                int pagefileIndex = Find_Space_On_Paging_File();

                if (pagefileIndex < 0)
                {
                    Unlock_Page(page);
                    Print("PANIC: No space on paging file!\n");
                    KASSERT(false);
                    return NULL;
                }

                Debug("Writing page at %p (vaddr=%p) to paging file slot %d\n",
                      paddr, (void *)oldVaddr, pagefileIndex);

                Write_To_Paging_File(paddr, oldVaddr, pagefileIndex);

                oldEntry->present = 0;
                oldEntry->kernelInfo = KINFO_PAGE_ON_DISK;
                oldEntry->pageBaseAddr = pagefileIndex;

                oldContext->numPagesInMemory--;
                Debug("Page evicted: old context now has %d pages in memory\n",
                      oldContext->numPagesInMemory);
            }
        }

        Unlock_Page(page);

        Flush_TLB();
    }

    if (pinnedPage)
    {
        page->flags &= ~(PAGE_PAGEABLE);
        page->entry = NULL;
        page->vaddr = 0;
        page->context = NULL;
    }
    else
    {
        page->flags |= PAGE_PAGEABLE;
        page->entry = entry;
        if (entry != NULL)
        {
            page->entry->kernelInfo = 0;
        }
        page->vaddr = vaddr;
        page->context = CURRENT_THREAD->userContext;
        KASSERT(page->flags & PAGE_ALLOCATED);
    }

    return paddr;
}

void *Alloc_Page(void)
{
    return Alloc_Or_Reclaim_Page(NULL, 0, true);
}

void *Alloc_Pageable_Page(pte_t *entry, ulong_t vaddr)
{
    return Alloc_Or_Reclaim_Page(entry, vaddr, false);
}

extern char end;

void Init_Mem(struct Boot_Info *bootInfo)
{
    if (!bootInfo->memSizeKB)
    {
        int i;

        for (i = 0; i < bootInfo->numMemRegions; i++)
        {
            if ((bootInfo->memRegions[i].baseAddr_low == 0x100000) &&
                (bootInfo->memRegions[i].type == 1))
            {
                bootInfo->memSizeKB =
                    bootInfo->memRegions[i].length_low / 1024;
            }
        }
        bootInfo->memSizeKB += 0x1000;
    }

    ulong_t numPages = bootInfo->memSizeKB >> 2;
    ulong_t endOfMem = numPages * PAGE_SIZE;
    unsigned numPageListBytes = sizeof(struct Page) * numPages;
    ulong_t pageListAddr;
    ulong_t kernEnd;
    ulong_t pageListEnd;

    KASSERT(bootInfo->memSizeKB > 0);

    Init_GDT(0);

    pageListAddr = (HIGHMEM_START + KERNEL_HEAP_SIZE);
    if (pageListAddr >= endOfMem)
    {
        Print("there is no memory for the page list.  physical memory is too small for the heap %u, bytes after %u. endOfMem=%lu .",
              KERNEL_HEAP_SIZE, HIGHMEM_START, endOfMem);
        KASSERT0(pageListAddr < endOfMem,
                 "there is no memory for the page list.  physical memory is too small for the heap.");
    }
    g_pageList = (struct Page *)pageListAddr;
    pageListEnd = Round_Up_To_Page(pageListAddr + numPageListBytes);

    memset((void *)g_pageList, '\0',
           (pageListEnd - (ulong_t)g_pageList));

    kernEnd = Round_Up_To_Page((int)&end);
    g_numPages = numPages;

    KASSERT(kernEnd < ISA_HOLE_START);

    KASSERT0(kernEnd < 0x9c000,
             "kernel encroaches EBDA; reduce code or globals.");

    KASSERT(ISA_HOLE_END == KERN_THREAD_OBJ);
    KASSERT(KERN_STACK == KERN_THREAD_OBJ + PAGE_SIZE);

    Print("BSS = %x\n", (int)&BSS_END);
    Print("start kern info = %x\n", bootInfo->startKernInfo);
    KASSERT0(((int)&BSS_END) < bootInfo->startKernInfo,
             "end of kernel BSS segment is after the start of, need a smaller kernel");

    Add_Page_Range(0, PAGE_SIZE, PAGE_UNUSED);
    Add_Page_Range(PAGE_SIZE, KERNEL_START_ADDR, PAGE_AVAIL);
    Add_Page_Range(KERNEL_START_ADDR, kernEnd, PAGE_KERN);
    Add_Page_Range(kernEnd, ISA_HOLE_START, PAGE_AVAIL);
    Add_Page_Range(ISA_HOLE_START, ISA_HOLE_END, PAGE_HW);
    Add_Page_Range(ISA_HOLE_END, HIGHMEM_START, PAGE_ALLOCATED);
    Add_Page_Range(HIGHMEM_START, HIGHMEM_START + KERNEL_HEAP_SIZE,
                   PAGE_HEAP);
    Add_Page_Range(pageListAddr, pageListEnd, PAGE_KERN);
    if (pageListEnd > endOfMem)
    {
        KASSERT0(pageListEnd < endOfMem,
                 "there is no memory after the page list.  physical memory is too small.");
    }
    Add_Page_Range(pageListEnd, endOfMem, PAGE_AVAIL);

    Init_Heap(HIGHMEM_START, KERNEL_HEAP_SIZE);

    Print("%uKB memory detected, %u pages in freelist, %d bytes in kernel heap\n",
          bootInfo->memSizeKB, g_freePageCount, KERNEL_HEAP_SIZE);
}

/*
 * Initialize the .bss section of the kernel executable image.
 */
void Init_BSS(void)
{
    extern char BSS_START, BSS_END;
    memset(&BSS_START, '\0', &BSS_END - &BSS_START);
}

/*
 * Free a page of physical memory.
 */
void Free_Page(void *pageAddr)
{
    ulong_t addr = (ulong_t)pageAddr;
    struct Page *page;

    KASSERT(addr < (g_numPages << 12));
    KASSERT(Is_Page_Multiple(addr));

    page = Get_Page(addr);
    KASSERT(page);

    memset(pageAddr, 0, PAGE_SIZE);

    KASSERT(page->flags & PAGE_ALLOCATED);

    page->flags &= ~PAGE_ALLOCATED;

    if (page->flags & PAGE_LOCKED)
    {
        page->entry = 0;
        page->context = NULL;
    }
    else
    {
        page->flags &= ~PAGE_PAGEABLE;
        Unlock_Page(page);
    }
}
