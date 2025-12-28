/*
 * Paging (virtual memory) support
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
 * $Revision: 1.56 $
 *
 */

#include <geekos/string.h>
#include <geekos/int.h>
#include <geekos/idt.h>
#include <geekos/kthread.h>
#include <geekos/kassert.h>
#include <geekos/screen.h>
#include <geekos/mem.h>
#include <geekos/malloc.h>
#include <geekos/blockdev.h>
#include <geekos/gdt.h>
#include <geekos/segment.h>
#include <geekos/user.h>
#include <geekos/vfs.h>
#include <geekos/crc32.h>
#include <geekos/paging.h>
#include <geekos/errno.h>
#include <geekos/projects.h>
#include <geekos/smp.h>

#include <libc/mmap.h>

/* ----------------------------------------------------------------------
 * Public data
 * ---------------------------------------------------------------------- */

/* ----------------------------------------------------------------------
 * Private functions/data
 * ---------------------------------------------------------------------- */

#define SECTORS_PER_PAGE (PAGE_SIZE / SECTOR_SIZE)
#define VM_FLAG_MASK (VM_WRITE | VM_USER | VM_NOCACHE)
#define BASE_ADDR_FOR_APIC 0xFEE00000u
#define USER_VM_START 0x80000000
#define BASE_ADDR_FOR_IO_APIC 0xFEC00000u
extern unsigned int g_numPages;
static pde_t *kern_page_dir;

/*
 * flag to indicate if debugging paging code
 */
int debugFaults = 0;
#define Debug(args...) \
    if (debugFaults)   \
    Print(args)

/* const because we do not expect any caller to need to
   modify the kernel page directory */
const pde_t *Kernel_Page_Dir(void)
{
    KASSERT(kern_page_dir != 0);
    KASSERT(kern_page_dir != NULL);
    return kern_page_dir;
}

static struct Paging_Device *s_DevicePagingKeeper = NULL;

static Spin_Lock_t s_free_space_spin_lock;
static int *s_bitMapPaging = NULL;

static int s_numberOfDiskPaging = 0;

/*
 * Print diagnostic information for a page fault.
 */
static void Print_Fault_Info(uint_t address, faultcode_t faultCode)
{
    extern uint_t g_freePageCount;
    struct Kernel_Thread *current = get_current_thread(0); /* informational, could be incorrect with low probability */

    if (current)
    {
        Print("Pid %d: (%p/%s)", current->pid, current,
              current->threadName);
    }
    Print("\n Page Fault received, at address %p (%d pages free)\n",
          (void *)address, g_freePageCount);
    if (faultCode.protectionViolation)
        Print("   Protection Violation, ");
    else
        Print("   Non-present page, ");
    if (faultCode.writeFault)
        Print("Write Fault, ");
    else
        Print("Read Fault, ");
    if (faultCode.userModeFault)
        Print("in User Mode\n");
    else
        Print("in Supervisor Mode\n");
}

union type_pun_workaround
{
    faultcode_t faultCode;
    ulong_t errorCode;
};

void Flush_TLB_Entry(ulong_t vaddr)
{
    __asm__ __volatile__("invlpg (%0)" ::"r"(vaddr) : "memory");
}

/*static*/ void Page_Fault_Handler(struct Interrupt_State *state)
{
    KASSERT(!Interrupts_Enabled());

    ulong_t faultingAddr = Get_Page_Fault_Address();
    union type_pun_workaround pun;
    pun.errorCode = state->errorCode;
    faultcode_t code = pun.faultCode;

    Debug("PF @ %lx\n", faultingAddr);

    /* Reject APIC and IOAPIC range faults */
    if (faultingAddr > 0xF0000000 && faultingAddr < 0xFEC01000)
    {
        Print("PF in APIC/IOAPIC!\n");
        goto pf_error;
    }

    struct Kernel_Thread *kt = get_current_thread(0);
    struct User_Context *u = kt ? kt->userContext : NULL;

    /* Kernel faults or no user context → fatal */
    if (!code.userModeFault || u == NULL)
        goto pf_error;

    /* User address sanity */
    if (faultingAddr < USER_VM_START || faultingAddr >= 0xF0000000)
        goto pf_error;

    ulong_t pageVAddr = Round_Down_To_Page(faultingAddr);

    pde_t *pdir = u->pageDir;
    pde_t *pde = &pdir[PAGE_DIRECTORY_INDEX(faultingAddr)];
    pte_t *ptable = pde->present ? (pte_t *)((ulong_t)pde->pageTableBaseAddr << PAGE_POWER) : NULL;
    pte_t *pte = (ptable ? &ptable[PAGE_TABLE_INDEX(faultingAddr)] : NULL);

    /* ===========================
       1) Demand-Zero Stack Growth
       =========================== */
    {
        ulong_t rel = faultingAddr - USER_VM_START;
        ulong_t relPage = Round_Down_To_Page(rel);

        if (relPage == u->lowestPageOfStack - PAGE_SIZE)
        {

            Enable_Interrupts();
            void *newPhys = Alloc_Pageable_Page(NULL, pageVAddr);
            Disable_Interrupts();

            if (newPhys == NULL)
                goto pf_error;

            /* Create page table if needed */
            if (!pde->present)
            {
                pte_t *newPT = (pte_t *)Alloc_Page();
                if (newPT == NULL)
                {
                    Free_Page(newPhys);
                    goto pf_error;
                }
                memset(newPT, 0, PAGE_SIZE);

                pde->present = 1;
                pde->flags = VM_USER | VM_WRITE;
                pde->pageTableBaseAddr = ((ulong_t)newPT >> PAGE_POWER);
                ptable = newPT;
            }

            pte = &ptable[PAGE_TABLE_INDEX(faultingAddr)];
            memset(pte, 0, sizeof(pte_t));
            pte->present = 1;
            pte->flags = VM_USER | VM_WRITE;
            pte->pageBaseAddr = ((ulong_t)newPhys) >> PAGE_POWER;

            struct Page *p = Get_Page((ulong_t)newPhys);
            if (p)
            {
                p->vaddr = pageVAddr;
                p->entry = pte;
                p->context = u;
            }

            u->lowestPageOfStack -= PAGE_SIZE;
            u->numPagesInMemory++;

            memset(newPhys, 0, PAGE_SIZE);
            Flush_TLB_Entry(pageVAddr);
            return;
        }
    }

    /* ===========================
         2) Swap-In of Disk Pages
       =========================== */
    if (pte && !pte->present &&
        (pte->kernelInfo & KINFO_PAGE_ON_DISK))
    {
        int index = pte->pageBaseAddr;
        if (index < 0)
            goto pf_error;

        Enable_Interrupts();
        void *newPhys = Alloc_Pageable_Page(pte, pageVAddr);
        Disable_Interrupts();

        if (!newPhys)
            goto pf_error;

        struct Page *pg = Get_Page((ulong_t)newPhys);
        if (pg)
        {
            pg->flags &= ~PAGE_PAGEABLE;
            Lock_Page(pg);
        }

        Read_From_Paging_File(newPhys, pageVAddr, index);

        if (pg)
        {
            Unlock_Page(pg);
            pg->flags |= PAGE_PAGEABLE;
        }

        pte->present = 1;
        pte->kernelInfo &= ~KINFO_PAGE_ON_DISK;
        pte->pageBaseAddr = ((ulong_t)newPhys) >> PAGE_POWER;

        if (pg)
        {
            pg->vaddr = pageVAddr;
            pg->entry = pte;
            pg->context = u;
        }

        Free_Space_On_Paging_File(index);

        u->numPagesInMemory++;
        Flush_TLB_Entry(pageVAddr);
        return;
    }

pf_error:
    Print("Unexpected Page Fault received\n");
    Print_Fault_Info(faultingAddr, code);
    Dump_Interrupt_State(state);

    KASSERT0(code.userModeFault == 1,
             "Unhandled kernel PF — fatal");

    Enable_Interrupts();
    Exit(-1);
}

void Identity_Map_Page(pde_t *pd, unsigned int addr, int flags)
{
    KASSERT(pd);
    KASSERT(Is_Page_Multiple(addr));

    int mask = flags & VM_FLAG_MASK;
    pde_t *pde = &pd[PAGE_DIRECTORY_INDEX(addr)];

    if (!pde->present)
    {
        pte_t *table = (pte_t *)Alloc_Page();
        memset(table, 0, PAGE_SIZE);

        pde->present = 1;
        pde->flags = mask;
        pde->pageTableBaseAddr = ((ulong_t)table) >> PAGE_POWER;
    }

    pte_t *table = (pte_t *)(pde->pageTableBaseAddr << PAGE_POWER);
    pte_t *pte = &table[PAGE_TABLE_INDEX(addr)];

    if (!pte->present)
    {
        memset(pte, 0, sizeof(*pte));
        pte->present = 1;
        pte->flags = mask;
        pte->pageBaseAddr = addr >> PAGE_POWER;
        pte->globalPage = (mask & VM_USER) ? 0 : 1;
    }
    else
    {
        pte->flags |= mask;
    }
}

/* ----------------------------------------------------------------------
 * Public functions
 * ---------------------------------------------------------------------- */

/*
 * Initialize virtual memory by building page tables
 * for the kernel and physical memory.
 */
void Init_VM(struct Boot_Info *bootInfo)
{
    ulong_t addr;
    ulong_t physMemTop;
    int vmFlags = VM_WRITE | VM_USER;
    (void)bootInfo;
    KASSERT(kern_page_dir == 0);
    KASSERT(kern_page_dir == NULL);
    kern_page_dir = (pde_t *)Alloc_Page();
    KASSERT(kern_page_dir != 0);
    KASSERT(kern_page_dir != NULL);
    memset(kern_page_dir, 0, PAGE_SIZE);
    physMemTop = ((ulong_t)g_numPages) << PAGE_POWER;
    for (addr = PAGE_SIZE; addr < physMemTop; addr += PAGE_SIZE)
    {
        Identity_Map_Page(kern_page_dir, addr, vmFlags);
    }
    Identity_Map_Page(kern_page_dir, BASE_ADDR_FOR_APIC,
                      VM_WRITE | VM_NOCACHE);
    Identity_Map_Page(kern_page_dir, BASE_ADDR_FOR_IO_APIC,
                      VM_WRITE | VM_NOCACHE);
    Install_Interrupt_Handler(14, Page_Fault_Handler);
    Install_Interrupt_Handler(46, Page_Fault_Handler);
    Enable_Paging(kern_page_dir);
}

void Init_Secondary_VM()
{
    // here, we enable paging on all other cores...
    KASSERT(kern_page_dir != 0);
    KASSERT(kern_page_dir != NULL);

    Install_Interrupt_Handler(14, Page_Fault_Handler);
    Install_Interrupt_Handler(46, Page_Fault_Handler);

    Enable_Paging(kern_page_dir);
}

/**
 * Initialize paging file data structures.
 * All filesystems should be mounted before this function
 * is called, to ensure that the paging file is available.
 */
void Init_Paging(void)
{
    s_DevicePagingKeeper = Get_Paging_Device();
    if (s_DevicePagingKeeper == NULL)
    {
        Print("Warning: No paging device available\n");
        return;
    }

    {
        ulong_t totalSectors = s_DevicePagingKeeper->numSectors;
        ulong_t pages = 0;

        if (totalSectors > 0)
        {
            pages = totalSectors / SECTORS_PER_PAGE;
        }

        s_numberOfDiskPaging = pages;
    }

    if (s_numberOfDiskPaging == 0)
    {
        Print("Warning: paging device has no usable pages\n");
        return;
    }

    {
        int i;
        int bitmapSize = (int)(s_numberOfDiskPaging * sizeof(int));

        s_bitMapPaging = (int *)Malloc(bitmapSize);
        KASSERT(s_bitMapPaging != NULL);

        for (i = 0; i < (int)s_numberOfDiskPaging; i++)
        {
            s_bitMapPaging[i] = 0;
        }
    }

    Spin_Lock_Init(&s_free_space_spin_lock);

    Print("Paging file initialized: %d pages available\n", s_numberOfDiskPaging);
}
/* guards your structure for tracking free space on the paging file. */
static Spin_Lock_t s_free_space_spin_lock;

/**
 * Find a free bit of disk on the paging file for this page.
 * Interrupts must be disabled.
 * @return index of free page sized chunk of disk space in
 *   the paging file, or -1 if the paging file is full
 */
int Find_Space_On_Paging_File(void)
{
    int retval = -1;
    int i;
    int iflag = Begin_Int_Atomic();

    Spin_Lock(&s_free_space_spin_lock);
    for (i = 0; i < s_numberOfDiskPaging; i++)
    {
        if (i >= 0 && s_bitMapPaging[i] == 0)
        {
            s_bitMapPaging[i] = 1;
            retval = i;
            break;
        }
    }
    if (retval < 0)
    {
        retval = -1;
    }
    Spin_Unlock(&s_free_space_spin_lock);
    End_Int_Atomic(iflag);
    return retval;
}

/**
 * Free a page-sized chunk of disk space in the paging file.
 * Interrupts must be disabled.
 * @param pagefileIndex index of the chunk of disk space
 */
void Free_Space_On_Paging_File(int pagefileIndex)
{
    int iflag = Begin_Int_Atomic();

    Spin_Lock(&s_free_space_spin_lock);

    if (pagefileIndex >= 0 && pagefileIndex < s_numberOfDiskPaging)
    {
        s_bitMapPaging[pagefileIndex] = 0;
    }
    else
    {
        KASSERT(pagefileIndex >= 0 && pagefileIndex < s_numberOfDiskPaging);
    }

    Spin_Unlock(&s_free_space_spin_lock);
    End_Int_Atomic(iflag);
}

/**
 * Write the contents of given page to the indicated block
 * of space in the paging file.
 * @param paddr a pointer to the physical memory of the page
 * @param vaddr virtual address where page is mapped in user memory
 * @param pagefileIndex the index of the page sized chunk of space
 *   in the paging file
 */
void Write_To_Paging_File(void *paddr, ulong_t vaddr, int pagefileIndex)
{
    struct Page *page = Get_Page((ulong_t)paddr);
    int i = 0;
    ulong_t startSector = 0;

    KASSERT(!(page->flags & PAGE_PAGEABLE));
    KASSERT(page->flags & PAGE_LOCKED);

    if (pagefileIndex >= 0)
    {
        startSector = s_DevicePagingKeeper->startSector + (pagefileIndex * SECTORS_PER_PAGE);
    }
    else
    {
        KASSERT(pagefileIndex >= 0);
    }

    for (i = 0; i < SECTORS_PER_PAGE; i++)
    {
        char *buf = ((char *)paddr) + (i * SECTOR_SIZE);
        int rc = Block_Write(s_DevicePagingKeeper->dev, startSector + i, buf);

        if (rc != 0)
        {
            KASSERT(rc == 0);
        }
    }
}

/**
 * Read the contents of the indicated block
 * of space in the paging file into the given page.
 * @param paddr a pointer to the physical memory of the page
 * @param vaddr virtual address where page will be re-mapped in
 *   user memory
 * @param pagefileIndex the index of the page sized chunk of space
 *   in the paging file
 */
void Read_From_Paging_File(void *paddr, ulong_t vaddr, int pagefileIndex)
{
    struct Page *page = Get_Page((ulong_t)paddr);
    int i = 0;
    ulong_t startSector = 0;

    KASSERT(!(page->flags & PAGE_PAGEABLE));

    if (pagefileIndex >= 0)
    {
        startSector = s_DevicePagingKeeper->startSector + (pagefileIndex * SECTORS_PER_PAGE);
    }
    else
    {
        KASSERT(pagefileIndex >= 0);
    }

    for (i = 0; i < SECTORS_PER_PAGE; i++)
    {
        char *buf = ((char *)paddr) + (i * SECTOR_SIZE);
        int rc = Block_Read(s_DevicePagingKeeper->dev, startSector + i, buf);

        if (rc != 0)
        {
            KASSERT(rc == 0);
        }
    }
}

void *Mmap_Impl(void *ptr, unsigned int length, int prot, int flags,
                int fd)
{
    TODO_P(PROJECT_MMAP, "Mmap setup mapping");
    return NULL;
}

bool Is_Mmaped_Page(struct User_Context *context, ulong_t vaddr)
{
    TODO_P(PROJECT_MMAP,
           "is this passed vaddr an mmap'd page in the passed user context");
    return false;
}

void Write_Out_Mmaped_Page(struct User_Context *context, ulong_t vaddr)
{
    TODO_P(PROJECT_MMAP, "Mmap write back dirty mmap'd page");
}

int Munmap_Impl(ulong_t ptr)
{
    TODO_P(PROJECT_MMAP, "unmapp the pages");
    return 0;
}
