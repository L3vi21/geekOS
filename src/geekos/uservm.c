/*
 * Paging-based user mode implementation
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
 * $Revision: 1.51 $
 */

#include <geekos/int.h>
#include <geekos/mem.h>
#include <geekos/paging.h>
#include <geekos/malloc.h>
#include <geekos/string.h>
#include <geekos/argblock.h>
#include <geekos/kthread.h>
#include <geekos/range.h>
#include <geekos/gdt.h>
#include <geekos/segment.h>
#include <geekos/vfs.h>
#include <geekos/user.h>
#include <geekos/projects.h>
#include <geekos/smp.h>
#include <geekos/synch.h>
#include <geekos/errno.h>

extern Spin_Lock_t kthreadLock;

int userDebug = 0;
#define Debug(args...) \
    if (userDebug)     \
    Print("uservm: " args)

#define DEFAULT_USER_STACK_SIZE 8192
#define USER_VM_START 0x80000000
#define USER_VM_SIZE 0x70000000

/* ----------------------------------------------------------------------
 * Private functions
 * ---------------------------------------------------------------------- */

void *User_To_Kernel(struct User_Context *userContext, ulong_t userPtr)
{
    uchar_t *userBase = (uchar_t *)userContext->memory;
    return (void *)(userBase + userPtr);
}

static struct User_Context *Create_User_Context(ulong_t size)
{
    struct User_Context *context = 0;
    int index = 0;
    const pde_t *kernelPageDir = 0;

    context = (struct User_Context *)Malloc(sizeof(*context));
    if (context == 0)
    {
        goto fail;
    }

    memset(context, 0, sizeof(struct User_Context));

    context->memory = (char *)USER_VM_START;
    context->size = USER_VM_SIZE;

    context->pageDir = (pde_t *)Alloc_Page();
    if (!context->pageDir)
    {
        goto fail;
    }

    memset(context->pageDir, 0, PAGE_SIZE);

    kernelPageDir = Kernel_Page_Dir();
    if (kernelPageDir)
    {
        int i;
        for (i = 0; i < NUM_PAGE_DIR_ENTRIES / 2; i++)
        {
            context->pageDir[i] = kernelPageDir[i];
        }

        {
            int apicIndex = PAGE_DIRECTORY_INDEX(0xFEE00000);
            context->pageDir[apicIndex] = kernelPageDir[apicIndex];

            int ioapicIndex = PAGE_DIRECTORY_INDEX(0xFEC00000);
            context->pageDir[ioapicIndex] = kernelPageDir[ioapicIndex];
        }
    }

    context->ldtDescriptor = Allocate_Segment_Descriptor();
    if (!context->ldtDescriptor)
    {
        goto fail;
    }

    Init_LDT_Descriptor(context->ldtDescriptor, context->ldt, NUM_USER_LDT_ENTRIES);
    index = Get_Descriptor_Index(context->ldtDescriptor);
    context->ldtSelector = Selector(KERNEL_PRIVILEGE, true, index);

    Init_Code_Segment_Descriptor(&context->ldt[0],
                                 (ulong_t)context->memory,
                                 USER_VM_SIZE / PAGE_SIZE, USER_PRIVILEGE);
    Init_Data_Segment_Descriptor(&context->ldt[1],
                                 (ulong_t)context->memory,
                                 USER_VM_SIZE / PAGE_SIZE, USER_PRIVILEGE);
    context->csSelector = Selector(USER_PRIVILEGE, false, 0);
    context->dsSelector = Selector(USER_PRIVILEGE, false, 1);

    context->refCount = 0;

    context->lowestPageOfStack = 0;
    context->numPagesInMemory = 0;

    return context;

fail:
    if (context != 0)
    {
        if (context->pageDir != 0)
        {
            Free_Page(context->pageDir);
        }
        Free(context);
    }

    return 0;
}

/*
 * Helper function to map a single user page
 */
int Map_User_Page(pde_t *pageDir, ulong_t vaddr, int flags)
{
    int dirIndex = PAGE_DIRECTORY_INDEX(vaddr);
    int tableIndex = PAGE_TABLE_INDEX(vaddr);

    pde_t *pde = &pageDir[dirIndex];
    pte_t *pt = 0;
    void *phys = 0;

    if (pde->present)
    {
        pt = (pte_t *)(pde->pageTableBaseAddr << 12);
    }
    else
    {
        pt = (pte_t *)Alloc_Page();
        if (pt == 0)
            return -1;

        memset(pt, 0, PAGE_SIZE);

        pde->present = 1;
        pde->flags = VM_WRITE | VM_USER;
        pde->pageTableBaseAddr = PAGE_ALIGNED_ADDR((ulong_t)pt);
    }

    phys = (void *)Alloc_Pageable_Page(&pt[tableIndex], vaddr);
    if (phys == 0)
        return -1;

    memset(phys, 0, PAGE_SIZE);

    pt[tableIndex].present = 1;
    pt[tableIndex].flags = flags;
    pt[tableIndex].pageBaseAddr = PAGE_ALIGNED_ADDR((ulong_t)phys);

    return 0;
}

/* ----------------------------------------------------------------------
 * Public functions
 * ---------------------------------------------------------------------- */

void Destroy_User_Context(struct User_Context *context)
{
    int i, j;
    bool iflag = Begin_Int_Atomic();

    if (context->pageDir)
    {
        pde_t *pageDir = context->pageDir;

        for (i = NUM_PAGE_DIR_ENTRIES / 2; i < NUM_PAGE_DIR_ENTRIES; i++)
        {
            pde_t *pde = &pageDir[i];

            if (i == PAGE_DIRECTORY_INDEX(0xFEE00000) || i == PAGE_DIRECTORY_INDEX(0xFEC00000))
                continue;

            if (pde->present)
            {
                pte_t *pt = (pte_t *)(pde->pageTableBaseAddr << 12);

                if (pt == 0)
                    continue;

                for (j = 0; j < NUM_PAGE_TABLE_ENTRIES; j++)
                {
                    pte_t *pte = &pt[j];

                    if (pte->present)
                    {
                        void *pageAddr = (void *)(pte->pageBaseAddr << 12);
                        if (pageAddr != 0)
                            Free_Page(pageAddr);
                    }
                    else if (pte->kernelInfo == KINFO_PAGE_ON_DISK)
                    {
                        Free_Space_On_Paging_File(pte->pageBaseAddr);
                    }
                }

                Free_Page(pt);
            }
        }

        Free_Page(pageDir);
    }

    End_Int_Atomic(iflag);

    if (context->ldtDescriptor)
    {
        Free_Segment_Descriptor(context->ldtDescriptor);
    }

    Free(context);
}

int Load_User_Program(char *exeFileData, ulong_t exeFileLength,
                      struct Exe_Format *exeFormat, const char *command,
                      struct User_Context **pUserContext)
{
    struct User_Context *userContext = 0;
    pde_t *oldPDBR = 0;
    int i;
    int rc = 0;
    ulong_t highestVA = 0;
    unsigned argCount = 0;
    ulong_t argBytes = 0;
    ulong_t argBlockAddr = 0;

    for (i = 0; i < exeFormat->numSegments; ++i)
    {
        struct Exe_Segment *segment = &exeFormat->segmentList[i];
        ulong_t top = segment->startAddress + segment->sizeInMemory;
        if (top > highestVA)
            highestVA = top;
    }

    Get_Argument_Block_Size(command, &argCount, &argBytes);

    argBlockAddr = Round_Down_To_Page(USER_VM_SIZE - argBytes);

    userContext = Create_User_Context(USER_VM_SIZE);
    if (userContext == 0)
        return ENOMEM;

    oldPDBR = Get_PDBR();
    Set_PDBR(userContext->pageDir);

    for (i = 0; i < exeFormat->numSegments; ++i)
    {
        struct Exe_Segment *segment = &exeFormat->segmentList[i];

        ulong_t startPage = Round_Down_To_Page(segment->startAddress);
        ulong_t endPage = Round_Up_To_Page(segment->startAddress + segment->sizeInMemory);

        ulong_t vaddr;
        int flags = VM_USER;

        if (segment->protFlags & VM_WRITE)
        {
            flags |= VM_WRITE;
        }

        for (vaddr = startPage; vaddr < endPage; vaddr += PAGE_SIZE)
        {
            rc = Map_User_Page(userContext->pageDir, USER_VM_START + vaddr, flags);
            if (rc != 0)
            {
                Set_PDBR(oldPDBR);
                Destroy_User_Context(userContext);
                return ENOMEM;
            }
            userContext->numPagesInMemory++;
        }

        memcpy((void *)(USER_VM_START + segment->startAddress), exeFileData + segment->offsetInFile, segment->lengthInFile);

        if (segment->lengthInFile < segment->sizeInMemory)
        {
            ulong_t zeroSize = segment->sizeInMemory - segment->lengthInFile;
            if (zeroSize > 0)
            {
                memset((void *)(USER_VM_START + segment->startAddress + segment->lengthInFile),
                       0,
                       zeroSize);
            }
        }
    }

    {
        ulong_t vaddr;
        for (vaddr = argBlockAddr; vaddr < USER_VM_SIZE; vaddr += PAGE_SIZE)
        {
            rc = Map_User_Page(userContext->pageDir, USER_VM_START + vaddr, VM_USER | VM_WRITE);
            if (rc != 0)
            {
                Set_PDBR(oldPDBR);
                Destroy_User_Context(userContext);
                return ENOMEM;
            }
            userContext->numPagesInMemory++;
        }
    }

    Format_Argument_Block((char *)(USER_VM_START + argBlockAddr), argCount, argBlockAddr, command);

    {
        ulong_t stackStart = argBlockAddr - DEFAULT_USER_STACK_SIZE;
        ulong_t vaddr;

        stackStart = Round_Down_To_Page(stackStart);

        for (vaddr = stackStart; vaddr < argBlockAddr; vaddr += PAGE_SIZE)
        {
            rc = Map_User_Page(userContext->pageDir, USER_VM_START + vaddr, VM_USER | VM_WRITE);
            if (rc != 0)
            {
                Set_PDBR(oldPDBR);
                Destroy_User_Context(userContext);
                return ENOMEM;
            }
            userContext->numPagesInMemory++;
        }

        userContext->lowestPageOfStack = stackStart;
    }

    Set_PDBR(oldPDBR);

    userContext->entryAddr = exeFormat->entryAddr;

    userContext->argBlockAddr = argBlockAddr;
    userContext->stackPointerAddr = argBlockAddr;

    *pUserContext = userContext;

    return 0;
}

/*
 * Copy data from user buffer into kernel buffer.
 * Returns true if successful, false otherwise.
 */
bool Copy_From_User(void *destInKernel, ulong_t srcInUser, ulong_t numBytes)
{
    struct Kernel_Thread *thread = CURRENT_THREAD;
    struct User_Context *current = thread ? thread->userContext : 0;
    pde_t *oldPDBR = 0;
    bool iflag = false;
    void *srcInKernel = 0;

    if (!current)
        return false;

    if (numBytes == 0)
        return true;

    if (srcInUser >= current->size || srcInUser + numBytes > current->size)
    {
        return false;
    }

    oldPDBR = Get_PDBR();
    iflag = Begin_Int_Atomic();

    Set_PDBR(current->pageDir);

    srcInKernel = (void *)(USER_VM_START + srcInUser);
    memcpy(destInKernel, srcInKernel, numBytes);

    Set_PDBR(oldPDBR);
    End_Int_Atomic(iflag);

    return true;
}
/*
 * Copy data from kernel buffer into user buffer.
 * Returns true if successful, false otherwise.
 */
bool Copy_To_User(ulong_t destInUser, const void *srcInKernel, ulong_t numBytes)
{
    struct Kernel_Thread *thread = CURRENT_THREAD;
    struct User_Context *current = thread ? thread->userContext : 0;
    pde_t *oldPDBR = 0;
    bool iflag = false;
    void *destInKernelAddr = 0;

    if (current == 0)
        return false;

    if (srcInKernel == 0 && numBytes == 0)
        return true;

    if (destInUser >= current->size || destInUser + numBytes > current->size)
        return false;

    oldPDBR = Get_PDBR();
    iflag = Begin_Int_Atomic();

    Set_PDBR(current->pageDir);

    destInKernelAddr = (void *)(USER_VM_START + destInUser);
    memcpy(destInKernelAddr, srcInKernel, numBytes);

    Set_PDBR(oldPDBR);
    End_Int_Atomic(iflag);

    return true;
}

/*
 * Switch to user address space.
 */
void Switch_To_Address_Space(struct User_Context *userContext)
{
    KASSERT(userContext->pageDir != 0);

    ushort_t ldtSelector = userContext->ldtSelector;
    __asm__ __volatile__("lldt %0" ::"a"(ldtSelector));

    Set_PDBR(userContext->pageDir);
}
