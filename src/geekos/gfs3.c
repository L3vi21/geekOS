/*
 * GeekOS file system
 * Copyright (c) 2008, David H. Hovemeyer <daveho@cs.umd.edu>,
 * Neil Spring <nspring@cs.umd.edu>, Aaron Schulman <schulman@cs.umd.edu>
 *
 * All rights reserved.
 *
 * This code may not be resdistributed without the permission of the copyright holders.
 * Any student solutions using any of this code base constitute derviced work and may
 * not be redistributed in any form.  This includes (but is not limited to) posting on
 * public forums or web sites, providing copies to (past, present, or future) students
 * enrolled in similar operating systems courses the University of Maryland's CMSC412 course.
 */

#include <limits.h>
#include <geekos/errno.h>
#include <geekos/kassert.h>
#include <geekos/screen.h>
#include <geekos/malloc.h>
#include <geekos/string.h>
#include <geekos/bitset.h>
#include <geekos/synch.h>
#include <geekos/bufcache.h>
#include <geekos/gfs3.h>
#include <geekos/pfat.h>
#include <geekos/projects.h>
#include <geekos/bitset.h>

/* ----------------------------------------------------------------------
 * Private data and functions
 * ---------------------------------------------------------------------- */

#define GFS3_DEBUG 0
#if GFS3_DEBUG
#define DPRINT(...) Print(__VA_ARGS__)
#else
#define DPRINT(...) \
    do              \
    {               \
    } while (0)
#endif

#define GFS3_MAGIC 0x47465333
#define GFS3_VERSION 0x00000100
#define GFS3_INUM_BLOCK_BITMAP 2

extern struct File_Ops s_gfs3FileOps;
extern struct File_Ops s_gfs3DirOps;

struct GFS3_Instance
{
    struct Block_Device *dev;
    struct FS_Buffer_Cache *bufCache;
    struct gfs3_superblock sb;

    void *blockBitmap;
    bool bitmapDirty;
    gfs3_inodenum nextInum;
};

struct GFS3_File
{
    struct GFS3_Instance *fs;
    gfs3_inodenum ino;
    struct gfs3_inode inode;
};

struct GFS3_Dir
{
    struct GFS3_Instance *fs;
    gfs3_inodenum ino;
    struct gfs3_inode inode;
    ulong_t dirPos;
};

static int Get_Block_Number(struct gfs3_inode *inode, ulong_t offset, gfs3_blocknum *blk)
{
    ulong_t block_size = 512;
    ulong_t block_index = offset / block_size;
    int i;
    // Reset blk
    if (blk == 0 || inode == 0)
        return EINVALID;

    *blk = 0;

    for (i = 0; i < GFS3_EXTENTS; i++)
    {
        struct gfs3_extent *ext = &inode->extents[i];

        if (ext->length_blocks == 0)
        {
            continue;
        }

        if (block_index < ext->length_blocks)
        {
            *blk = ext->start_block + block_index;
            return 0;
        }

        block_index -= ext->length_blocks;
    }
    return ENOTFOUND;
}

/* Returns inode number if found, or -1 if not found */
static int Lookup_In_Directory(struct GFS3_Instance *inst, struct gfs3_inode *dir_inode, const char *name)
{
    ulong_t pos = 0;
    size_t targetLen = strlen(name);

    while (pos < dir_inode->size)
    {
        gfs3_blocknum blk;
        struct FS_Buffer *fs_buf;
        unsigned int blockSize = 512;
        unsigned int blockOffset = pos % blockSize;

        if (Get_Block_Number(dir_inode, pos, &blk) != 0)
        {
            return -1;
        }

        if (Get_FS_Buffer(inst->bufCache, blk, &fs_buf) != 0)
        {
            return -1;
        }

        struct gfs3_dirent *dirent =
            (struct gfs3_dirent *)((char *)fs_buf->data + blockOffset);

        DPRINT("DIRSCAN: pos=%lu blk=%u inum=%u elen=%u nlen=%u name=%.*s\n",
               pos, blk,
               (unsigned int)dirent->inum,
               (unsigned int)dirent->entry_length,
               (unsigned int)dirent->name_length,
               (int)dirent->name_length,
               dirent->name);

        if (dirent->entry_length == 0)
        {
            Release_FS_Buffer(inst->bufCache, fs_buf);
            pos = (pos / blockSize + 1) * blockSize;
            continue;
        }

        ulong_t recSize = 4 + dirent->entry_length;

        if (dirent->inum != 0 && dirent->name_length != 0)
        {
            if (dirent->name_length == targetLen &&
                strncmp(dirent->name, name, dirent->name_length) == 0)
            {
                int result_inum = dirent->inum;
                Release_FS_Buffer(inst->bufCache, fs_buf);
                return result_inum;
            }
        }

        pos += recSize;
        Release_FS_Buffer(inst->bufCache, fs_buf);
    }

    return -1;
}

static int Get_Inode(struct GFS3_Instance *inst, gfs3_inodenum inum, struct gfs3_inode *inode)
{
    if (inum == 0 || inum >= inst->sb.number_of_inodes)
    {
        return ENOTFOUND;
    }
    unsigned int inodesPerBlock = 512 / sizeof(struct gfs3_inode);
    gfs3_blocknum inode_block = inst->sb.block_with_inode_zero + (inum / inodesPerBlock);
    int inode_index = inum % inodesPerBlock;

    struct FS_Buffer *fs_buf;
    if (Get_FS_Buffer(inst->bufCache, inode_block, &fs_buf) != 0)
    {
        return EIO;
    }

    struct gfs3_inode *disk_inode = &((struct gfs3_inode *)fs_buf->data)[inode_index];
    memcpy(inode, disk_inode, sizeof(struct gfs3_inode));

    DPRINT("GET_INODE: inum=%u type=%u size=%u ext0_start=%u ext0_len=%u\n",
           inum,
           inode->type,
           inode->size,
           inode->extents[0].start_block,
           inode->extents[0].length_blocks);

    Release_FS_Buffer(inst->bufCache, fs_buf);
    return 0;
}

static ulong_t Get_Inode_Block_Count(struct gfs3_inode *inode)
{
    ulong_t total = 0;
    int i;
    for (i = 0; i < GFS3_EXTENTS; ++i)
    {
        total += inode->extents[i].length_blocks;
    }
    return total;
}

static int Alloc_Block(struct GFS3_Instance *inst, gfs3_blocknum *pBlk)
{
    int blk = Find_First_Free_Bit(inst->blockBitmap, inst->sb.blocks_per_disk);

    if (blk < 0)
    {
        return ENOMEM;
    }

    Set_Bit(inst->blockBitmap, blk);
    inst->bitmapDirty = true;
    *pBlk = (gfs3_blocknum)blk;

    return 0;
}

static void Free_Block(struct GFS3_Instance *inst, gfs3_blocknum blk)
{
    Clear_Bit(inst->blockBitmap, blk);
    inst->bitmapDirty = true;
}

static int Put_Inode(struct GFS3_Instance *inst, gfs3_inodenum inum, struct gfs3_inode *inode)
{
    if (inum == 0 || inum >= inst->sb.number_of_inodes)
    {
        return ENOTFOUND;
    }
    int rc;
    unsigned int inodesPerBlock = 512 / sizeof(struct gfs3_inode);
    gfs3_blocknum inode_block = inst->sb.block_with_inode_zero + (inum / inodesPerBlock);
    int inode_index = inum % inodesPerBlock;

    struct FS_Buffer *fs_buf;
    rc = Get_FS_Buffer(inst->bufCache, inode_block, &fs_buf);
    if (rc != 0)
    {
        return EIO;
    }

    struct gfs3_inode *disk_inode = &((struct gfs3_inode *)fs_buf->data)[inode_index];
    memcpy(disk_inode, inode, sizeof(struct gfs3_inode));

    Modify_FS_Buffer(inst->bufCache, fs_buf);
    Release_FS_Buffer(inst->bufCache, fs_buf);
    return 0;
}

static int Zero_Block(struct GFS3_Instance *inst, gfs3_blocknum blk)
{
    struct FS_Buffer *b;
    int rc = Get_FS_Buffer(inst->bufCache, blk, &b);
    if (rc != 0)
        return EIO;
    memset(b->data, 0, 512);
    Modify_FS_Buffer(inst->bufCache, b);
    Release_FS_Buffer(inst->bufCache, b);
    return 0;
}

static int Ensure_Block_For_Offset(struct GFS3_Instance *inst, struct gfs3_inode *inode, ulong_t offset)
{
    ulong_t blockSize = 512;
    ulong_t targetBlock = offset / blockSize;
    ulong_t currentBlocks = Get_Inode_Block_Count(inode);

    if (targetBlock < currentBlocks)
    {
        return 0;
    }

    ulong_t blocksToAllocate = (targetBlock + 1) - currentBlocks;

    while (blocksToAllocate > 0)
    {
        gfs3_blocknum newBlk;
        int rc = Alloc_Block(inst, &newBlk);
        if (rc != 0)
        {
            return rc;
        }

        rc = Zero_Block(inst, newBlk);
        if (rc != 0)
        {
            Free_Block(inst, newBlk);
            return rc;
        }

        int last = -1;
        int i;

        for (i = 0; i < GFS3_EXTENTS; ++i)
        {
            struct gfs3_extent *ext = &inode->extents[i];
            if (ext->length_blocks > 0)
            {
                last = i;
            }
        }
        if (last >= 0)
        {
            gfs3_blocknum expected = inode->extents[last].start_block + inode->extents[last].length_blocks;

            if (newBlk == expected)
            {
                inode->extents[last].length_blocks++;
                currentBlocks++;
                blocksToAllocate--;
                continue;
            }
        }

        for (i = 0; i < GFS3_EXTENTS; ++i)
        {
            struct gfs3_extent *ext = &inode->extents[i];
            if (ext->length_blocks == 0)
            {
                ext->start_block = newBlk;
                ext->length_blocks = 1;
                currentBlocks++;
                blocksToAllocate--;
                break;
            }
        }

        if (i == GFS3_EXTENTS)
        {
            Free_Block(inst, newBlk);
            return EIO;
        }
    }

    return 0;
}

static int Add_Dirent(struct GFS3_Instance *inst, struct gfs3_inode *dir_inode, gfs3_inodenum inum, const char *name)
{
    unsigned int blockSize = 512;
    int nameLen = strlen(name);
    if (nameLen <= 0 || nameLen > 255)
        return EINVALID;

    int paddedNameLen = (nameLen + 1 + 3) & ~3;
    unsigned short needEntryLen = (unsigned short)paddedNameLen;
    ulong_t needRecSize = 4 + needEntryLen;
    ulong_t pos = 0;

    // 1) Try to reuse a tombstoned slot
    for (pos = 0; pos < dir_inode->size;)
    {
        gfs3_blocknum blk;
        if (Get_Block_Number(dir_inode, pos, &blk) != 0)
            return EIO;

        struct FS_Buffer *fs_buf;
        if (Get_FS_Buffer(inst->bufCache, blk, &fs_buf) != 0)
            return EIO;

        unsigned int off = pos % blockSize;
        struct gfs3_dirent *d = (struct gfs3_dirent *)((char *)fs_buf->data + off);

        if (d->entry_length == 0)
        {
            Release_FS_Buffer(inst->bufCache, fs_buf);
            pos = (pos / blockSize + 1) * blockSize;
            continue;
        }

        ulong_t recSize = 4 + d->entry_length;

        if ((d->inum == 0 || d->name_length == 0) && d->entry_length >= needEntryLen)
        {
            // reuse this slot; KEEP d->entry_length as-is (no splitting needed)
            d->inum = inum;
            d->name_length = (unsigned short)nameLen;
            memcpy(d->name, name, nameLen);
            d->name[nameLen] = '\0';

            // zero out rest of name area inside this slot
            int slotNameBytes = d->entry_length;
            if (slotNameBytes > nameLen)
            {
                memset(d->name + nameLen, 0, slotNameBytes - nameLen);
            }

            Modify_FS_Buffer(inst->bufCache, fs_buf);
            Release_FS_Buffer(inst->bufCache, fs_buf);
            return 0;
        }

        Release_FS_Buffer(inst->bufCache, fs_buf);
        pos += recSize;
    }

    // 2) Otherwise append (your existing code), BUT use needRecSize
    pos = dir_inode->size;
    unsigned int blockOffset = pos % blockSize;

    if (blockOffset != 0 && blockOffset + needRecSize > blockSize)
    {
        pos += blockSize - blockOffset;
        blockOffset = 0;
    }

    int rc = Ensure_Block_For_Offset(inst, dir_inode, pos);
    if (rc != 0)
        return rc;

    gfs3_blocknum blk;
    rc = Get_Block_Number(dir_inode, pos, &blk);
    if (rc != 0)
        return rc;

    struct FS_Buffer *fs_buf;
    rc = Get_FS_Buffer(inst->bufCache, blk, &fs_buf);
    if (rc != 0)
        return EIO;

    char *p = (char *)fs_buf->data + (pos % blockSize);
    struct gfs3_dirent *d = (struct gfs3_dirent *)p;

    d->inum = inum;
    d->entry_length = needEntryLen;
    d->name_length = (unsigned short)nameLen;
    memcpy(d->name, name, nameLen);
    d->name[nameLen] = '\0';
    memset(d->name + nameLen, 0, paddedNameLen - nameLen);

    Modify_FS_Buffer(inst->bufCache, fs_buf);
    Release_FS_Buffer(inst->bufCache, fs_buf);

    pos += needRecSize;
    if (pos > dir_inode->size)
        dir_inode->size = pos;
    return 0;
}

static int Delete_Inode_Recursive(struct GFS3_Instance *inst,
                                  gfs3_inodenum inum,
                                  struct gfs3_inode *inode,
                                  bool recursive)
{
    unsigned int blockSize = 512;
    int rc;

    if (inode->type == GFS3_DIRECTORY)
    {
        ulong_t pos = 0;

        while (pos < inode->size)
        {
            gfs3_blocknum blk;
            struct FS_Buffer *fs_buf;
            unsigned int blockOffset = pos % blockSize;

            rc = Get_Block_Number(inode, pos, &blk);
            if (rc != 0)
                return EIO;

            rc = Get_FS_Buffer(inst->bufCache, blk, &fs_buf);
            if (rc != 0)
                return EIO;

            struct gfs3_dirent *dirent =
                (struct gfs3_dirent *)((char *)fs_buf->data + blockOffset);

            if (dirent->entry_length == 0)
            {
                /* Skip padding to next block */
                Release_FS_Buffer(inst->bufCache, fs_buf);
                pos = (pos / blockSize + 1) * blockSize;
                continue;
            }

            ulong_t recSize = 4 + dirent->entry_length;

            if (dirent->inum == 0 || dirent->name_length == 0)
            {
                /* Deleted/empty entry, skip */
                Release_FS_Buffer(inst->bufCache, fs_buf);
                pos += recSize;
                continue;
            }

            /* Check for "." and ".." */
            bool isDot = (dirent->name_length == 1 &&
                          dirent->name[0] == '.');
            bool isDotDot = (dirent->name_length == 2 &&
                             dirent->name[0] == '.' &&
                             dirent->name[1] == '.');

            if (isDot || isDotDot)
            {
                /* Never recurse into "." or ".." */
                Release_FS_Buffer(inst->bufCache, fs_buf);
                pos += recSize;
                continue;
            }

            /* At this point, we have a "real" entry */
            if (!recursive)
            {
                /* Non-recursive delete, but directory is not empty */
                Release_FS_Buffer(inst->bufCache, fs_buf);
                return EINVALID; /* or ENOTEMPTY if your errno has it */
            }

            /* Recursive delete: remove the child first */
            gfs3_inodenum child_inum = dirent->inum;
            struct gfs3_inode child_inode;

            Release_FS_Buffer(inst->bufCache, fs_buf);

            rc = Get_Inode(inst, child_inum, &child_inode);
            if (rc != 0)
                return rc;

            rc = Delete_Inode_Recursive(inst, child_inum, &child_inode, true);
            if (rc != 0)
                return rc;

            pos += recSize;
        }
    }

    /* Free all blocks owned by this inode */
    int i;
    for (i = 0; i < GFS3_EXTENTS; ++i)
    {
        struct gfs3_extent *ext = &inode->extents[i];
        ulong_t j;
        for (j = 0; j < ext->length_blocks; ++j)
        {
            Free_Block(inst, ext->start_block + j);
        }
        ext->start_block = 0;
        ext->length_blocks = 0;
    }

    /* Mark inode as free */
    memset(inode, 0, sizeof(*inode));
    return Put_Inode(inst, inum, inode);
}

static int Remove_Dirent(struct GFS3_Instance *inst, struct gfs3_inode *dir_inode, const char *name)
{
    ulong_t pos = 0;
    size_t targetLen = strlen(name);
    unsigned int blockSize = 512;

    while (pos < dir_inode->size)
    {
        gfs3_blocknum blk;
        struct FS_Buffer *fs_buf;
        unsigned int blockOffset = pos % blockSize;

        if (Get_Block_Number(dir_inode, pos, &blk) != 0)
        {
            return ENOTFOUND;
        }

        if (Get_FS_Buffer(inst->bufCache, blk, &fs_buf) != 0)
        {
            return EIO;
        }

        struct gfs3_dirent *dirent = (struct gfs3_dirent *)((char *)fs_buf->data + blockOffset);

        if (dirent->entry_length == 0)
        {
            Release_FS_Buffer(inst->bufCache, fs_buf);
            pos = (pos / blockSize + 1) * blockSize;
            continue;
        }

        ulong_t recSize = 4 + dirent->entry_length;

        if (dirent->inum != 0 && dirent->name_length != 0)
        {
            if (dirent->name_length == targetLen &&
                strncmp(dirent->name, name, dirent->name_length) == 0)
            {
                dirent->inum = 0;
                dirent->name_length = 0;
                Modify_FS_Buffer(inst->bufCache, fs_buf);
                Release_FS_Buffer(inst->bufCache, fs_buf);
                return 0;
            }
        }

        pos += recSize;
        Release_FS_Buffer(inst->bufCache, fs_buf);
    }
    return ENOTFOUND;
}

static bool Is_Allocated_Inode(const struct gfs3_inode *ino)
{
    return ino->type == GFS3_DIRECTORY || ino->type == GFS3_FILE;
}

static int Build_Block_Bitmap(struct GFS3_Instance *inst)
{
    const unsigned int blockSize = 512;
    const unsigned int inodesPerBlock = blockSize / sizeof(struct gfs3_inode);
    const unsigned int inodeBlocks = (inst->sb.number_of_inodes + inodesPerBlock - 1) / inodesPerBlock;
    gfs3_inodenum inum;
    unsigned int i, b, j;

    /* 1) Reserve boot/superblock + inode table */
    unsigned int metaEnd = inst->sb.block_with_inode_zero + inodeBlocks; /* exclusive */
    for (b = 0; b < metaEnd; b++)
    {
        Set_Bit(inst->blockBitmap, b);
    }

    /* 2) Mark blocks referenced by all allocated inodes’ extents */
    for (inum = 1; inum < inst->sb.number_of_inodes; inum++)
    {
        struct gfs3_inode ino;
        if (Get_Inode(inst, inum, &ino) != 0)
            return EIO;

        if (!Is_Allocated_Inode(&ino))
            continue;

        for (i = 0; i < GFS3_EXTENTS; i++)
        {
            const struct gfs3_extent *ext = &ino.extents[i];
            for (j = 0; j < ext->length_blocks; j++)
            {
                unsigned int blk = ext->start_block + j;
                if (blk < inst->sb.blocks_per_disk)
                {
                    Set_Bit(inst->blockBitmap, blk);
                    inst->bitmapDirty = true;
                }
            }
        }
    }
    return 0;
}

static int Find_Free_Inode(struct GFS3_Instance *inst, gfs3_inodenum *pInum)
{
    struct gfs3_inode inode;
    gfs3_inodenum start = inst->nextInum;
    gfs3_inodenum inum;

    for (inum = start; inum < inst->sb.number_of_inodes; inum++)
    {
        if (Get_Inode(inst, inum, &inode) != 0)
            return EIO;
        if (!Is_Allocated_Inode(&inode))
        {
            *pInum = inum;
            inst->nextInum = inum + 1;
            return 0;
        }
    }
    for (inum = 1; inum < start; inum++)
    {
        if (Get_Inode(inst, inum, &inode) != 0)
            return EIO;
        if (!Is_Allocated_Inode(&inode))
        {
            *pInum = inum;
            inst->nextInum = inum + 1;
            return 0;
        }
    }
    return ENOMEM;
}

static int Create_File_In_Directory(struct Mount_Point *mountPoint, struct GFS3_Instance *inst,
                                    gfs3_inodenum dir_inum, struct gfs3_inode *dir_inode,
                                    const char *name, int mode, struct File **pFile)
{
    int rc;
    gfs3_inodenum new_inum;
    struct gfs3_inode new_inode;

    rc = Find_Free_Inode(inst, &new_inum);
    if (rc != 0)
    {
        return rc;
    }

    memset(&new_inode, 0, sizeof(new_inode));
    new_inode.type = GFS3_FILE;
    new_inode.size = 0;
    new_inode.reference_count = 1;
    new_inode.mode = (unsigned short)mode;

    rc = Put_Inode(inst, new_inum, &new_inode);
    if (rc != 0)
    {
        return rc;
    }

    rc = Add_Dirent(inst, dir_inode, new_inum, name);
    if (rc != 0)
    {
        return rc;
    }

    rc = Put_Inode(inst, dir_inum, dir_inode);
    if (rc != 0)
    {
        return rc;
    }

    struct GFS3_File *gfs3_file = Malloc(sizeof(struct GFS3_File));
    if (!gfs3_file)
    {
        return ENOMEM;
    }

    gfs3_file->fs = inst;
    gfs3_file->ino = new_inum;
    gfs3_file->inode = new_inode;
    memcpy(&gfs3_file->inode, &new_inode, sizeof(new_inode));

    *pFile = Allocate_File(&s_gfs3FileOps, 0, 0, gfs3_file, mode, mountPoint);
    if (*pFile == NULL)
    {
        Free(gfs3_file);
        return ENOMEM;
    }

    if (*pFile == NULL)
    {
        Free(gfs3_file);
        return ENOMEM;
    }

    return 0;
}

static int Refresh_Inode(struct GFS3_Instance *inst, struct GFS3_File *f)
{
    return Get_Inode(inst, f->ino, &f->inode);
}

static unsigned int Bitmap_Bytes(unsigned int numBlocks)
{
    return (numBlocks + 7) / 8;
}

/* Reserve filesystem metadata blocks so allocator never hands them out */
static void Reserve_Metadata_Blocks(struct GFS3_Instance *inst)
{
    const unsigned int blockSize = 512;
    const unsigned int inodesPerBlock = blockSize / sizeof(struct gfs3_inode);
    const unsigned int inodeBlocks = (inst->sb.number_of_inodes + inodesPerBlock - 1) / inodesPerBlock;
    unsigned int b;

    /* Blocks [0, metaEnd) are boot/super + inode table */
    unsigned int metaEnd = inst->sb.block_with_inode_zero + inodeBlocks; /* exclusive */
    for (b = 0; b < metaEnd; b++)
    {
        Set_Bit(inst->blockBitmap, b);
    }
}

/* Load on-disk block bitmap stored as file in inode #2 */
static int Load_Block_Bitmap_From_Disk(struct GFS3_Instance *inst)
{
    struct gfs3_inode bm;
    int rc = Get_Inode(inst, GFS3_INUM_BLOCK_BITMAP, &bm);
    if (rc != 0)
        return rc;

    unsigned int wantBytes = Bitmap_Bytes(inst->sb.blocks_per_disk);
    if (bm.size < wantBytes)
        return EINVALIDFS;

    unsigned char *raw = (unsigned char *)Malloc(wantBytes);
    if (!raw)
        return ENOMEM;
    memset(raw, 0, wantBytes);

    unsigned int copied = 0, j, bit = 0;
    int i;

    for (i = 0; i < GFS3_EXTENTS && copied < wantBytes; i++)
    {
        struct gfs3_extent *ext = &bm.extents[i];
        if (ext->length_blocks == 0)
            continue;

        for (j = 0; j < ext->length_blocks && copied < wantBytes; j++)
        {
            gfs3_blocknum blk = ext->start_block + j;
            struct FS_Buffer *fs_buf;

            rc = Get_FS_Buffer(inst->bufCache, blk, &fs_buf);
            if (rc != 0)
            {
                Free(raw);
                return EIO;
            }

            unsigned int chunk = 512;
            if (chunk > (wantBytes - copied))
                chunk = wantBytes - copied;

            memcpy(raw + copied, fs_buf->data, chunk);

            Release_FS_Buffer(inst->bufCache, fs_buf);
            copied += chunk;
        }
    }

    if (copied < wantBytes)
    {
        Free(raw);
        return EINVALIDFS;
    }

    /* Now translate raw bytes -> BitSet bits */
    for (bit = 0; bit < inst->sb.blocks_per_disk; bit++)
    {
        unsigned int byte = bit >> 3;
        unsigned int mask = 1u << (bit & 7);
        if (raw[byte] & mask)
        {
            Set_Bit(inst->blockBitmap, bit);
        }
    }

    Free(raw);

    /* Reserve metadata blocks (should NOT force dirty on mount) */
    Reserve_Metadata_Blocks(inst);

    /* Also reserve bitmap file blocks */
    for (i = 0; i < GFS3_EXTENTS; i++)
    {
        struct gfs3_extent *ext = &bm.extents[i];
        for (j = 0; j < ext->length_blocks; j++)
        {
            Set_Bit(inst->blockBitmap, ext->start_block + j);
        }
    }

    inst->bitmapDirty = false; /* important: don’t mark dirty just by mounting */
    return 0;
}

static int Flush_Block_Bitmap_To_Disk(struct GFS3_Instance *inst)
{
    if (!inst->bitmapDirty)
        return 0;

    struct gfs3_inode bm;
    int rc = Get_Inode(inst, GFS3_INUM_BLOCK_BITMAP, &bm);
    unsigned int bit, j;
    int i;
    if (rc != 0)
        return rc;

    unsigned int wantBytes = Bitmap_Bytes(inst->sb.blocks_per_disk);
    if (bm.size < wantBytes)
        return EINVALIDFS;

    unsigned char *raw = (unsigned char *)Malloc(wantBytes);
    if (!raw)
        return ENOMEM;
    memset(raw, 0, wantBytes);

    for (bit = 0; bit < inst->sb.blocks_per_disk; bit++)
    {
        if (Is_Bit_Set(inst->blockBitmap, bit))
        {
            raw[bit >> 3] |= (1u << (bit & 7));
        }
    }

    unsigned int written = 0;

    for (i = 0; i < GFS3_EXTENTS && written < wantBytes; i++)
    {
        struct gfs3_extent *ext = &bm.extents[i];
        if (ext->length_blocks == 0)
            continue;

        for (j = 0; j < ext->length_blocks && written < wantBytes; j++)
        {
            gfs3_blocknum blk = ext->start_block + j;
            struct FS_Buffer *fs_buf;

            rc = Get_FS_Buffer(inst->bufCache, blk, &fs_buf);
            if (rc != 0)
            {
                Free(raw);
                return EIO;
            }

            unsigned int chunk = 512;
            if (chunk > (wantBytes - written))
                chunk = wantBytes - written;

            memcpy(fs_buf->data, raw + written, chunk);
            if (chunk < 512)
                memset((char *)fs_buf->data + chunk, 0, 512 - chunk);

            Modify_FS_Buffer(inst->bufCache, fs_buf);
            Release_FS_Buffer(inst->bufCache, fs_buf);

            written += chunk;
        }
    }

    Free(raw);

    if (written < wantBytes)
        return EIO;

    inst->bitmapDirty = false;
    return 0;
}
/* ----------------------------------------------------------------------
 * Implementation of VFS operations
 * ---------------------------------------------------------------------- */

/*
 * Get metadata for given file.
 */
static int
GFS3_FStat(struct File *file, struct VFS_File_Stat *stat)
{
    struct GFS3_File *gfs3_file = (struct GFS3_File *)file->fsData;
    struct gfs3_inode *inode = &gfs3_file->inode;
    struct GFS3_Instance *inst = gfs3_file->fs;

    int rc = Refresh_Inode(inst, gfs3_file);
    if (rc != 0)
        return EIO;

    memset(stat, 0, sizeof(*stat));

    stat->size = inode->size;
    stat->isDirectory = (inode->type == GFS3_DIRECTORY);
    stat->isSetuid = 0;

    DPRINT("FSTAT: ino=%u size=%u isDir=%d\n",
           gfs3_file->ino,
           inode->size,
           (inode->type == GFS3_DIRECTORY));

    return 0;
}

/*
 * Read data from current position in file.
 */
static int GFS3_Read(struct File *file, void *buf, ulong_t numBytes)
{
    struct GFS3_File *gfs3_file = (struct GFS3_File *)file->fsData;
    struct GFS3_Instance *inst = gfs3_file->fs;
    char *out_buf = (char *)buf;
    ulong_t pos = file->filePos;
    int totalRead = 0;

    int rc = Refresh_Inode(inst, gfs3_file);
    if (rc != 0)
        return EIO;

    if (!(file->mode & O_READ))
    {
        return EACCESS;
    }

    // EOF?
    if (pos >= gfs3_file->inode.size)
    {
        return 0;
    }

    // Don't read past end of file
    if (pos + numBytes > gfs3_file->inode.size)
    {
        numBytes = gfs3_file->inode.size - pos;
    }

    while (numBytes > 0)
    {
        gfs3_blocknum blk;
        if (Get_Block_Number(&gfs3_file->inode, pos, &blk) != 0)
        {
            return (totalRead > 0) ? totalRead : EIO;
        }

        unsigned int Block_Size = 512;
        unsigned int Block_Offset = pos % Block_Size;
        unsigned int Chunk_Size = Block_Size - Block_Offset;

        if (Chunk_Size > numBytes)
            Chunk_Size = numBytes;

        if (blk == 0)
        {
            memset(out_buf + totalRead, 0, Chunk_Size);
        }
        else
        {
            struct FS_Buffer *fs_buf;
            if (Get_FS_Buffer(inst->bufCache, blk, &fs_buf) != 0)
            {
                return (totalRead > 0) ? totalRead : EIO;
            }
            memcpy(out_buf + totalRead, (char *)fs_buf->data + Block_Offset, Chunk_Size);
            Release_FS_Buffer(inst->bufCache, fs_buf);
        }

        pos += Chunk_Size;
        numBytes -= Chunk_Size;
        totalRead += Chunk_Size;
    }
    file->filePos = pos;
    return totalRead;
}

/*
 * Write data to current position in file.
 */
static int GFS3_Write(struct File *file, void *buf, ulong_t numBytes)
{
    struct GFS3_File *gfs3_file = (struct GFS3_File *)file->fsData;
    struct GFS3_Instance *inst = gfs3_file->fs;
    char *in_buf = (char *)buf;
    ulong_t pos = file->filePos;
    ulong_t remaining = numBytes;
    int totalWritten = 0;
    int rc;

    rc = Refresh_Inode(inst, gfs3_file);
    if (rc != 0)
        return EIO;

    if (!(file->mode & O_WRITE))
    {
        return EACCESS;
    }

    if (gfs3_file->inode.type != GFS3_FILE)
    {
        return EACCESS;
    }

    while (remaining > 0)
    {
        rc = Ensure_Block_For_Offset(inst, &gfs3_file->inode, pos);
        if (rc != 0)
        {
            if (totalWritten > 0)
                break;
            return rc;
        }

        gfs3_blocknum blk;
        rc = Get_Block_Number(&gfs3_file->inode, pos, &blk);
        if (rc != 0)
        {
            if (totalWritten > 0)
                break;
            return EIO;
        }

        unsigned int Block_Size = 512;
        unsigned int Block_Offset = pos % Block_Size;
        unsigned int Chunk_Size = Block_Size - Block_Offset;

        if (Chunk_Size > remaining)
        {
            Chunk_Size = remaining;
        }

        struct FS_Buffer *fs_buf;
        rc = Get_FS_Buffer(inst->bufCache, blk, &fs_buf);
        if (rc != 0)
        {
            if (totalWritten > 0)
                break;
            return EIO;
        }

        memcpy((char *)fs_buf->data + Block_Offset, in_buf + totalWritten, Chunk_Size);

        Modify_FS_Buffer(inst->bufCache, fs_buf);
        Release_FS_Buffer(inst->bufCache, fs_buf);

        pos += Chunk_Size;
        remaining -= Chunk_Size;
        totalWritten += Chunk_Size;

        if (pos > gfs3_file->inode.size)
        {
            gfs3_file->inode.size = pos;
        }
    }

    if (totalWritten > 0)
    {
        file->filePos = pos;
        file->endPos = gfs3_file->inode.size;
        if (Put_Inode(inst, gfs3_file->ino, &gfs3_file->inode) != 0)
        {
            return EIO;
        }
    }
    return totalWritten;
}

/*
 * Seek to a position in file; returns 0 on success.
 */
static int GFS3_Seek(struct File *file, ulong_t pos)
{
    file->filePos = pos;
    return 0;
}

/*
 * Close a file.
 */
static int GFS3_Close(struct File *file)
{
    if (file != NULL)
    {
        struct GFS3_File *gfs3_file = (struct GFS3_File *)file->fsData;
        if (gfs3_file != NULL)
        {
            Free(gfs3_file);
            file->fsData = 0;
        }
    }
    return 0;
}

/*static*/ struct File_Ops s_gfs3FileOps = {
    &GFS3_FStat,
    &GFS3_Read,
    &GFS3_Write,
    &GFS3_Seek,
    &GFS3_Close,
    0, /* Read_Entry */
};

/*
 * Stat operation for an already open directory.
 */
static int GFS3_FStat_Directory(struct File *dir,
                                struct VFS_File_Stat *stat)
{
    struct GFS3_Dir *gfs3_dir = (struct GFS3_Dir *)dir->fsData;
    memset(stat, 0, sizeof(*stat));

    stat->size = gfs3_dir->inode.size;
    stat->isDirectory = 1;

    return 0;
}

/*
 * Directory Close operation.
 */
static int GFS3_Close_Directory(struct File *dir)
{
    struct GFS3_Dir *gfs3_dir = (struct GFS3_Dir *)dir->fsData;
    if (gfs3_dir != NULL)
    {
        Free(gfs3_dir);
        dir->fsData = 0;
    }
    return 0;
}

/*
 * Read a directory entry from an open directory.
 */
static int GFS3_Read_Entry(struct File *dir, struct VFS_Dir_Entry *entry)
{
    struct GFS3_Dir *gfs3_dir = (struct GFS3_Dir *)dir->fsData;
    struct GFS3_Instance *inst = gfs3_dir->fs;

    while (gfs3_dir->dirPos < gfs3_dir->inode.size)
    {
        ulong_t pos = gfs3_dir->dirPos;
        gfs3_blocknum blk;
        struct FS_Buffer *fs_buf;
        unsigned int blockSize = 512;
        unsigned int blockOffset = pos % blockSize;

        if (Get_Block_Number(&gfs3_dir->inode, pos, &blk) != 0)
            return EIO;

        if (Get_FS_Buffer(inst->bufCache, blk, &fs_buf) != 0)
            return EIO;

        struct gfs3_dirent *dirent =
            (struct gfs3_dirent *)((char *)fs_buf->data + blockOffset);

        if (dirent->entry_length == 0)
        {
            Release_FS_Buffer(inst->bufCache, fs_buf);
            gfs3_dir->dirPos = (pos / blockSize + 1) * blockSize;
            continue;
        }

        ulong_t recSize = 4 + dirent->entry_length;

        if (dirent->inum == 0 || dirent->name_length == 0)
        {
            Release_FS_Buffer(inst->bufCache, fs_buf);
            gfs3_dir->dirPos = pos + recSize;
            continue;
        }

        memset(entry, 0, sizeof(*entry));

        int name_len = dirent->name_length;
        if (name_len >= (int)sizeof(entry->name))
            name_len = sizeof(entry->name) - 1;

        memcpy(entry->name, dirent->name, name_len);
        entry->name[name_len] = '\0';

        struct gfs3_inode child;
        if (Get_Inode(inst, dirent->inum, &child) != 0)
        {
            Release_FS_Buffer(inst->bufCache, fs_buf);
            return EIO;
        }

        entry->stats.size = child.size;
        entry->stats.isDirectory = (child.type == GFS3_DIRECTORY);
        entry->stats.isSetuid = 0;
        gfs3_dir->dirPos = pos + recSize;

        Release_FS_Buffer(inst->bufCache, fs_buf);
        return 0;
    }

    return VFS_NO_MORE_DIR_ENTRIES;
}

/*static*/ struct File_Ops s_gfs3DirOps = {
    &GFS3_FStat_Directory,
    0, /* Read */
    0, /* Write */
    0, /* Seek */
    &GFS3_Close_Directory,
    &GFS3_Read_Entry,
};

/*
 * Open a file named by given path.
 */
static int GFS3_Open(struct Mount_Point *mountPoint, const char *path,
                     int mode, struct File **pFile)
{
    struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
    gfs3_inodenum inum = GFS3_INUM_ROOT;
    struct gfs3_inode inode;

    if (Get_Inode(inst, inum, &inode) != 0)
        return EIO;

    const char *ptr = path;

    while (*ptr == '/')
    {
        ptr++;
    }

    if (*ptr == '\0')
    {
        return ENOTFOUND;
    }

    char name[256];

    while (*ptr != '\0')
    {
        int len = 0;

        while (ptr[len] != '/' && ptr[len] != '\0')
        {
            name[len] = ptr[len];
            len++;
        }
        name[len] = '\0';

        // Skip slash for next iteration
        ptr += len;
        if (*ptr == '/')
        {
            ptr++;
        }

        // Lookup name in directory
        if (inode.type != GFS3_DIRECTORY)
        {
            return ENOTDIR;
        }

        bool last = (*ptr == '\0');

        int found_inum = Lookup_In_Directory(inst, &inode, name);
        if (found_inum < 0)
        {
            if (last && (mode & O_CREATE))
            {
                return Create_File_In_Directory(mountPoint, inst, inum, &inode, name, mode, pFile);
            }

            return ENOTFOUND;
        }

        inum = found_inum;
        if (Get_Inode(inst, inum, &inode) != 0)
            return EIO;
    }
    struct GFS3_File *gfs3_file = (struct GFS3_File *)Malloc(sizeof(struct GFS3_File));
    if (gfs3_file == 0)
    {
        return ENOMEM;
    }

    gfs3_file->fs = inst;
    gfs3_file->ino = inum;
    gfs3_file->inode = inode;

    *pFile = Allocate_File(&s_gfs3FileOps, 0, inode.size, gfs3_file, mode, mountPoint);
    if (*pFile == NULL)
    {
        Free(gfs3_file);
        return ENOMEM;
    }

    return 0;
}

/*
 * Create a directory named by given path.
 */
static int GFS3_Create_Directory(struct Mount_Point *mountPoint, const char *path)
{
    struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
    gfs3_inodenum parent_inum = GFS3_INUM_ROOT;
    struct gfs3_inode parent_inode;
    const char *p, *end, *cur;
    char name[256];
    int rc;

    if (path == 0)
        return EINVALID;

    /* Load root inode */
    if (Get_Inode(inst, parent_inum, &parent_inode) != 0)
        return EIO;

    /* Skip leading slashes */
    p = path;
    while (*p == '/')
        p++;

    /* path was just "/" or slashes */
    if (*p == '\0')
        return EINVALID;

    /* Trim trailing slashes, working on the trimmed substring */
    end = p + strlen(p);
    while (end > p && *(end - 1) == '/')
        end--;

    if (p >= end)
        return EINVALID;

    cur = p;

    /* Walk all path components; final one will be the new directory name */
    while (1)
    {
        int len = 0;

        if (cur >= end)
            return EINVALID; /* should not happen */

        /* Extract next component into name[] */
        while (cur + len < end && cur[len] != '/')
        {
            if (len >= (int)sizeof(name) - 1)
                return EINVALID; /* name too long for our buffer */
            name[len] = cur[len];
            len++;
        }
        name[len] = '\0';

        cur += len;

        /* If we've consumed the whole path, this is the final component */
        if (cur >= end)
            break;

        /* Skip any extra '/' between components */
        while (cur < end && *cur == '/')
            cur++;

        /* Walk down into this existing directory component */
        if (parent_inode.type != GFS3_DIRECTORY)
            return ENOTDIR;

        gfs3_inodenum child_inum = Lookup_In_Directory(inst, &parent_inode, name);

        parent_inum = child_inum;
        if (Get_Inode(inst, parent_inum, &parent_inode) != 0)
            return EIO;
    }

    /* name now holds the new directory's basename */
    if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0)
        return EINVALID;

    if (parent_inode.type != GFS3_DIRECTORY)
        return ENOTDIR;

    /* Fail if an entry by this name already exists in the parent */
    if (Lookup_In_Directory(inst, &parent_inode, name) >= 0)
        return EEXIST;

    /* Allocate a fresh inode for the new directory */
    gfs3_inodenum new_inum;
    struct gfs3_inode new_inode;

    rc = Find_Free_Inode(inst, &new_inum);
    if (rc != 0)
        return rc;

    memset(&new_inode, 0, sizeof(new_inode));
    new_inode.type = GFS3_DIRECTORY;
    new_inode.size = 0;

    /* Add "." and ".." entries into the new directory */
    rc = Add_Dirent(inst, &new_inode, new_inum, ".");
    if (rc != 0)
        return rc;

    rc = Add_Dirent(inst, &new_inode, parent_inum, "..");
    if (rc != 0)
        return rc;

    /* Persist the new directory inode */
    rc = Put_Inode(inst, new_inum, &new_inode);
    if (rc != 0)
        return rc;

    /* Add an entry for the new directory in the parent directory */
    rc = Add_Dirent(inst, &parent_inode, new_inum, name);
    if (rc != 0)
        return rc;

    /* Persist the updated parent inode */
    return Put_Inode(inst, parent_inum, &parent_inode);
}

/*
 * Open a directory named by given path.
 */
static int GFS3_Open_Directory(struct Mount_Point *mountPoint,
                               const char *path, struct File **pDir)
{
    struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
    gfs3_inodenum inum = GFS3_INUM_ROOT;
    struct gfs3_inode inode;

    if (Get_Inode(inst, inum, &inode) != 0)
        return EIO;

    char name[256];
    const char *ptr = path;

    while (*ptr == '/')
    {
        ptr++;
    }

    while (*ptr != '\0')
    {
        int len = 0;

        while (ptr[len] != '/' && ptr[len] != '\0')
        {
            name[len] = ptr[len];
            len++;
        }
        name[len] = '\0';

        // Skip slash for next iteration
        ptr += len;
        if (*ptr == '/')
        {
            ptr++;
        }

        // Lookup name in directory
        if (inode.type != GFS3_DIRECTORY)
        {
            return ENOTDIR;
        }

        int found_inum = Lookup_In_Directory(inst, &inode, name);
        if (found_inum < 0)
        {
            return ENOTFOUND;
        }

        inum = found_inum;
        if (Get_Inode(inst, inum, &inode) != 0)
            return EIO;
    }

    if (inode.type != GFS3_DIRECTORY)
    {
        return ENOTDIR;
    }

    struct GFS3_Dir *gfs3_dir = (struct GFS3_Dir *)Malloc(sizeof(struct GFS3_Dir));
    if (gfs3_dir == 0)
    {
        return ENOMEM;
    }

    gfs3_dir->fs = inst;
    gfs3_dir->ino = inum;
    gfs3_dir->inode = inode;
    gfs3_dir->dirPos = 0;

    *pDir = Allocate_File(&s_gfs3DirOps, 0, inode.size, gfs3_dir, O_READ, mountPoint);
    if (*pDir == NULL)
    {
        Free(gfs3_dir);
        return ENOMEM;
    }

    return 0;
}

/*
 * Open a directory named by given path.
 */
static int GFS3_Delete(struct Mount_Point *mountPoint, const char *path,
                       bool recursive)
{
    struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
    gfs3_inodenum inum = GFS3_INUM_ROOT;
    struct gfs3_inode inode;

    if (Get_Inode(inst, inum, &inode) != 0)
        return EIO;

    char name[256];
    const char *ptr = path;
    gfs3_inodenum parent_inum = 0;
    struct gfs3_inode parent_inode;

    while (*ptr == '/')
    {
        ptr++;
    }

    if (*ptr == '\0')
    {
        return EINVALID;
    }

    while (*ptr != '\0')
    {
        int len = 0;

        while (ptr[len] != '/' && ptr[len] != '\0')
        {
            if (len >= (int)sizeof(name) - 1)
                return EINVALID;

            name[len] = ptr[len];
            len++;
        }
        name[len] = '\0';

        // Skip slash for next iteration
        ptr += len;
        if (*ptr == '/')
        {
            ptr++;
        }

        // Lookup name in directory
        if (inode.type != GFS3_DIRECTORY)
        {
            return ENOTDIR;
        }

        parent_inum = inum;
        parent_inode = inode;

        int found_inum = Lookup_In_Directory(inst, &inode, name);
        if (found_inum < 0)
        {
            return ENOTFOUND;
        }

        inum = found_inum;
        if (Get_Inode(inst, inum, &inode) != 0)
            return EIO;
    }

    if (parent_inum == 0)
    {
        return EINVALID;
    }

    int rc = Delete_Inode_Recursive(inst, inum, &inode, recursive);
    if (rc != 0)
        return rc;

    rc = Remove_Dirent(inst, &parent_inode, name);

    if (rc != 0)
        return rc;

    rc = Put_Inode(inst, parent_inum, &parent_inode);
    return rc;
}

/*
 * Get metadata (size, permissions, etc.) of file named by given path.
 */
static int GFS3_Stat(struct Mount_Point *mountPoint, const char *path,
                     struct VFS_File_Stat *stat)
{
    struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
    gfs3_inodenum inum = GFS3_INUM_ROOT;
    struct gfs3_inode inode;

    if (Get_Inode(inst, inum, &inode) != 0)
        return EIO;

    char name[256];
    const char *ptr = path;

    while (*ptr == '/')
        ptr++;

    while (*ptr != '\0')
    {
        int len = 0;

        while (ptr[len] != '/' && ptr[len] != '\0')
        {
            name[len] = ptr[len];
            len++;
        }
        name[len] = '\0';

        ptr += len;
        if (*ptr == '/')
            ptr++;

        if (inode.type != GFS3_DIRECTORY)
            return ENOTDIR;

        int found_inum = Lookup_In_Directory(inst, &inode, name);
        if (found_inum < 0)
            return ENOTFOUND;

        inum = found_inum;
        if (Get_Inode(inst, inum, &inode) != 0)
            return EIO;
    }

    memset(stat, 0, sizeof(*stat));
    stat->size = inode.size;
    stat->isDirectory = (inode.type == GFS3_DIRECTORY);

    return 0;
}

/*
 * Synchronize the filesystem data with the disk
 * (i.e., flush out all buffered filesystem data).
 */
static int GFS3_Sync(struct Mount_Point *mountPoint)
{
    struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
    if (inst == 0)
        return EINVALID;

    int rc = Flush_Block_Bitmap_To_Disk(inst);
    if (rc != 0)
        return rc;

    Sync_FS_Buffer_Cache(inst->bufCache);
    return 0;
}

static int GFS3_Disk_Properties(struct Mount_Point *mountPoint,
                                unsigned int *block_size,
                                unsigned int *blocks_in_disk)
{
    *block_size = 512;

    if (mountPoint->fsData != 0)
    {
        struct GFS3_Instance *inst = (struct GFS3_Instance *)mountPoint->fsData;
        *blocks_in_disk = inst->sb.blocks_per_disk;
    }
    else
    {
        *blocks_in_disk = 0;
    }

    return 0;
}

/*static*/ struct Mount_Point_Ops s_gfs3MountPointOps = {
    &GFS3_Open,
    &GFS3_Create_Directory,
    &GFS3_Open_Directory,
    &GFS3_Stat,
    &GFS3_Sync,
    &GFS3_Delete,
    0, /* Rename  */
    0, /* Link  */
    0, /* SymLink  */
    0, /* setuid  */
    0, /* acl  */
    &GFS3_Disk_Properties,
};

static int GFS3_Format(struct Block_Device *blockDev
                       __attribute__((unused)))
{
    TODO_P(PROJECT_GFS3,
           "DO NOT IMPLEMENT: There is no format operation for GFS3");
    return EUNSUPPORTED;
}

static int GFS3_Mount(struct Mount_Point *mountPoint)
{
    Print("DEBUG: GFS3_Mount called!\n");
    struct GFS3_Instance *gfs3Inst = (struct GFS3_Instance *)Malloc(sizeof(struct GFS3_Instance));
    if (gfs3Inst == 0)
    {
        return ENOMEM;
    }

    gfs3Inst->nextInum = 1;
    gfs3Inst->dev = mountPoint->dev;
    gfs3Inst->bufCache = Create_FS_Buffer_Cache(mountPoint->dev, 512);
    if (gfs3Inst->bufCache == 0)
    {
        Free(gfs3Inst);
        return ENOMEM;
    }

    struct FS_Buffer *buf;
    if (Get_FS_Buffer(gfs3Inst->bufCache, 0, &buf) != 0)
    {
        Print("DEBUG: GFS3_Mount failed to read Block 0 (EIO)\n");
        Destroy_FS_Buffer_Cache(gfs3Inst->bufCache);
        Free(gfs3Inst);
        return EIO;
    }

    struct gfs3_superblock *disk_sb = (struct gfs3_superblock *)((char *)buf->data + PFAT_BOOT_RECORD_OFFSET);

    memcpy(&gfs3Inst->sb, disk_sb, sizeof(struct gfs3_superblock));

    Print("DEBUG: SB.magic=%x version=%x inode_zero=%u ninodes=%u blocks=%u\n",
          gfs3Inst->sb.gfs3_magic,
          gfs3Inst->sb.gfs3_version,
          gfs3Inst->sb.block_with_inode_zero,
          gfs3Inst->sb.number_of_inodes,
          gfs3Inst->sb.blocks_per_disk);

    if (gfs3Inst->sb.gfs3_magic != GFS3_MAGIC || gfs3Inst->sb.gfs3_version != GFS3_VERSION)
    {
        Print("Invalid GFS3 Magic: %x\n", gfs3Inst->sb.gfs3_magic);
        Release_FS_Buffer(gfs3Inst->bufCache, buf);
        Destroy_FS_Buffer_Cache(gfs3Inst->bufCache);
        Free(gfs3Inst);
        return EINVALIDFS;
    }

    Release_FS_Buffer(gfs3Inst->bufCache, buf);

    gfs3Inst->blockBitmap = Create_Bit_Set(gfs3Inst->sb.blocks_per_disk);
    if (gfs3Inst->blockBitmap == 0)
    {
        Destroy_FS_Buffer_Cache(gfs3Inst->bufCache);
        Free(gfs3Inst);
        return ENOMEM;
    }

    gfs3Inst->bitmapDirty = false;

    int rc = Load_Block_Bitmap_From_Disk(gfs3Inst);
    if (rc != 0)
    {
        Destroy_Bit_Set(gfs3Inst->blockBitmap);
        Destroy_FS_Buffer_Cache(gfs3Inst->bufCache);
        Free(gfs3Inst);
        return rc;
    }

    mountPoint->fsData = gfs3Inst;
    mountPoint->ops = &s_gfs3MountPointOps;
    return 0;
}

static struct Filesystem_Ops s_gfs3FilesystemOps = {
    &GFS3_Format,
    &GFS3_Mount,
};

/* ----------------------------------------------------------------------
 * Public functions
 * ---------------------------------------------------------------------- */

void Init_GFS3(void)
{
    Register_Filesystem("gfs3", &s_gfs3FilesystemOps);
}