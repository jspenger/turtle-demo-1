#ifndef TL_FILE_H
#define TL_FILE_H

#include <fcntl.h>
#include <stdint.h>
#include <unistd.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef TL_FILE
#define TL_FILE "tl_log.bin"
#endif

#ifndef TL_FILE_SIZE
#define TL_FILE_SIZE INT64_C(1048576)
#endif

int64_t tl_file_setup(void);
int64_t tl_file_pread(void *buf, uint64_t count, int64_t offset);
int64_t tl_file_pwrite(const void *buf, uint64_t count, int64_t offset);
int64_t tl_file_fdatasync(void);

static int tl_file_fd = -1;
static int tl_file_setup_status = 1; // 1: init, 0: setup OK; -1: setup ERR

int64_t tl_file_setup(void)
{
        if (tl_file_setup_status == -1 || tl_file_setup_status == 0)
        {
                return tl_file_setup_status;
        }

        tl_file_fd = open(TL_FILE, O_RDWR);

        if (tl_file_fd < 0 || lseek(tl_file_fd, 0, SEEK_END) < TL_FILE_SIZE)
        {
                tl_file_setup_status = -1;
                return -1;
        }

        tl_file_setup_status = 0;
        return 0;
}

static int tl_file_in_range(int64_t offset, uint64_t count)
{
        return offset >= 0
                        && offset <= TL_FILE_SIZE
                        && count <= (uint64_t)(TL_FILE_SIZE - offset);
}

int64_t tl_file_pread(void *buf, uint64_t count, int64_t offset)
{
        if (tl_file_setup_status || !tl_file_in_range(offset, count) || count == 0)
        {
                return -1;
        }

        return (int64_t)pread(tl_file_fd, buf, count, offset);
}

int64_t tl_file_pwrite(const void *buf, uint64_t count, int64_t offset)
{
        if (tl_file_setup_status || !tl_file_in_range(offset, count))
        {
                return -1;
        }

        return (int64_t)pwrite(tl_file_fd, buf, count, offset);
}

int64_t tl_file_fdatasync(void)
{
        if (tl_file_setup_status)
        {
                return -1;
        }

        return (int64_t)fdatasync(tl_file_fd);
}

#ifdef __cplusplus
}
#endif

#endif // TL_FILE_H
