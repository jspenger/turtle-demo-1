#ifndef TL_LOG_H
#define TL_LOG_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct tl_log_stat
{
        int64_t capacity; // total log capacity
        int64_t dur_lo;   // lowest  (durable) offset: [dur_lo, dur_hi) on disk
        int64_t dur_hi;   // highest (durable) offset: [dur_lo, dur_hi) on disk
        int64_t nxt;      // next offset to be written: nxt >= dur_hi
};

// Setup the log. Must be called before other functions are called. Failure
// requires restart.
// Return 0 on success; -1 on failure (restart required).
int64_t tl_log_setup(void);

// Append buf[0..count] bytes to log. Made durable by call to `tl_log_flush`.
// Return new `nxt`; -1 on max capacity; -1 on failure.
int64_t tl_log_append(const void *buf, uint64_t count);

// Read up to count bytes from log starting at offset into buf.
// Return number of bytes read; -1 if arguments are invalid (count is 0, offset
// not in range [dur_lo, dur_hi); -1 on failure.
int64_t tl_log_read(void *buf, uint64_t count, int64_t offset);

// Truncate prefix up to (excluding) offset: [0..offset). Made durable by call
// to `tl_log_flush`.
// Return 0 on success; -1 on failure.
int64_t tl_log_truncate_prefix(int64_t offset);

// Flush log to durable disk. Set dur_hi to nxt. Make truncate durable. Failure
// requires restart.
// Return 0 on success; -1 on failure (restart required).
int64_t tl_log_flush(void);

// Write log status to st.
// Return 0 on success; -1 on failure.
int64_t tl_log_stat(struct tl_log_stat *st);

#ifdef __cplusplus
}
#endif

#endif // TL_LOG_H
