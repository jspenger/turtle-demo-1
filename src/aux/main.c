#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/random.h>

#include "tl_file.h"
#include "tl_log.h"

int main(void)
{
        struct tl_log_stat st;
        uint64_t buf;
        int64_t nxt;
        int64_t i;
        // setup
        if (tl_log_setup())
        {
                exit(1);
        }
        // append to log
        if (getrandom(&buf, 8, 0) != 8)
        {
                exit(1);
        }
        buf = buf % 64;
        nxt = tl_log_append(&buf, 8);
        if (nxt < 0)
        {
                exit(1);
        }
        // flush
        if (tl_log_flush() != 0)
        {
                exit(1);
        }
        // print stat
        if (tl_log_stat(&st) != 0)
        {
                exit(1);
        }
        printf("capacity=%ld dur_lo=%ld dur_hi=%ld nxt=%ld\n", st.capacity, st.dur_lo, st.dur_hi, st.nxt);
        // print log
        for (i = st.dur_lo; i < st.dur_hi; i += 8)
        {
                if (tl_log_read(&buf, 8, i) != 8)
                {
                        exit(1);
                }
                printf("%lu%c", buf, i + 8 < st.dur_hi ? ' ' : '\n');
        }
        exit(0);
}
