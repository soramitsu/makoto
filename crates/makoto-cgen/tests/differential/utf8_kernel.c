/* The queried slice ends exactly at the allocation boundary. This gives ASan
 * visibility into tail overreads at every alignment and block size. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../src/utf8.c"

struct specimen { uint8_t bytes[4], leave, used, expected; };
static const struct specimen sequences[] = {
#include <utf8_cases.h>
};
_Static_assert(sizeof(sequences) / sizeof(sequences[0]) == 19 * 5, "incomplete UTF-8 cases");

int main(void) {
    if (!mk_utf8_valid(NULL,0)) return 1;
    for (size_t n = 0; n <= 144; ++n) for (size_t offset = 0; offset < 16; ++offset) {
        uint8_t *allocation = malloc(1 + n + offset);
        if (!allocation) return 2;
        uint8_t *data = allocation + 1 + offset;
        memset(data,'x',n);
        if (!mk_utf8_valid(data,n)) return 3;
        for (size_t i = 0; i < sizeof(sequences) / sizeof(sequences[0]); ++i) {
            struct specimen sample = sequences[i];
            if (sample.leave > n) continue;
            if (sample.used > sample.leave || sample.leave > sizeof(sample.bytes)) return 5;
            memcpy(data+n-sample.leave,sample.bytes,sample.used);
            if (mk_utf8_valid(data,n) != sample.expected) {
                fprintf(stderr, "span %zu offset %zu specimen %zu suffix %u\n",
                        n, offset, i / 5, (unsigned)sample.leave);
                return 4;
            }
            memset(data+n-sample.leave,'x',sample.used);
        }
        free(allocation);
    }
    return 0;
}
