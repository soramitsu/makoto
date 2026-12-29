/* Run one Makoto-selected call per process. The checked runtime may exit
   after writing its source diagnostic. Only open a locally rebuilt image. */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t argument(const char *s) {
    char *end;
    unsigned long n = strtoul(s, &end, 10);
    if (!*s || *end || n > UINT32_MAX) exit(2);
    return (uint32_t)n;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    uint32_t fid = argument(argv[2]), width = argument(argv[3]);
    uint32_t count = argument(argv[4]), size = argument(argv[5]);
    if (fid >= size || (width != 32 && width != 64)) return 2;
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!library) return 2;
    void (*const *entries)(void) = dlsym(library, "makoto_core_entries");
    if (!entries || !entries[fid]) return 2;
    uint64_t value;
    if (width == 32) {
        typedef uint32_t (*fn32)(uint32_t, uint32_t);
        value = ((fn32)entries[fid])((UINT32_C(1) << 31) + 1, count);
    } else {
        typedef uint64_t (*fn64)(uint64_t, uint32_t);
        value = ((fn64)entries[fid])((UINT64_C(1) << 63) + 1, count);
    }
    return printf("%" PRIu64 "\n", value) < 0;
}
