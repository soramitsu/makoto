// Darwin ARM64 entry-table adapter for the seed's reader_api::open hook.
#include <dlfcn.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct { const uint8_t *data; size_t len; } Slice;
typedef struct { size_t start; uint32_t layout; } Frame;
typedef struct { uint8_t tag; Frame value; } OptionalFrame;
typedef OptionalFrame (*Open)(const Slice *, size_t, const Slice *, size_t);
_Static_assert(sizeof(Slice) == 16 && sizeof(Frame) == 16 && sizeof(OptionalFrame) == 24,
               "unexpected frame ABI");

size_t reader_open(const uint8_t *bytes, size_t capacity, size_t used,
                   const uint8_t *schema, size_t length, size_t alignment, size_t layout) {
    static Open entry;
    if (!entry) {
        void *library = dlopen("./library.dylib", RTLD_NOW | RTLD_LOCAL);
        if (!library) abort();
        Open *table = dlsym(library, "makoto_core_entries");
        if (!table || !table[FRAME_CORE_INDEX]) abort();
        entry = table[FRAME_CORE_INDEX];
    }
    Slice input = {bytes, capacity}, hash = {schema, length};
    OptionalFrame result = entry(&input, used, &hash, alignment);
    if (input.data != bytes || input.len != capacity || hash.data != schema || hash.len != length)
        abort();
    if (result.tag == 0) return 0;
    if (result.tag != 1 || result.value.layout != layout || used > capacity ||
        result.value.start < 40 || result.value.start > used) abort();
    return result.value.start;
}
