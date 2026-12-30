// Darwin ARM64 adapter for the three symbols of the fixed-schema image.
#include <dlfcn.h>
#include <stdint.h>
#include <stdlib.h>

static void *(*prepare)(const uint8_t *, size_t);
static void (*release)(void *);
static size_t (*encode)(uint8_t *, size_t, const uint8_t *, const void *, size_t);
static void *retained[16];

_Bool prepare_text(size_t slot, const uint8_t *input, size_t size) {
    if (slot >= 16 || retained[slot]) abort();
    if (!prepare) {
        void *lib = dlopen("./adapter/libnorito_qualified.dylib", RTLD_NOW | RTLD_LOCAL);
        if (!lib) abort();
        prepare = dlsym(lib, "makoto_prepare");
        release = dlsym(lib, "makoto_free");
        encode = dlsym(lib, "makoto_encode_prepared");
        if (!prepare || !release || !encode) abort();
    }
    retained[slot] = prepare(input, size);
    return retained[slot] != NULL;
}

void release_text(size_t slot) {
    if (slot >= 16 || !retained[slot]) abort();
    release(retained[slot]);
    retained[slot] = NULL;
}

size_t encode_text(uint8_t *out, size_t cap, const uint8_t *schema, size_t slot, size_t alignment) {
    if (slot >= 16 || !retained[slot]) abort();
    return encode(out, cap, schema, retained[slot], alignment);
}
