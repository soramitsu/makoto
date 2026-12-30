// Darwin ARM64 ABI for the staged public library. All entries are selected
// from the checked Core. Conformance and timing use separate executables.
#include <dlfcn.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t *ptr; size_t len; } Slice;
typedef struct { uint32_t tag; } Layout;
typedef struct {
    Layout layout;
    size_t align, pos;
    uint8_t failed, compact;
    size_t open;
} Writer;
typedef struct { uint8_t bytes[65535]; size_t used; } Text;
typedef struct { uint8_t present; size_t value; } Optional;
typedef struct { uint8_t sentinel; } Unit;
_Static_assert(sizeof(Text) == 65544 && sizeof(Writer) == 40 && sizeof(Optional) == 16,
               "unexpected public writer ABI");

static Text (*empty)(void);
static uint8_t (*assign)(Text *, const Slice *);
static size_t (*length)(const Text *);
static Writer (*start)(Layout, size_t);
static Unit (*write_text)(Writer *, Slice *, const Text *);
static Optional (*seal)(const Writer *, Slice *, const Slice *);

static void load(void) {
    if (empty) return;
    void *library = dlopen("./library.dylib", RTLD_NOW | RTLD_LOCAL);
    if (!library) abort();
    void **table = dlsym(library, "makoto_core_entries");
    if (!table) abort();
    const size_t ids[6] = { WRITER_CORE_ENTRIES };
    empty = table[ids[0]];
    assign = table[ids[1]];
    length = table[ids[2]];
    start = table[ids[3]];
    write_text = table[ids[4]];
    seal = table[ids[5]];
    if (!empty || !assign || !length || !start || !write_text || !seal) abort();
}

static uint8_t prepare(Text *value, const uint8_t *bytes, size_t size) {
    Slice input = {(uint8_t *)bytes, size};
    uint8_t ok = assign(value, &input);
    if (ok > 1 || input.ptr != bytes || input.len != size) abort();
    return ok;
}

static size_t cursor(Optional result) {
    if (result.present > 1 || (result.present && result.value == 0)) abort();
    return result.present ? result.value : 0;
}

#ifdef BENCHMARK
#ifndef INDIVIDUAL
static Text entries[16];
#endif
static Text *retained[16];

_Bool prepare_text(size_t slot, const uint8_t *bytes, size_t size) {
    if (slot >= 16 || retained[slot]) abort();
    load();
#ifdef INDIVIDUAL
    Text *value = malloc(sizeof(Text));
    if (!value) abort();
#else
    Text *value = &entries[slot];
#endif
    *value = empty();
    if (!prepare(value, bytes, size)) {
#ifdef INDIVIDUAL
        free(value);
#endif
        return 0;
    }
    if (length(value) != size) abort();
    retained[slot] = value;
    return 1;
}

void release_text(size_t slot) {
    if (slot >= 16 || !retained[slot]) abort();
#ifdef INDIVIDUAL
    free(retained[slot]);
#endif
    retained[slot] = NULL;
}

size_t encode_text(uint8_t *out, size_t cap, const uint8_t *schema, size_t slot, size_t alignment) {
    if (slot >= 16 || !retained[slot]) abort();
    Slice dest = {out, cap}, hash = {(uint8_t *)schema, 16};
    Writer w = start((Layout){1}, alignment);
    write_text(&w, &dest, retained[slot]);
    if (dest.ptr != out || dest.len != cap) abort();
    return cursor(seal(&w, &dest, &hash));
}
#else
static Text text;
static Writer writer;

void abi_empty(void) {
    load();
    text = empty();
}

_Bool abi_assign(const uint8_t *input, size_t size) {
    return prepare(&text, input, size);
}

size_t abi_snapshot(uint8_t *out, size_t cap) {
    if (cap != sizeof(text.bytes)) abort();
    memcpy(out, text.bytes, cap);
    return length(&text);
}

_Bool abi_start(size_t alignment) {
    writer = start((Layout){1}, alignment);
    if (writer.failed > 1) abort();
    return !writer.failed;
}

size_t abi_pos(void) { return writer.pos; }

_Bool abi_write(uint8_t *out, size_t cap) {
    Slice dest = {out, cap};
    write_text(&writer, &dest, &text);
    if (writer.failed > 1 || dest.ptr != out || dest.len != cap) abort();
    return !writer.failed;
}

size_t abi_seal(uint8_t *out, size_t cap, const uint8_t *schema, size_t len) {
    Slice dest = {out, cap}, hash = {(uint8_t *)schema, len};
    Optional result = seal(&writer, &dest, &hash);
    if (dest.ptr != out || dest.len != cap || hash.ptr != schema || hash.len != len) abort();
    return cursor(result);
}
#endif
