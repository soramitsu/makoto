// Replace realloc and free of one program and record what it does with
// them, so that a native program and the seed's C can be compared. Link
// this object with either. HEAP_LOG names the file for the record and
// HEAP_FAIL is the number of the allocation that fails, 0 for none.
// The record has a line for every allocation, with its size and a number
// for the block that it extends, and one for every release. Its last line
// counts the blocks that are still held at the end.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef __APPLE__
#include <malloc/malloc.h>
static void *extend(void *p, size_t size) { return malloc_zone_realloc(malloc_default_zone(), p, size); }
static void release(void *p, int ours) {
    if (ours) memset(p, 0xdd, malloc_size(p));
    malloc_zone_free(malloc_default_zone(), p);
}
#else
// A static musl has no other name for the functions replaced here. So each
// block gets pages of its own, with its size in front, and a use after its
// release stops the program. The blocks of the library itself stay.
#include <sys/mman.h>
enum { FRONT = 4096 };
static void *extend(void *p, size_t size) {
    if (size > SIZE_MAX / 2) return NULL;
    size_t *block = mmap(NULL, size + FRONT, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (block == MAP_FAILED) return NULL;
    *block = size;
    void *q = (char *)block + FRONT;
    if (p) {
        size_t *old = (size_t *)(void *)((char *)p - FRONT);
        memcpy(q, p, *old < size ? *old : size);
        munmap(old, *old + FRONT);
    }
    return q;
}
static void release(void *p, int ours) {
    size_t *block = (size_t *)(void *)((char *)p - FRONT);
    if (ours) munmap(block, *block + FRONT);
}
#endif

enum { ROOM = 1 << 20 };
// The live blocks, by address, in an open table.
static struct { void *at; long number; } table[ROOM];
static long blocks, live, calls, target = -1;
static FILE *record;

static size_t find(void *p) {
    size_t i = ((uintptr_t)p >> 4) * 11400714819323198485u >> 44;
    while (table[i].at && table[i].at != p) i = (i + 1) % ROOM;
    return i;
}

static void add(void *p, long number) {
    size_t i = find(p);
    table[i].at = p;
    table[i].number = number;
    live++;
    if (live > ROOM / 2) { fputs("heap.c: too many blocks\n", stderr); _Exit(99); }
}

static void drop(size_t i) {
    table[i].at = NULL;
    live--;
    // Close the gap that the entry leaves.
    for (size_t k = (i + 1) % ROOM; table[k].at; k = (k + 1) % ROOM) {
        void *p = table[k].at;
        table[k].at = NULL;
        size_t to = find(p);
        table[to].at = p;
        table[to].number = table[k].number;
    }
}

// Every program leaves a record, also one that never allocates.
__attribute__((constructor)) static void start(void) {
    if (target >= 0) return;
    const char *fail = getenv("HEAP_FAIL"), *name = getenv("HEAP_LOG");
    target = fail ? atol(fail) : 0;
    if (name) record = fopen(name, "w");
}

void *realloc(void *p, size_t size) {
    start();
    size_t i = p ? find(p) : 0;
    long number = p && table[i].at ? table[i].number : 0;
    if (p && !number) { fputs("heap.c: realloc of a foreign block\n", stderr); _Exit(99); }
    calls++;
    if (record) fprintf(record, "take %zu for %ld%s\n", size, number, calls == target ? ", refused" : "");
    if (calls == target) return NULL;
    void *q = extend(p, size);
    if (!q) { if (record) fputs("no memory\n", record); return NULL; }
    if (p) drop(i); else number = ++blocks;
    add(q, number);
    // Undefined contents differ from run to run without this.
    return q;
}

void free(void *p) {
    start();
    if (!p) return;
    size_t i = find(p);
    int ours = table[i].at != NULL;
    if (ours) {
        if (record) fprintf(record, "give %ld\n", table[i].number);
        drop(i);
    }
    release(p, ours);
}

__attribute__((destructor)) static void stop(void) {
    if (record) { fprintf(record, "held at the end %ld\n", live); fclose(record); }
}
