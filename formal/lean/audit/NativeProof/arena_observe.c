// Included only by the address observer in table_cases.c. Record the
// address while the allocation is live. Emit the events in order after
// the corresponding call or cleanup JSON line.
#include <inttypes.h>

typedef struct {
    char op;
    size_t id;
    uintptr_t address;
    size_t size;
} ArenaEvent;

static ArenaEvent events[LIMIT];
static size_t event_count;

static void capture_event(char op, const Block *b) {
    CHECK(event_count < LIMIT);
    events[event_count++] = (ArenaEvent){op, b->id, (uintptr_t)b->ptr, b->size};
}

static void print_events(void) {
    for (size_t i = 0; i < event_count; ++i) {
        ArenaEvent e = events[i];
        fprintf(stderr, "%c %zu %" PRIuPTR " %zu\n", e.op, e.id, e.address, e.size);
    }
    event_count = 0;
}

#ifdef REUSE_ARENA
// Every slot can hold either a payload or the largest tested bucket.
// Use allocated storage so the arena has no declared element type.
enum { SLOT_BYTES = 48 * MAX_CHAIN, ARENA_BYTES = LIMIT * SLOT_BYTES };
static unsigned char *arena;
static size_t slot_owner[LIMIT], slot_size[LIMIT];

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define ARENA_ASAN 1
#endif
#endif
#if defined(ARENA_ASAN) || defined(__SANITIZE_ADDRESS__)
#include <sanitizer/asan_interface.h>
#define POISON(p, n) __asan_poison_memory_region((p), (n))
#define UNPOISON(p, n) __asan_unpoison_memory_region((p), (n))
#else
#define POISON(p, n) ((void)0)
#define UNPOISON(p, n) ((void)0)
#endif

static void start_arena(void) {
    arena = malloc(ARENA_BYTES);
    CHECK(arena);
    POISON(arena, ARENA_BYTES);
    fprintf(stderr, "B %" PRIuPTR " %d\n", (uintptr_t)arena, ARENA_BYTES);
}

static void *slot_alloc(size_t size, size_t owner) {
    CHECK(owner && size && size <= SLOT_BYTES);
    size_t i = 0;
    while (i < LIMIT && slot_owner[i]) ++i;
    CHECK(i < LIMIT);
    slot_owner[i] = owner;
    slot_size[i] = size;
    unsigned char *p = arena + i * SLOT_BYTES;
    UNPOISON(p, size);
    memset(p, 0, size);
    return p;
}

static void slot_release(const Block *b) {
    size_t i = 0;
    while (i < LIMIT && b->ptr != arena + i * SLOT_BYTES) ++i;
    CHECK(i < LIMIT && slot_owner[i] == b->id && slot_size[i] == b->size);
    POISON(b->ptr, SLOT_BYTES);
    slot_owner[i] = slot_size[i] = 0;
}

static void finish_arena(void) {
    for (size_t i = 0; i < LIMIT; ++i) CHECK(!slot_owner[i] && !slot_size[i]);
    UNPOISON(arena, ARENA_BYTES);
    free(arena);
}

#undef POISON
#undef UNPOISON
#endif
