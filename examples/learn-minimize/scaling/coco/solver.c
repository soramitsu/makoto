// The seed has no foreign function pointers. Each invocation borrows its
// own callback, using COCO's c_double(c_void_p) signature for both kinds
// of row. The Makoto adapter owns all storage, validation and arithmetic.
#define main coco_entry
#include <generated.c>
#undef main
#include <float.h>

_Static_assert(sizeof(double) == 8 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
               "COCO requires binary64");
_Static_assert(sizeof(size_t) == 8 && sizeof(uintptr_t) == 8, "expected 64-bit host");
#define API __attribute__((visibility("default")))
typedef double (*Objective)(const void *);

m_u64 COCO_OBJECTIVE(m_usize handle, m_words row) {
    Objective measure = *(Objective *)(uintptr_t)handle;
    double value = measure(row.data);
    uint64_t bits;
    memcpy(&bits, &value, sizeof bits);
    return bits;
}

API size_t search(size_t d, size_t budget, Objective measure) {
    return measure ? COCO_SOLVE(d, budget, 1, 0, 0, (uintptr_t)&measure) : 0;
}

// The historical host discovers the grid ABI by the absence of search_box.
#ifndef COCO_GRID_ONLY
API size_t search_box(size_t d, size_t budget, Objective measure) {
    return measure ? COCO_SOLVE(d, budget, 0, 0, 0, (uintptr_t)&measure) : 0;
}

API intptr_t stop_at(size_t d, size_t budget, uint64_t ceiling, Objective measure) {
    return measure ? COCO_SOLVE(d, budget, 0, 1, ceiling, (uintptr_t)&measure) : 0;
}
#endif
