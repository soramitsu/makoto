// The seed cannot pass a native function pointer. This test-only shim
// forwards the borrowed row and counts invocations of the synchronous ABI.
#include "abi-generated.c"

typedef double (*Objective)(const void *);
extern size_t ENTRY(size_t, size_t, Objective);
static size_t width, sample, calls;

static double observe(const void *row) {
    m_u64 bits = CHECK_ROW(GRID, sample, calls++, (m_words){row, width});
    double result;
    memcpy(&result, &bits, sizeof result);
    return result;
}

m_usize INVOKE(m_usize d, m_usize budget, m_usize test, m_mut counts) {
    width = d;
    sample = test;
    calls = 0;
    size_t result = ENTRY(d, budget, observe);
    counts.data[0] = calls;
    return result;
}
