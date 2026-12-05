/* Split a contiguous, independent range only after the caller has established
   that every source access, store, offset and induction step succeeds. For multiple inputs, in points to the
   caller's array of source pointers. The synchronous join keeps that array
   and any captured scalars alive until the last worker returns. */
#include <string.h>
#if defined(__APPLE__)
#include <dispatch/dispatch.h>
#endif

typedef void (*mk_range_fn)(void *, const void *, size_t, size_t, const uint64_t *);

#if defined(__APPLE__)
typedef struct {
    void *out;
    const void *in;
    size_t count, chunks;
    const uint64_t *args;
    mk_range_fn kernel;
} mk_parallel_job;

static void mk_parallel_chunk(void *context, size_t chunk) {
    const mk_parallel_job *job = context;
    size_t quotient = job->count / job->chunks;
    size_t remainder = job->count % job->chunks;
    size_t first = chunk * quotient + (chunk < remainder ? chunk : remainder);
    size_t count = quotient + (chunk < remainder);
    job->kernel(job->out, job->in, first, count, job->args);
}
#endif

static inline void mk_parallel_apply(void *out, const void *in, size_t count,
                                     size_t grain, const uint64_t *args, mk_range_fn kernel) {
#if defined(__APPLE__)
    /* Keep small maps on the calling core. libdispatch owns the
       worker pool, picks the available concurrency and joins before returning. */
    size_t chunks = count / grain;
    if (chunks >= 4) {
        if (chunks > 32) chunks = 32;
        mk_parallel_job job = { out, in, count, chunks, args, kernel };
        dispatch_apply_f(chunks, DISPATCH_APPLY_AUTO, &job, mk_parallel_chunk);
        return;
    }
#else
    (void)grain;
#endif
    kernel(out, in, 0, count, args);
}
