/* Shared single-thread benchmark clock. The caller uses the same scheduling
 * class for both implementations; thread CPU and elapsed time are sampled separately. */
#if defined(__APPLE__)
#include <pthread.h>
#else
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdint.h>
#include <stdlib.h>
#include <time.h>

int benchmark_prepare_thread(void) {
#if defined(__APPLE__)
    return pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED, 0);
#else
    return 0;
#endif
}

uint64_t benchmark_thread_cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) != 0) abort();
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
