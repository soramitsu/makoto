/* The Makoto task runtime (D-186, plan §1.7): heap entry points, the worker pool, stackful
 * tasks, parking, cancellation, locks, one reactor and timer heap per worker, and the
 * blocking pool.
 *
 * Model. Worker 0 is the thread that calls mk_rt_main; workers 1..n-1 are threads the
 * runtime starts. A task is placed on a worker when it is spawned and runs only there, so
 * a task's saved context is resumed only by the thread that saved it. Each worker owns a
 * run queue, a timer heap of its blocked tasks and a reactor (kqueue or epoll). Its lock
 * protects the run queue, the timer heap and the scheduling fields of its tasks. A task
 * blocks by marking itself blocked under its worker's lock and then switching to the
 * worker's scheduler context; a waker on any thread marks it ready once, under the same
 * lock, and queues it. The scheduler is the only code that resumes a task, after the
 * switch away from it has completed on that same thread.
 *
 * Lock order: task table, then handle table (host_io.c), then a worker lock. No lock is
 * held across a context switch. */
#include "rt_internal.h"
#include "rt_abi.h"

#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#if MK_KQUEUE
#include <os/lock.h>
#include <sys/event.h>
#else
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/syscall.h>
#endif

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define MK_ASAN 1
#endif
#if __has_feature(thread_sanitizer)
#define MK_TSAN 1
#endif
#endif
#ifdef MK_ASAN
void __sanitizer_start_switch_fiber(void **fake_stack_save, const void *bottom, size_t size);
void __sanitizer_finish_switch_fiber(void *fake_stack_save, const void **bottom_old,
                                     size_t *size_old);
void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
#endif
#ifdef MK_TSAN
void *__tsan_get_current_fiber(void);
void *__tsan_create_fiber(unsigned flags);
void __tsan_destroy_fiber(void *fiber);
void __tsan_switch_to_fiber(void *fiber, unsigned flags);
#endif

/* rt_switch_<arch>.S: save the callee-saved registers on the current stack, store the
 * stack pointer in *save_sp, load next_sp and restore the registers saved there. A new
 * task's first switch "returns" into mk_rt_task_start, which calls mk_rt_task_main with
 * the task that its initial frame holds. */
void mk_rt_switch(void **save_sp, void *next_sp);
void mk_rt_task_start(void);
_Noreturn void mk_rt_task_main(struct mk_task *t);

/* --- Failure and allocation ------------------------------------------------------------ */

_Noreturn void mk_rt_fatal(const char *what) {
    static const char prefix[] = "makoto runtime: ";
    (void)!write(2, prefix, sizeof prefix - 1);
    (void)!write(2, what, strlen(what));
    (void)!write(2, "\n", 1);
    abort();
}

#ifdef MK_RT_TESTING
static _Atomic uint64_t inject_events, inject_at;
static _Atomic unsigned inject_classes;
static _Atomic bool inject_persistent;

uint64_t mk_rt_test_fail_alloc(uint64_t index, bool persistent, unsigned classes) {
    atomic_store(&inject_at, 0);
    atomic_store(&inject_classes, classes);
    atomic_store(&inject_persistent, persistent);
    uint64_t seen = atomic_exchange(&inject_events, 0);
    atomic_store(&inject_at, index);
    return seen;
}

bool mk_rt_inject_failure(unsigned event_class) {
    if (!(atomic_load(&inject_classes) & event_class)) return false;
    uint64_t n = atomic_fetch_add(&inject_events, 1) + 1, at = atomic_load(&inject_at);
    return at && (n == at || (n > at && atomic_load(&inject_persistent)));
}
#else
bool mk_rt_inject_failure(unsigned event_class) {
    (void)event_class;
    return false;
}
#endif

#ifdef MK_MIMALLOC
#include <mimalloc.h>
#define sys_malloc mi_malloc
#define sys_realloc mi_realloc
#define sys_free mi_free
static void *sys_aligned(size_t align, size_t size) { return mi_malloc_aligned(size, align); }
#else
#define sys_malloc malloc
#define sys_realloc realloc
#define sys_free free
static void *sys_aligned(size_t align, size_t size) {
    void *p = NULL;
    return posix_memalign(&p, align, size) == 0 ? p : NULL;
}
#endif

void *mk_rt_alloc(size_t size) {
    return mk_rt_inject_failure(MK_ALLOC_INTERNAL) ? NULL : sys_malloc(size ? size : 1);
}
void *mk_rt_realloc(void *p, size_t size) {
    return mk_rt_inject_failure(MK_ALLOC_INTERNAL) ? NULL : sys_realloc(p, size ? size : 1);
}
void mk_rt_free(void *p) { sys_free(p); }

/* The allocator returns blocks aligned to 16 bytes (libSystem and mimalloc on 64-bit). */
enum { MALLOC_ALIGN = 16, MAX_ALIGN = 4096 };

static void check_align(uint64_t align) {
    if (align == 0 || (align & (align - 1)) || align > MAX_ALIGN)
        mk_rt_fatal("heap alignment is not a power of two up to 4096");
}

void *mk_heap_alloc(uint64_t size, uint64_t align) {
    check_align(align);
    if (size == 0) size = 1;
    if (size > PTRDIFF_MAX || mk_rt_inject_failure(MK_ALLOC_HEAP)) return NULL;
    return align <= MALLOC_ALIGN ? sys_malloc((size_t)size) : sys_aligned((size_t)align, (size_t)size);
}

void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    check_align(align);
    if (!p) return mk_heap_alloc(new_size, align);
    if (new_size == 0) new_size = 1;
    if (new_size > PTRDIFF_MAX || mk_rt_inject_failure(MK_ALLOC_HEAP)) return NULL;
    if (align <= MALLOC_ALIGN) return sys_realloc(p, (size_t)new_size);
    void *q = sys_aligned((size_t)align, (size_t)new_size);
    if (!q) return NULL;
    uint64_t keep = old_size < new_size ? old_size : new_size;
    if (keep) memcpy(q, p, (size_t)keep);
    sys_free(p);
    return q;
}

void mk_heap_free(void *p, uint64_t size, uint64_t align) {
    (void)size;
    check_align(align);
    sys_free(p);
}

uint64_t mk_rt_now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) mk_rt_fatal("CLOCK_MONOTONIC is unavailable");
    return (uint64_t)ts.tv_sec * 1000u + (uint64_t)ts.tv_nsec / 1000000u;
}

static void lock_mutex(pthread_mutex_t *m) {
    if (pthread_mutex_lock(m) != 0) mk_rt_fatal("pthread_mutex_lock failed");
}
static void unlock_mutex(pthread_mutex_t *m) {
    if (pthread_mutex_unlock(m) != 0) mk_rt_fatal("pthread_mutex_unlock failed");
}

/* --- Tasks and workers ----------------------------------------------------------------- */

enum { T_READY = 1, T_RUNNING, T_BLOCKED };
/* What a blocked task waits for, and so which wake reasons apply to it. */
enum { B_PARK = 1, B_IO, B_SLEEP, B_JOIN, B_OFFLOAD };
enum { W_NONE = 0, W_UNPARK, W_TIMER, W_CANCEL, W_IO, W_CLOSED, W_JOINED, W_DONE };

struct mk_worker;
struct mk_task {
    uint64_t id;
    struct mk_task *hash_next;
    struct mk_worker *w;
    void *sp;                 /* saved stack pointer while not running */
    char *stack;              /* the mapping: one guard page, then the stack */
    size_t stack_size;
    void (*entry)(void *block, void *ret);
    void *block;
    void (*root)(void *ret);  /* the root task: mk_rt_main's entry and result */
    void *root_ret;
    uint64_t ret_size;
    /* The worker lock. */
    uint8_t state, block_kind, wake;
    bool permit, pending_close;
    struct mk_task *run_next;
    uint64_t deadline;
    size_t timer_slot;        /* index in the worker's timer heap, or SIZE_MAX */
    /* The task table lock. */
    bool done, detached;
    struct mk_task *joiner;
    void (*drop_ret)(void *);
    /* Any thread. */
    _Atomic bool cancelled;
#ifdef MK_TSAN
    void *fiber;
#endif
};

/* The result buffer follows the task record, aligned to 16 bytes. */
#define TASK_HEAD ((sizeof(struct mk_task) + 15u) & ~(size_t)15u)
static void *task_ret(struct mk_task *t) { return (char *)t + TASK_HEAD; }

struct mk_worker {
    pthread_mutex_t lock;
    struct mk_task *head, *tail;          /* run queue */
    struct mk_task **timers;              /* min-heap on deadline */
    size_t ntimers, timer_cap, live;      /* timer_cap >= live, so blocking never allocates */
    bool sleeping;                        /* the owner may be waiting in the reactor */
    int poll_fd;
#if MK_EPOLL
    int event_fd;
#endif
    /* The owner thread only. */
    void *sched_sp;
    struct mk_task *current;
    bool dead, root_done;
    char *dead_stack;
    size_t dead_size;
    struct mk_task *dead_free;
    void *dead_sp;
#ifdef MK_ASAN
    const void *sched_bottom;
    size_t sched_size;
#endif
#ifdef MK_TSAN
    void *sched_fiber, *dead_fiber;
#endif
};

static struct mk_worker *workers;
static uint32_t worker_count;            /* 0: the task runtime is not running */
static size_t page_size, stack_bytes;    /* stack_bytes includes the guard page */
static _Atomic uint32_t next_worker = 1;
static _Thread_local struct mk_worker *this_worker;

/* The task table: every task that has been spawned and not yet joined, detached after
 * finishing, or finished detached. Chained hash on the id; it only grows. */
static pthread_mutex_t table_lock = PTHREAD_MUTEX_INITIALIZER;
static struct mk_task **buckets;
static size_t bucket_count, task_count;
static uint64_t next_id = 1;

static struct mk_task *find_task(uint64_t id) {
    if (!bucket_count) return NULL;
    struct mk_task *t = buckets[id & (bucket_count - 1)];
    while (t && t->id != id) t = t->hash_next;
    return t;
}

static bool table_reserve(void) {
    if (task_count < bucket_count) return true;
    size_t n = bucket_count ? bucket_count * 2 : 64;
    if (n > SIZE_MAX / sizeof *buckets) return false;
    struct mk_task **b = mk_rt_alloc(n * sizeof *b);
    if (!b) return false;
    for (size_t i = 0; i < n; ++i) b[i] = NULL;
    for (size_t i = 0; i < bucket_count; ++i) {
        for (struct mk_task *t = buckets[i], *next; t; t = next) {
            next = t->hash_next;
            t->hash_next = b[t->id & (n - 1)];
            b[t->id & (n - 1)] = t;
        }
    }
    mk_rt_free(buckets);
    buckets = b;
    bucket_count = n;
    return true;
}

static void table_insert(struct mk_task *t) {
    struct mk_task **slot = &buckets[t->id & (bucket_count - 1)];
    t->hash_next = *slot;
    *slot = t;
    task_count++;
}

static void table_remove(struct mk_task *t) {
    struct mk_task **p = &buckets[t->id & (bucket_count - 1)];
    while (*p != t) p = &(*p)->hash_next;
    *p = t->hash_next;
    task_count--;
}

struct mk_task *mk_rt_self(void) {
    struct mk_worker *w = this_worker;
    return w ? w->current : NULL;
}

static struct mk_task *self_or_fatal(const char *what) {
    struct mk_task *t = mk_rt_self();
    if (!t) mk_rt_fatal(what);
    return t;
}

/* --- Run queue, timers, reactor (the worker lock) -------------------------------------- */

static void queue_push(struct mk_worker *w, struct mk_task *t) {
    t->run_next = NULL;
    if (w->tail) w->tail->run_next = t;
    else w->head = t;
    w->tail = t;
}

static struct mk_task *queue_pop(struct mk_worker *w) {
    struct mk_task *t = w->head;
    if (t) {
        w->head = t->run_next;
        if (!w->head) w->tail = NULL;
    }
    return t;
}

/* Make blocked task `t` ready because of `why`. Returns whether its worker must be
 * signalled after the lock is released. */
static bool make_ready(struct mk_task *t, uint8_t why) {
    struct mk_worker *w = t->w;
    t->state = T_READY;
    t->wake = why;
    queue_push(w, t);
    if (!w->sleeping) return false;
    w->sleeping = false;
    return true;
}

static void signal_worker(struct mk_worker *w) {
#if MK_KQUEUE
    struct kevent ev;
    EV_SET(&ev, 0, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
    while (kevent(w->poll_fd, &ev, 1, NULL, 0, NULL) < 0)
        if (errno != EINTR) mk_rt_fatal("kevent could not signal a worker");
#else
    uint64_t one = 1;
    while (write(w->event_fd, &one, sizeof one) < 0) {
        if (errno == EAGAIN) return; /* the counter is already non-zero */
        if (errno != EINTR) mk_rt_fatal("eventfd could not signal a worker");
    }
#endif
}

static bool timer_less(struct mk_worker *w, size_t a, size_t b) {
    return w->timers[a]->deadline < w->timers[b]->deadline;
}
static void timer_swap(struct mk_worker *w, size_t a, size_t b) {
    struct mk_task *t = w->timers[a];
    w->timers[a] = w->timers[b];
    w->timers[b] = t;
    w->timers[a]->timer_slot = a;
    w->timers[b]->timer_slot = b;
}
static void timer_up(struct mk_worker *w, size_t i) {
    while (i > 0 && timer_less(w, i, (i - 1) / 2)) {
        timer_swap(w, i, (i - 1) / 2);
        i = (i - 1) / 2;
    }
}
static void timer_down(struct mk_worker *w, size_t i) {
    for (;;) {
        size_t l = 2 * i + 1, r = l + 1, m = i;
        if (l < w->ntimers && timer_less(w, l, m)) m = l;
        if (r < w->ntimers && timer_less(w, r, m)) m = r;
        if (m == i) return;
        timer_swap(w, i, m);
        i = m;
    }
}

static void timer_add(struct mk_worker *w, struct mk_task *t, uint64_t deadline) {
    if (w->ntimers >= w->timer_cap) mk_rt_fatal("the timer reservation was exceeded");
    t->deadline = deadline;
    t->timer_slot = w->ntimers;
    w->timers[w->ntimers++] = t;
    timer_up(w, t->timer_slot);
}

static void timer_remove(struct mk_worker *w, struct mk_task *t) {
    size_t i = t->timer_slot;
    if (i == SIZE_MAX) return;
    t->timer_slot = SIZE_MAX;
    size_t last = --w->ntimers;
    if (i == last) return;
    w->timers[i] = w->timers[last];
    w->timers[i]->timer_slot = i;
    timer_down(w, i);
    timer_up(w, i);
}

static bool timer_reserve(struct mk_worker *w, size_t need) {
    if (need <= w->timer_cap) return true;
    size_t n = w->timer_cap * 2 > need ? w->timer_cap * 2 : need;
    if (n < 16) n = 16;
    if (n > SIZE_MAX / sizeof *w->timers) return false;
    struct mk_task **t = mk_rt_realloc(w->timers, n * sizeof *t);
    if (!t) return false;
    w->timers = t;
    w->timer_cap = n;
    return true;
}

static void fire_timers(struct mk_worker *w, uint64_t now) {
    while (w->ntimers && w->timers[0]->deadline <= now) {
        struct mk_task *t = w->timers[0];
        timer_remove(w, t);
        if (t->state == T_BLOCKED &&
            (t->block_kind == B_PARK || t->block_kind == B_IO || t->block_kind == B_SLEEP))
            (void)make_ready(t, W_TIMER); /* the owner is awake: no signal */
    }
}

static int reactor_change(struct mk_worker *w, int fd, int dir, struct mk_task *t, bool add) {
#if MK_KQUEUE
    struct kevent ev;
    EV_SET(&ev, (uintptr_t)fd, dir == MK_WAIT_READ ? EVFILT_READ : EVFILT_WRITE,
           add ? EV_ADD | EV_ONESHOT : EV_DELETE, 0, 0, t);
    if (kevent(w->poll_fd, &ev, 1, NULL, 0, NULL) == 0) return 0;
    return add ? (int)mk_err(errno) : 0; /* a fired one-shot is already gone */
#else
    if (!add) {
        (void)epoll_ctl(w->poll_fd, EPOLL_CTL_DEL, fd, NULL);
        return 0;
    }
    struct epoll_event ev = {.events = (dir == MK_WAIT_READ ? EPOLLIN : EPOLLOUT) | EPOLLONESHOT};
    ev.data.ptr = t;
    if (epoll_ctl(w->poll_fd, EPOLL_CTL_ADD, fd, &ev) == 0) return 0;
    if (errno == EEXIST && epoll_ctl(w->poll_fd, EPOLL_CTL_MOD, fd, &ev) == 0) return 0;
    return (int)mk_err(errno);
#endif
}

static void wake_io(struct mk_task *t) {
    struct mk_worker *w = t->w;
    lock_mutex(&w->lock);
    if (t->state == T_BLOCKED && t->block_kind == B_IO) (void)make_ready(t, W_IO);
    unlock_mutex(&w->lock);
}

/* Wait for readiness events or a signal for at most timeout_ms (-1: no limit). */
static void reactor_poll(struct mk_worker *w, int timeout_ms) {
    enum { BATCH = 64 };
#if MK_KQUEUE
    struct kevent ev[BATCH];
    struct timespec ts, *tp = NULL;
    if (timeout_ms >= 0) {
        ts.tv_sec = timeout_ms / 1000;
        ts.tv_nsec = (long)(timeout_ms % 1000) * 1000000L;
        tp = &ts;
    }
    int n = kevent(w->poll_fd, NULL, 0, ev, BATCH, tp);
    if (n < 0) {
        if (errno == EINTR) return;
        mk_rt_fatal("kevent failed");
    }
    for (int i = 0; i < n; ++i)
        if (ev[i].filter != EVFILT_USER) wake_io(ev[i].udata);
#else
    struct epoll_event ev[BATCH];
    int n = epoll_wait(w->poll_fd, ev, BATCH, timeout_ms);
    if (n < 0) {
        if (errno == EINTR) return;
        mk_rt_fatal("epoll_wait failed");
    }
    for (int i = 0; i < n; ++i) {
        if (ev[i].data.ptr) {
            wake_io(ev[i].data.ptr);
        } else {
            uint64_t count;
            (void)!read(w->event_fd, &count, sizeof count);
        }
    }
#endif
}

/* --- Context switches ------------------------------------------------------------------ */

/* The first frame of a new task, laid out as rt_switch_<arch>.S restores it. */
static void *initial_frame(struct mk_task *t) {
    uintptr_t top = ((uintptr_t)(t->stack + t->stack_size) - 16) & ~(uintptr_t)15;
#if defined(__aarch64__)
    /* x19..x28, x29, x30, d8..d15: twenty 8-byte slots. */
    uint64_t *f = (uint64_t *)(top - 160);
    for (int i = 0; i < 20; ++i) f[i] = 0;
    f[0] = (uint64_t)(uintptr_t)t;                 /* x19 */
    f[11] = (uint64_t)(uintptr_t)&mk_rt_task_start; /* x30 */
#elif defined(__x86_64__)
    /* MXCSR and x87 control word, r15, r14, r13, r12, rbx, rbp, return address. */
    uint64_t *f = (uint64_t *)(top - 64);
    f[0] = 0x1F80u | (uint64_t)0x037Fu << 32;      /* the ABI's initial control state */
    for (int i = 1; i < 7; ++i) f[i] = 0;
    f[5] = (uint64_t)(uintptr_t)t;                 /* rbx */
    f[7] = (uint64_t)(uintptr_t)&mk_rt_task_start;
#else
#error "no context switch for this architecture"
#endif
    return f;
}

/* Scheduler to task. */
static void switch_to_task(struct mk_worker *w, struct mk_task *t) {
#ifdef MK_ASAN
    void *fake = NULL;
    __sanitizer_start_switch_fiber(&fake, t->stack + page_size, t->stack_size - page_size);
#endif
#ifdef MK_TSAN
    __tsan_switch_to_fiber(t->fiber, 0);
#endif
    mk_rt_switch(&w->sched_sp, t->sp);
#ifdef MK_ASAN
    __sanitizer_finish_switch_fiber(fake, NULL, NULL);
#endif
}

/* Task to scheduler. Returns when the scheduler resumes the task. */
static void suspend(struct mk_task *t) {
    struct mk_worker *w = t->w;
#ifdef MK_ASAN
    void *fake = NULL;
    __sanitizer_start_switch_fiber(&fake, w->sched_bottom, w->sched_size);
#endif
#ifdef MK_TSAN
    __tsan_switch_to_fiber(w->sched_fiber, 0);
#endif
    mk_rt_switch(&t->sp, w->sched_sp);
#ifdef MK_ASAN
    __sanitizer_finish_switch_fiber(fake, NULL, NULL);
#endif
}

/* With t's worker lock held: block until woken, and return the reason. Releases the lock.
 * The task removes its own timer when it resumes, so a timer never outlives its wait. */
static uint8_t block(struct mk_task *t, uint8_t kind, uint64_t deadline) {
    struct mk_worker *w = t->w;
    t->state = T_BLOCKED;
    t->block_kind = kind;
    t->wake = W_NONE;
    if (deadline != MK_NO_DEADLINE) timer_add(w, t, deadline);
    unlock_mutex(&w->lock);
    suspend(t);
    lock_mutex(&w->lock);
    timer_remove(w, t);
    uint8_t why = t->wake;
    unlock_mutex(&w->lock);
    return why;
}

/* --- Task creation and exit ------------------------------------------------------------ */

static void task_destroy(struct mk_task *t) {
#ifdef MK_TSAN
    __tsan_destroy_fiber(t->fiber);
#endif
    if (munmap(t->stack, t->stack_size) != 0) mk_rt_fatal("munmap of a task stack failed");
    mk_rt_free(t);
}

static struct mk_task *task_new(uint64_t ret_size) {
    if (ret_size > SIZE_MAX - TASK_HEAD) return NULL;
    struct mk_task *t = mk_rt_alloc(TASK_HEAD + (size_t)ret_size);
    if (!t) return NULL;
    memset(t, 0, sizeof *t);
    if (mk_rt_inject_failure(MK_ALLOC_INTERNAL)) {
        mk_rt_free(t);
        return NULL;
    }
#if MK_KQUEUE
    int flags = MAP_PRIVATE | MAP_ANON;
#else
    int flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_STACK | MAP_NORESERVE;
#endif
    void *stack = mmap(NULL, stack_bytes, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (stack == MAP_FAILED) {
        mk_rt_free(t);
        return NULL;
    }
    /* The guard page: an overflow faults instead of writing below the stack. */
    if (mprotect(stack, page_size, PROT_NONE) != 0) {
        (void)munmap(stack, stack_bytes);
        mk_rt_free(t);
        return NULL;
    }
    t->stack = stack;
    t->stack_size = stack_bytes;
    t->ret_size = ret_size;
    t->timer_slot = SIZE_MAX;
    atomic_init(&t->cancelled, false);
#ifdef MK_TSAN
    t->fiber = __tsan_create_fiber(0);
#endif
    t->sp = initial_frame(t);
    return t;
}

/* Wake the joiner of a finished task. Called with the table lock held. */
static void wake_joiner(struct mk_task *joiner) {
    struct mk_worker *w = joiner->w;
    bool sig = false;
    lock_mutex(&w->lock);
    if (joiner->state == T_BLOCKED && joiner->block_kind == B_JOIN) sig = make_ready(joiner, W_JOINED);
    unlock_mutex(&w->lock);
    if (sig) signal_worker(w);
}

/* The task's entry has returned. Runs on the task's stack. After the table lock is
 * released a joiner may free `t`, so everything the final switch needs is first copied to
 * the worker, which unmaps the stack once the switch has left it. */
static _Noreturn void finish(struct mk_task *t) {
    struct mk_worker *w = t->w;
    bool own = false;
    void (*drop)(void *) = NULL;
    lock_mutex(&table_lock);
    t->done = true;
    if (t->detached || t->root) {
        table_remove(t);
        own = true;
        drop = t->drop_ret;
    } else if (t->joiner) {
        wake_joiner(t->joiner);
    }
    w->dead_stack = t->stack;
    w->dead_size = t->stack_size;
    w->dead_free = own ? t : NULL;
    w->dead = true;
    w->root_done = t->root != NULL;
#ifdef MK_TSAN
    w->dead_fiber = t->fiber;
#endif
    unlock_mutex(&table_lock);
    if (drop && t->ret_size) drop(task_ret(t));
#ifdef MK_ASAN
    __sanitizer_start_switch_fiber(NULL, w->sched_bottom, w->sched_size);
#endif
#ifdef MK_TSAN
    __tsan_switch_to_fiber(w->sched_fiber, 0);
#endif
    mk_rt_switch(&w->dead_sp, w->sched_sp);
    mk_rt_fatal("a finished task was resumed");
}

_Noreturn void mk_rt_task_main(struct mk_task *t) {
#ifdef MK_ASAN
    __sanitizer_finish_switch_fiber(NULL, &t->w->sched_bottom, &t->w->sched_size);
#endif
    if (t->root) t->root(t->root_ret);
    else t->entry(t->block, task_ret(t));
    finish(t);
}

/* The scheduler side of a task's exit. */
static void reap(struct mk_worker *w) {
    w->dead = false;
#ifdef MK_TSAN
    __tsan_destroy_fiber(w->dead_fiber);
#endif
#ifdef MK_ASAN
    __asan_unpoison_memory_region(w->dead_stack, w->dead_size);
#endif
    if (munmap(w->dead_stack, w->dead_size) != 0) mk_rt_fatal("munmap of a task stack failed");
    mk_rt_free(w->dead_free);
    w->dead_free = NULL;
    lock_mutex(&w->lock);
    w->live--;
    unlock_mutex(&w->lock);
}

/* --- The scheduler loop ---------------------------------------------------------------- */

static void worker_loop(struct mk_worker *w) {
    enum { BATCH = 64 };
    this_worker = w;
#ifdef MK_TSAN
    w->sched_fiber = __tsan_get_current_fiber();
#endif
    for (;;) {
        lock_mutex(&w->lock);
        w->sleeping = false;
        fire_timers(w, mk_rt_now_ms());
        for (int i = 0; i < BATCH; ++i) {
            struct mk_task *t = queue_pop(w);
            if (!t) break;
            t->state = T_RUNNING;
            w->current = t;
            unlock_mutex(&w->lock);
            switch_to_task(w, t);
            w->current = NULL;
            if (w->dead) reap(w);
            if (w->root_done) return;
            lock_mutex(&w->lock);
        }
        int timeout = -1;
        if (w->head) {
            timeout = 0;
        } else if (w->ntimers) {
            uint64_t now = mk_rt_now_ms(), d = w->timers[0]->deadline;
            timeout = d <= now ? 0 : d - now > INT32_MAX ? INT32_MAX : (int)(d - now);
        }
        w->sleeping = timeout != 0;
        unlock_mutex(&w->lock);
        reactor_poll(w, timeout);
    }
}

static void *worker_thread(void *arg) {
    worker_loop(arg);
    mk_rt_fatal("a worker's scheduler returned");
}

static _Noreturn void startup_failure(const char *what) {
    static const char prefix[] = "makoto: the task runtime could not start: ";
    (void)!write(2, prefix, sizeof prefix - 1);
    (void)!write(2, what, strlen(what));
    (void)!write(2, "\n", 1);
    exit(EXIT_FAILURE);
}

static void worker_init(struct mk_worker *w) {
    if (pthread_mutex_init(&w->lock, NULL) != 0) startup_failure("a worker lock");
    if (!timer_reserve(w, 16)) startup_failure("memory for a timer heap");
#if MK_KQUEUE
    w->poll_fd = kqueue();
    if (w->poll_fd < 0) startup_failure("kqueue");
    struct kevent ev;
    EV_SET(&ev, 0, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
    if (kevent(w->poll_fd, &ev, 1, NULL, 0, NULL) != 0) startup_failure("kqueue user event");
#else
    w->poll_fd = epoll_create1(EPOLL_CLOEXEC);
    w->event_fd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (w->poll_fd < 0 || w->event_fd < 0) startup_failure("epoll");
    struct epoll_event ev = {.events = EPOLLIN};
    ev.data.ptr = NULL;
    if (epoll_ctl(w->poll_fd, EPOLL_CTL_ADD, w->event_fd, &ev) != 0) startup_failure("epoll eventfd");
#endif
}

enum { THREAD_STACK = 1 << 20, MAX_WORKERS = 1024 };

static bool start_thread(void *(*fn)(void *), void *arg) {
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) != 0) return false;
    bool ok = pthread_attr_setstacksize(&attr, THREAD_STACK) == 0 &&
              pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED) == 0 &&
              pthread_create(&thread, &attr, fn, arg) == 0;
    (void)pthread_attr_destroy(&attr);
    return ok;
}

static void check_task_config(uint32_t nworkers, uint32_t task_stack_kib) {
    if (task_stack_kib < 64 || task_stack_kib > 8192 || nworkers > MAX_WORKERS)
        mk_rt_fatal("mk_rt_main: [runtime] values outside their ranges");
}

void mk_rt_main_single(int argc, char **argv, void (*entry)(void *), void *ret,
                       uint32_t nworkers, uint32_t task_stack_kib) {
    check_task_config(nworkers, task_stack_kib);
    mk_rt_main(argc, argv, entry, ret, 0, 0);
}

void mk_rt_main(int argc, char **argv, void (*entry)(void *), void *ret, uint32_t nworkers,
                uint32_t task_stack_kib) {
    mk_os_start(argc, argv);
    if (task_stack_kib == 0) {
        if (nworkers != 0) mk_rt_fatal("mk_rt_main: workers without a task stack size");
        entry(ret);
        return;
    }
    check_task_config(nworkers, task_stack_kib);
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || (page & (page - 1))) startup_failure("the page size");
    page_size = (size_t)page;
#if defined(__linux__) && defined(__aarch64__)
    /* AArch64 stack-clash probes may be spaced 64 KiB apart, including
     * on kernels with a 4 KiB page size. Cover a full probing interval. */
    if (page_size < 65536) page_size = 65536;
#endif
    stack_bytes = (((size_t)task_stack_kib * 1024 + page_size - 1) & ~(page_size - 1)) + page_size;
    if (nworkers == 0) {
        long cpus = sysconf(_SC_NPROCESSORS_ONLN);
        nworkers = cpus < 1 ? 1 : cpus > MAX_WORKERS ? MAX_WORKERS : (uint32_t)cpus;
    }
    workers = mk_rt_alloc(nworkers * sizeof *workers);
    if (!workers) startup_failure("memory for the workers");
    memset(workers, 0, nworkers * sizeof *workers);
    for (uint32_t i = 0; i < nworkers; ++i) worker_init(&workers[i]);

    struct mk_task *root = task_new(0);
    if (!root) startup_failure("memory for the first task");
    root->root = entry;
    root->root_ret = ret;
    root->w = &workers[0];
    workers[0].live = 1;
    if (!table_reserve()) startup_failure("memory for the task table");
    root->id = next_id++;
    table_insert(root);
    root->state = T_READY;
    queue_push(&workers[0], root);

    worker_count = nworkers;
    for (uint32_t i = 1; i < nworkers; ++i)
        if (!start_thread(worker_thread, &workers[i])) startup_failure("a worker thread");
    worker_loop(&workers[0]);
}

/* --- Task operations ------------------------------------------------------------------- */

uint64_t mk_rt_spawn(void (*entry)(void *block, void *ret), void *block, uint64_t ret_size) {
    if (!worker_count || !entry) mk_rt_fatal("mk_rt_spawn outside the task runtime");
    if (mk_rt_inject_failure(MK_ALLOC_SPAWN)) return 0;
    struct mk_task *t = task_new(ret_size);
    if (!t) return 0;
    t->entry = entry;
    t->block = block;
    struct mk_worker *w = &workers[atomic_fetch_add(&next_worker, 1) % worker_count];
    t->w = w;
    lock_mutex(&w->lock);
    bool ok = timer_reserve(w, w->live + 1);
    if (ok) w->live++;
    unlock_mutex(&w->lock);
    if (!ok) {
        task_destroy(t);
        return 0;
    }
    lock_mutex(&table_lock);
    ok = next_id < UINT64_MAX && table_reserve();
    uint64_t id = ok ? next_id++ : 0;
    if (ok) {
        t->id = id;
        table_insert(t);
    }
    unlock_mutex(&table_lock);
    lock_mutex(&w->lock);
    bool sig = false;
    if (ok) {
        t->state = T_READY;
        queue_push(w, t);
        if (w->sleeping) {
            w->sleeping = false;
            sig = true;
        }
    } else {
        w->live--;
    }
    unlock_mutex(&w->lock);
    if (!ok) task_destroy(t);
    if (sig) signal_worker(w);
    return id;
}

void mk_rt_join(uint64_t task, void *ret_out) {
    struct mk_task *self = self_or_fatal("mk_rt_join outside a task");
    lock_mutex(&table_lock);
    struct mk_task *t = find_task(task);
    if (!t || t == self || t->root || t->joiner || t->detached) {
        unlock_mutex(&table_lock);
        mk_rt_fatal("mk_rt_join: the handle names no joinable task");
    }
    if (!t->done) {
        t->joiner = self;
        lock_mutex(&self->w->lock);
        self->state = T_BLOCKED;
        self->block_kind = B_JOIN;
        self->wake = W_NONE;
        unlock_mutex(&self->w->lock);
        unlock_mutex(&table_lock);
        suspend(self);
        lock_mutex(&table_lock);
        if (!t->done) mk_rt_fatal("mk_rt_join resumed before the task finished");
    }
    table_remove(t);
    unlock_mutex(&table_lock);
    /* The finished task's worker may still be switching off its stack, which it unmaps
     * itself; the record and result are the joiner's from here. */
    if (ret_out && t->ret_size) memcpy(ret_out, task_ret(t), (size_t)t->ret_size);
    mk_rt_free(t);
}

void mk_rt_detach(uint64_t task, void (*drop_ret)(void *)) {
    if (!worker_count) mk_rt_fatal("mk_rt_detach outside the task runtime");
    lock_mutex(&table_lock);
    struct mk_task *t = find_task(task);
    if (!t || t->root || t->joiner || t->detached) {
        unlock_mutex(&table_lock);
        mk_rt_fatal("mk_rt_detach: the handle names no joinable task");
    }
    if (!t->done) {
        t->detached = true;
        t->drop_ret = drop_ret;
        unlock_mutex(&table_lock);
        return;
    }
    table_remove(t);
    unlock_mutex(&table_lock);
    if (drop_ret && t->ret_size) drop_ret(task_ret(t));
    mk_rt_free(t);
}

void mk_rt_cancel(uint64_t task) {
    if (!worker_count) mk_rt_fatal("mk_rt_cancel outside the task runtime");
    lock_mutex(&table_lock);
    struct mk_task *t = find_task(task);
    if (!t || t->detached) {
        unlock_mutex(&table_lock);
        mk_rt_fatal("mk_rt_cancel: the handle names no task");
    }
    atomic_store(&t->cancelled, true);
    struct mk_worker *w = t->w;
    bool sig = false;
    if (!t->done) {
        lock_mutex(&w->lock);
        if (t->state == T_BLOCKED &&
            (t->block_kind == B_PARK || t->block_kind == B_IO || t->block_kind == B_SLEEP))
            sig = make_ready(t, W_CANCEL);
        unlock_mutex(&w->lock);
    }
    unlock_mutex(&table_lock);
    if (sig) signal_worker(w);
}

void mk_rt_yield(void) {
    struct mk_task *t = mk_rt_self();
    if (!t) return;
    lock_mutex(&t->w->lock);
    t->state = T_READY;
    queue_push(t->w, t);
    unlock_mutex(&t->w->lock);
    suspend(t);
}

void mk_rt_backoff(void) {
    mk_rt_yield();
    (void)sched_yield();
}

int64_t mk_rt_park(uint64_t deadline_ms) {
    struct mk_task *t = self_or_fatal("mk_rt_park outside a task");
    struct mk_worker *w = t->w;
    lock_mutex(&w->lock);
    /* Checked under the lock: mk_rt_cancel sets the flag before it takes this lock. */
    if (atomic_load(&t->cancelled)) {
        unlock_mutex(&w->lock);
        return -ECANCELED;
    }
    if (t->permit) {
        t->permit = false;
        unlock_mutex(&w->lock);
        return 0;
    }
    if (deadline_ms != MK_NO_DEADLINE && deadline_ms <= mk_rt_now_ms()) {
        unlock_mutex(&w->lock);
        return -ETIMEDOUT;
    }
    switch (block(t, B_PARK, deadline_ms)) {
        case W_UNPARK: return 0;
        case W_TIMER: return -ETIMEDOUT;
        case W_CANCEL: return -ECANCELED;
        default: mk_rt_fatal("mk_rt_park: unexpected wake");
    }
}

void mk_rt_unpark(uint64_t task_id) {
    if (!worker_count) mk_rt_fatal("mk_rt_unpark outside the task runtime");
    lock_mutex(&table_lock);
    struct mk_task *t = find_task(task_id);
    struct mk_worker *w = t ? t->w : NULL;
    bool sig = false;
    if (t && !t->done) {
        lock_mutex(&w->lock);
        if (t->state == T_BLOCKED && t->block_kind == B_PARK) sig = make_ready(t, W_UNPARK);
        else t->permit = true;
        unlock_mutex(&w->lock);
    }
    unlock_mutex(&table_lock);
    if (sig) signal_worker(w);
}

uint64_t mk_rt_current(void) {
    struct mk_task *t = mk_rt_self();
    return t ? t->id : 0;
}

uint64_t mk_rt_task_id(uint64_t task) { return task; }

uint32_t mk_rt_workers(void) { return worker_count ? worker_count : 1; }

/* --- Locks ----------------------------------------------------------------------------- */

#if MK_KQUEUE
_Static_assert(sizeof(mk_lock) == sizeof(os_unfair_lock), "mk_lock is an os_unfair_lock");
void mk_rt_lock(mk_lock *l) {
    os_unfair_lock *u = (os_unfair_lock *)(void *)l;
    for (int i = 0; i < 64; ++i)
        if (os_unfair_lock_trylock(u)) return;
    os_unfair_lock_lock(u);
}
void mk_rt_unlock(mk_lock *l) { os_unfair_lock_unlock((os_unfair_lock *)(void *)l); }
#else
/* 0 unlocked, 1 locked, 2 locked with waiters (Drepper, "Futexes Are Tricky", mutex 2). */
static void futex(uint32_t *word, int op, uint32_t value) {
    (void)syscall(SYS_futex, word, op | 128 /* FUTEX_PRIVATE_FLAG */, value, NULL, NULL, 0);
}
void mk_rt_lock(mk_lock *l) {
    uint32_t c = 0;
    for (int i = 0; i < 64; ++i) {
        c = 0;
        if (__atomic_compare_exchange_n(&l->word, &c, 1, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED))
            return;
        if (c == 2) break;
    }
    c = __atomic_exchange_n(&l->word, 2, __ATOMIC_ACQUIRE);
    while (c != 0) {
        futex(&l->word, 0 /* FUTEX_WAIT */, 2);
        c = __atomic_exchange_n(&l->word, 2, __ATOMIC_ACQUIRE);
    }
}
void mk_rt_unlock(mk_lock *l) {
    if (__atomic_exchange_n(&l->word, 0, __ATOMIC_RELEASE) == 2) futex(&l->word, 1 /* FUTEX_WAKE */, 1);
}
#endif

/* --- Blocking for the host operations -------------------------------------------------- */

int mk_rt_check_cancel(void) {
    struct mk_task *t = mk_rt_self();
    return t && atomic_load(&t->cancelled) ? -ECANCELED : 0;
}

static int wait_fd_thread(int fd, int dir, uint64_t deadline) {
    struct pollfd p = {.fd = fd, .events = dir == MK_WAIT_READ ? POLLIN : POLLOUT};
    for (;;) {
        int timeout = -1;
        if (deadline != MK_NO_DEADLINE) {
            uint64_t now = mk_rt_now_ms();
            if (now >= deadline) return -ETIMEDOUT;
            timeout = deadline - now > INT32_MAX ? INT32_MAX : (int)(deadline - now);
        }
        int rc = poll(&p, 1, timeout);
        if (rc > 0) return 0; /* readiness or an error condition the next call reports */
        if (rc < 0 && errno != EINTR) return (int)mk_err(errno);
    }
}

int mk_rt_wait_fd(mk_entry *e, int fd, int dir, uint64_t deadline) {
    struct mk_task *t = mk_rt_self();
    if (!t) {
        if (e && !mk_handle_set_waiter(e, NULL)) return -EBADF;
        int rc = wait_fd_thread(fd, dir, deadline);
        return e && mk_handle_clear_waiter(e) ? -EBADF : rc;
    }
    struct mk_worker *w = t->w;
    if (atomic_load(&t->cancelled)) return -ECANCELED;
    if (deadline != MK_NO_DEADLINE && deadline <= mk_rt_now_ms()) return -ETIMEDOUT;
    lock_mutex(&w->lock);
    t->pending_close = false;
    unlock_mutex(&w->lock);
    int rc = reactor_change(w, fd, dir, t, true);
    if (rc) return rc;
    if (e && !mk_handle_set_waiter(e, t)) {
        (void)reactor_change(w, fd, dir, t, false);
        return -EBADF;
    }
    lock_mutex(&w->lock);
    uint8_t why;
    if (atomic_load(&t->cancelled)) {
        why = W_CANCEL;
        unlock_mutex(&w->lock);
    } else if (t->pending_close) {
        why = W_CLOSED;
        unlock_mutex(&w->lock);
    } else {
        why = block(t, B_IO, deadline);
    }
    bool closed = e && mk_handle_clear_waiter(e);
    (void)reactor_change(w, fd, dir, t, false);
    if (closed) return -EBADF;
    switch (why) {
        case W_IO: return 0;
        case W_TIMER: return -ETIMEDOUT;
        case W_CANCEL: return -ECANCELED;
        case W_CLOSED: return -EBADF;
        default: mk_rt_fatal("mk_rt_wait_fd: unexpected wake");
    }
}

void mk_rt_wake_closed(struct mk_task *t) {
    struct mk_worker *w = t->w;
    bool sig = false;
    lock_mutex(&w->lock);
    if (t->state == T_BLOCKED && t->block_kind == B_IO) sig = make_ready(t, W_CLOSED);
    else t->pending_close = true;
    unlock_mutex(&w->lock);
    if (sig) signal_worker(w);
}

int mk_rt_sleep_until(uint64_t deadline) {
    struct mk_task *t = mk_rt_self();
    if (!t) {
        for (;;) {
            uint64_t now = mk_rt_now_ms();
            if (now >= deadline) return 0;
            uint64_t ms = deadline - now > 86400000u ? 86400000u : deadline - now;
            struct timespec ts = {.tv_sec = (time_t)(ms / 1000), .tv_nsec = (long)(ms % 1000) * 1000000L};
            (void)nanosleep(&ts, NULL); /* EINTR: the loop recomputes the remainder */
        }
    }
    struct mk_worker *w = t->w;
    lock_mutex(&w->lock);
    if (atomic_load(&t->cancelled)) {
        unlock_mutex(&w->lock);
        return -ECANCELED;
    }
    if (deadline <= mk_rt_now_ms()) {
        unlock_mutex(&w->lock);
        return 0;
    }
    return block(t, B_SLEEP, deadline) == W_TIMER ? 0 : -ECANCELED;
}

/* The blocking pool: up to POOL_MAX detached threads, started on demand, that run the
 * file system calls and name resolution of tasks so that a worker never waits on them.
 * A job gets a thread of its own while fewer than POOL_MAX exist: a thread is started
 * whenever the jobs already queued leave no waiting thread for the new one. With POOL_MAX
 * jobs running, further jobs queue behind them. */
struct job {
    void (*fn)(void *);
    void *arg;
    struct mk_task *task;
    bool done;
    struct job *next;
};
enum { POOL_MAX = 16 };
static pthread_mutex_t pool_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t pool_cond = PTHREAD_COND_INITIALIZER;
static struct job *pool_head, *pool_tail;
static unsigned pool_threads, pool_idle, pool_queued; /* pool_lock */

static void *pool_main(void *unused) {
    (void)unused;
    lock_mutex(&pool_lock);
    for (;;) {
        while (!pool_head) {
            pool_idle++;
            if (pthread_cond_wait(&pool_cond, &pool_lock) != 0) mk_rt_fatal("pthread_cond_wait failed");
            pool_idle--;
        }
        struct job *j = pool_head;
        pool_head = j->next;
        if (!pool_head) pool_tail = NULL;
        pool_queued--;
        unlock_mutex(&pool_lock);
        j->fn(j->arg);
        struct mk_task *t = j->task;
        struct mk_worker *w = t->w;
        bool sig = false;
        lock_mutex(&w->lock);
        j->done = true; /* the job lives on the task's stack: not touched after this */
        if (t->state == T_BLOCKED && t->block_kind == B_OFFLOAD) sig = make_ready(t, W_DONE);
        unlock_mutex(&w->lock);
        if (sig) signal_worker(w);
        lock_mutex(&pool_lock);
    }
}

void mk_rt_offload(void (*fn)(void *), void *arg) {
    struct mk_task *t = mk_rt_self();
    if (!t) {
        fn(arg);
        return;
    }
    struct job j = {.fn = fn, .arg = arg, .task = t};
    lock_mutex(&pool_lock);
    /* Each queued job will take one waiting thread; this one needs another. */
    if (pool_idle <= pool_queued && pool_threads < POOL_MAX && start_thread(pool_main, NULL)) pool_threads++;
    if (pool_threads == 0) {
        unlock_mutex(&pool_lock);
        fn(arg);
        return;
    }
    if (pool_tail) pool_tail->next = &j;
    else pool_head = &j;
    pool_tail = &j;
    pool_queued++;
    if (pthread_cond_signal(&pool_cond) != 0) mk_rt_fatal("pthread_cond_signal failed");
    unlock_mutex(&pool_lock);
    lock_mutex(&t->w->lock);
    if (j.done) unlock_mutex(&t->w->lock);
    else if (block(t, B_OFFLOAD, MK_NO_DEADLINE) != W_DONE) mk_rt_fatal("mk_rt_offload: unexpected wake");
}
