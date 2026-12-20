/* Internal interface between the units of the Makoto host runtime: host_io.c (handles,
 * files, environment, clocks, console), host_net.c (TCP and the TLS client) and rt_sched.c
 * (heap, workers, tasks, parking, locks, the reactor and the blocking pool). The C ABI that
 * generated code calls is rt_abi.h. Nothing here is part of it.
 *
 * Trusted code. Every function states what it promises and what it requires of callers.
 * Each unit includes this header first, so the feature macros below precede every system
 * header. */
#ifndef MK_RT_INTERNAL_H
#define MK_RT_INTERNAL_H

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#define MK_KQUEUE 1
#elif defined(__linux__)
#define _GNU_SOURCE 1
#define MK_EPOLL 1
#else
#error "the Makoto host runtime supports macOS and Linux only (D-185)"
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* An absolute steady-clock deadline that never expires (ch. 01 §8.11). */
#define MK_NO_DEADLINE UINT64_MAX

/* Host contract discipline (Kotowari 04 §9.12). H1: an entry point validates every
 * argument and returns a negative code without writing anything when one is invalid.
 * H2: every error result lies in [-4095, -1]; mk_err maps an error number outside
 * 1..=4095 to EIO. H3: a lent buffer is written only inside its window. */
static inline int64_t mk_err(int e) {
    return e >= 1 && e <= 4095 ? -(int64_t)e : -(int64_t)5 /* EIO */;
}
/* The window [start, start + n) lies inside a lent slice of length `cap`. */
static inline bool mk_span_ok(uint64_t cap, uint64_t start, uint64_t n) {
    return start <= cap && n <= cap - start;
}
/* Copy the used prefix (buf, cap, used) of a byte slice into `out` as a C string.
 * 0, or -EINVAL (empty, used > cap, an interior NUL) or -ENAMETOOLONG (used >= max). */
int64_t mk_string_arg(const uint8_t *buf, uint64_t cap, uint64_t used, char *out, size_t max);

struct stat;
/* D-214: the parent directory of `path`, a canonical absolute path other than "/", opened
 * with no link in any component (the walk of os_open modes 6 and 7), and in *st the lstat
 * of the last component, which must not be a link either (-ELOOP). *name points at that
 * component inside `path`. A directory descriptor the caller closes, or a negative status
 * (-EINVAL for any other path). Blocks on the file system: call it from mk_rt_offload. */
int64_t mk_path_parent(char *path, const char **name, struct stat *st);

/* A broken invariant of the runtime or of the code calling it. Writes one line to standard
 * error with write(2), takes no lock, and aborts. Never used for an outside-world error,
 * which is always returned to the caller. */
_Noreturn void mk_rt_fatal(const char *what);

/* Internal allocations, counted with the allocation events of the heap entry points. */
void *mk_rt_alloc(size_t size);
void *mk_rt_realloc(void *p, size_t size);
void mk_rt_free(void *p);
/* Classes of allocation event. In test builds (MK_RT_TESTING) an event can be made to
 * fail; outside them mk_rt_inject_failure is always false. */
enum { MK_ALLOC_HEAP = 1, MK_ALLOC_SPAWN = 2, MK_ALLOC_INTERNAL = 4 };
bool mk_rt_inject_failure(unsigned event_class);

/* CLOCK_MONOTONIC in milliseconds, the clock of every deadline. */
uint64_t mk_rt_now_ms(void);

/* --- Handle table (host_io.c) ---------------------------------------------------------
 * A handle is `generation << 24 | slot`. Generations come from one process-wide counter
 * and never repeat, so a handle never names a later occupant of its slot (D-183). Every
 * operation on a handle holds its entry exclusively from `mk_handle_acquire` to
 * `mk_handle_release`; a second concurrent operation on the same handle fails with
 * -EBUSY. Closing an entry that an operation holds makes the handle invalid at once,
 * wakes the operation if it is waiting, and releases the descriptor when that operation
 * ends, so a descriptor number is never reused while an operation can still use it. */
typedef enum { MK_FREE = 0, MK_FILE, MK_DIR, MK_LOCK, MK_STREAM, MK_LISTENER } mk_kind;
#define MK_KIND(k) (1u << (k))
#define MK_ANY_KIND (MK_KIND(MK_FILE) | MK_KIND(MK_DIR) | MK_KIND(MK_LOCK) | MK_KIND(MK_STREAM) | MK_KIND(MK_LISTENER))
#define MK_SOCKET_KINDS (MK_KIND(MK_STREAM) | MK_KIND(MK_LISTENER))

struct mk_task;
typedef struct mk_entry {
    /* Owned by the table lock. */
    uint64_t generation;
    uint32_t slot, next_free;
    mk_kind kind;
    bool busy, closing;
    bool blocked;           /* the holder is suspended: in the reactor or the blocking pool */
    struct mk_task *waiter; /* the task blocked in the reactor, which a close wakes */
    /* Owned by the operation that holds the entry. */
    int fd;
    void *dir;           /* DIR * of a directory handle */
    void *tls;           /* SSL * of an upgraded stream */
    bool broken;         /* the TLS stream may not be used again (see host_net.c) */
    uint32_t timeout_ms; /* os_connect's timeout; bounds the 0.1 TLS handshakes */
} mk_entry;

/* Bound the number of open handles (`[runtime] max_handles`, 128..=16777216). */
void mk_handle_limit(uint32_t max_handles);
/* Store `fd` (and, for MK_DIR, a directory stream opened on it) as a new handle. Returns
 * the handle (>= 1 << 24), or a negative errno after closing `fd`: -EMFILE when
 * max_handles are open or the generations are exhausted, -ENOMEM. */
int64_t mk_handle_save(int fd, mk_kind kind, uint32_t timeout_ms);
/* Hold the entry named by `h` if it is open and of a kind in `kinds`. NULL with
 * *err = -EBADF (forged, stale, closed or another kind), or -EBUSY when another operation
 * holds it and is blocked (04 §9.12). An operation that holds it without blocking runs
 * on another thread and ends soon: that hold is waited out, never reported. */
mk_entry *mk_handle_acquire(int64_t h, unsigned kinds, int64_t *err);
/* End the operation. Finalizes the entry if it was closed meanwhile. */
void mk_handle_release(mk_entry *e);
/* Close a held entry now: the TLS state, directory stream and descriptor are released and
 * the slot freed. Returns 0 or the negative errno of close(2). `e` is invalid afterwards. */
int64_t mk_handle_close_held(mk_entry *e);
/* Close handle `h` of a kind in `kinds`. 0 or a negative errno (-EBADF). When another
 * operation holds the entry, the handle is invalid at once, the operation is woken if it
 * waits, the release happens when it ends, and the result is 0. */
int64_t mk_handle_close(int64_t h, unsigned kinds);
/* Mark the held entry blocked, with `t` (NULL outside tasks) as the waiter a close wakes.
 * False, and nothing marked, when the entry is being closed. */
bool mk_handle_set_waiter(mk_entry *e, struct mk_task *t);
/* End the block. True when the entry was closed while the task waited. */
bool mk_handle_clear_waiter(mk_entry *e);
/* Run fn(arg) on the blocking pool (mk_rt_offload) with the held entry marked blocked. */
void mk_handle_offload(mk_entry *e, void (*fn)(void *), void *arg);

/* --- Network unit (host_net.c) --------------------------------------------------------- */
/* Process start for the network unit (SIGPIPE on Linux TLS builds). */
void mk_net_init(void);
/* Send close_notify once without waiting, unless the stream is broken, and free the SSL
 * object. No effect for NULL or in builds without TLS. */
void mk_net_tls_free(void *tls, bool broken);

/* --- Blocking (rt_sched.c) -------------------------------------------------------------
 * In a task these suspend only the calling task. Outside the task runtime (a program
 * without `thread`) they block the calling thread. */
enum { MK_WAIT_READ = 0, MK_WAIT_WRITE = 1 };
/* Wait until `fd` is ready in direction `dir`. `e`, when not NULL, is the held entry of
 * `fd`: closing it ends the wait. Returns 0, -ETIMEDOUT, -ECANCELED (the task was
 * cancelled), -EBADF (the entry was closed) or the negative errno of the reactor. */
int mk_rt_wait_fd(mk_entry *e, int fd, int dir, uint64_t deadline);
/* Sleep until the steady clock reaches `deadline`. 0, or -ECANCELED. */
int mk_rt_sleep_until(uint64_t deadline);
/* -ECANCELED when the calling task has been cancelled, else 0. Cancellation is sticky:
 * every later blocking call of the task fails too. */
int mk_rt_check_cancel(void);
/* Run fn(arg) to completion on a thread of the blocking pool and suspend the calling task
 * until it returns. Not cancellable: the caller's stack holds `arg` until fn returns.
 * Outside a task, or when no pool thread can be started, fn runs on the calling thread. */
void mk_rt_offload(void (*fn)(void *), void *arg);
/* The running task, NULL outside the task runtime. */
struct mk_task *mk_rt_self(void);
/* Give way briefly while another thread finishes a short step: the calling task yields to
 * its worker's other tasks, and the thread yields the processor. */
void mk_rt_backoff(void);
/* Wake `t`, which waits in mk_rt_wait_fd, because its entry was closed. Called with the
 * handle table lock held; `t` stays alive until it clears itself as the waiter. */
void mk_rt_wake_closed(struct mk_task *t);

/* Process start (host_io.c): arguments, OpenSSL configuration, the network unit and the
 * handle bound (mk_rt_set_max_handles). Called once, by mk_rt_main or, for programs
 * emitted without mk_rt_main, by mk_os_init. */
void mk_os_start(int argc, char **argv);
void mk_os_init(int argc, char **argv);

#ifdef MK_RT_TESTING
/* Test builds only. Allocation events of the classes in `classes` are counted from the
 * next one, numbered from 1; event number `index` fails, and with `persistent` every
 * later counted event fails too. `index` 0 counts without failing. Returns the number of
 * events counted since the previous call. */
uint64_t mk_rt_test_fail_alloc(uint64_t index, bool persistent, unsigned classes);
#endif

#endif
