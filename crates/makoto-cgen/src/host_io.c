/* Host operations of checked-native Makoto programs: the handle table, files and
 * directories (fs), arguments, environment and process attributes (env), clocks and sleeps (time), entropy
 * (rand), console bytes (io) and stop signals (env). Each Makoto slice crosses this boundary with its actual
 * length, separate from the requested span.
 *
 * Every entry point keeps its row of the host contract table (Kotowari 04 §9.12): it
 * validates every argument and returns a negative code in [-4095, -1] without writing
 * when one is invalid (H1, H2), and writes a lent buffer only inside the row's window
 * (H3). In a task, file system calls run on the blocking pool (rt_sched.c), so they
 * suspend only the calling task. */
#include "rt_internal.h"
#include "rt_abi.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#if MK_EPOLL
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#endif
#ifdef MK_OPENSSL
#include <openssl/crypto.h>
#endif

extern char **environ;

static int program_argc;
static char **program_argv;
static bool started;

/* --- Process start --------------------------------------------------------------------
 *
 * OpenSSL loads its configuration file the first time the default library context is
 * used: openssl.cnf in the directory compiled into the archive, or the file OPENSSL_CONF
 * names. That file can activate provider modules and engines, which are code, set default
 * algorithm properties, and apply a TLS policy to every SSL_CTX. Settling the question
 * here, as the first OpenSSL call of the process, means no later call loads one: the
 * library runs with its built-in default provider and its own TLS defaults. OpenSSL also
 * registers no exit handler, because tasks on other workers may still use it while the
 * process exits. */
static uint32_t configured_max_handles = 65536;

void mk_rt_set_max_handles(uint32_t max_handles) {
    if (started) mk_rt_fatal("mk_rt_set_max_handles after the runtime started");
    if (max_handles < 128 || max_handles > 16777216)
        mk_rt_fatal("[runtime] max_handles is outside 128..=16777216");
    configured_max_handles = max_handles;
}

void mk_os_start(int argc, char **argv) {
    if (started) mk_rt_fatal("the host runtime was started twice");
    started = true;
    program_argc = argc;
    program_argv = argv;
    mk_handle_limit(configured_max_handles);
#ifdef MK_OPENSSL
    if (OPENSSL_init_crypto(OPENSSL_INIT_NO_LOAD_CONFIG | OPENSSL_INIT_NO_ATEXIT, NULL) != 1) {
        fputs("makoto: OpenSSL could not be initialized without its configuration file\n", stderr);
        exit(EXIT_FAILURE);
    }
#endif
    mk_net_init();
#ifdef MK_RT_TESTING
    const char *at = getenv("MAKOTO_RT_FAIL_ALLOC");
    if (at && *at) (void)mk_rt_test_fail_alloc(strtoull(at, NULL, 10), false, MK_ALLOC_HEAP | MK_ALLOC_SPAWN);
#endif
}

/* The generated main of a program emitted without mk_rt_main calls this first. */
void mk_os_init(int argc, char **argv) { mk_os_start(argc, argv); }

int64_t mk_string_arg(const uint8_t *buf, uint64_t cap, uint64_t used, char *out, size_t max) {
    if (!used || used > cap || !buf) return -EINVAL;
    if (used >= max) return -ENAMETOOLONG;
    if (memchr(buf, 0, (size_t)used)) return -EINVAL;
    memcpy(out, buf, (size_t)used);
    out[used] = 0;
    return 0;
}

/* --- Handle table ---------------------------------------------------------------------- */

enum { CHUNK = 1024, MAX_SLOTS = 1 << 24 };
#define NO_SLOT UINT32_MAX
#define GENERATION_LIMIT ((uint64_t)1 << 39) /* generation << 24 stays below 2^63 */

static pthread_mutex_t handles_lock = PTHREAD_MUTEX_INITIALIZER;
static mk_entry *chunks[MAX_SLOTS / CHUNK]; /* chunks never move, so entries stay put */
static uint32_t slot_limit = 65536, slots_used, free_head = NO_SLOT;
static uint64_t next_generation = 1;

static void lock_handles(void) {
    if (pthread_mutex_lock(&handles_lock) != 0) mk_rt_fatal("pthread_mutex_lock failed");
}
static void unlock_handles(void) {
    if (pthread_mutex_unlock(&handles_lock) != 0) mk_rt_fatal("pthread_mutex_unlock failed");
}
static mk_entry *slot_entry(uint32_t slot) { return &chunks[slot / CHUNK][slot % CHUNK]; }

void mk_handle_limit(uint32_t max_handles) {
    if (max_handles < 128 || max_handles > MAX_SLOTS)
        mk_rt_fatal("[runtime] max_handles is outside 128..=16777216");
    slot_limit = max_handles;
}

/* The resources of an entry, taken out under the lock and released outside it. */
typedef struct { int fd; void *dir, *tls; bool broken; } resources;

/* With the lock held: take the entry's resources and put its slot on the free list. */
static resources take_and_free(mk_entry *e) {
    resources r = {e->fd, e->dir, e->tls, e->broken};
    uint32_t slot = e->slot;
    *e = (mk_entry){.slot = slot, .next_free = free_head, .fd = -1};
    free_head = slot;
    return r;
}

static int64_t release_resources(resources r) {
    mk_net_tls_free(r.tls, r.broken);
    int rc = r.dir ? closedir(r.dir) : close(r.fd);
    return rc == 0 ? 0 : mk_err(errno);
}

int64_t mk_handle_save(int fd, mk_kind kind, uint32_t timeout_ms) {
    DIR *dir = NULL;
    int64_t err = 0;
    if (kind == MK_DIR) {
        if (mk_rt_inject_failure(MK_ALLOC_INTERNAL)) err = -ENOMEM;
        else if (!(dir = fdopendir(fd))) err = mk_err(errno);
        if (err) {
            close(fd);
            return err;
        }
    }
    lock_handles();
    uint32_t slot = NO_SLOT;
    if (next_generation >= GENERATION_LIMIT) {
        err = -EMFILE;
    } else if (free_head != NO_SLOT) {
        slot = free_head;
        free_head = slot_entry(slot)->next_free;
    } else if (slots_used >= slot_limit) {
        err = -EMFILE;
    } else if (!chunks[slots_used / CHUNK] &&
               !(chunks[slots_used / CHUNK] = mk_rt_alloc(CHUNK * sizeof(mk_entry)))) {
        err = -ENOMEM;
    } else {
        slot = slots_used++;
        if (slot % CHUNK == 0)
            for (uint32_t i = 0; i < CHUNK; ++i) chunks[slot / CHUNK][i] = (mk_entry){.fd = -1};
    }
    int64_t handle = err;
    if (!err) {
        mk_entry *e = slot_entry(slot);
        *e = (mk_entry){.generation = next_generation++, .slot = slot, .next_free = NO_SLOT,
                        .kind = kind, .fd = fd, .dir = dir, .timeout_ms = timeout_ms};
        handle = (int64_t)(e->generation << 24 | slot);
    }
    unlock_handles();
    if (err) {
        if (dir) closedir(dir);
        else close(fd);
    }
    return handle;
}

/* With the lock held: the open entry named by `h`, or NULL. */
static mk_entry *find_entry(int64_t h, unsigned kinds) {
    if (h <= 0) return NULL;
    uint64_t slot = (uint64_t)h & (MAX_SLOTS - 1), generation = (uint64_t)h >> 24;
    if (slot >= slots_used) return NULL;
    mk_entry *e = slot_entry((uint32_t)slot);
    if (e->kind == MK_FREE || e->generation != generation || e->closing || !(kinds & MK_KIND(e->kind)))
        return NULL;
    return e;
}

mk_entry *mk_handle_acquire(int64_t h, unsigned kinds, int64_t *err) {
    for (;;) {
        lock_handles();
        mk_entry *e = find_entry(h, kinds);
        bool momentary = e && e->busy && !e->blocked;
        if (!e) *err = -EBADF;
        else if (!e->busy) e->busy = true;
        else if (!momentary) *err = -EBUSY, e = NULL;
        unlock_handles();
        if (!momentary) return e;
        /* The holder runs on another thread (a task on this worker that holds an entry is
         * running or blocked) and releases it or blocks without waiting on anything. */
        mk_rt_backoff();
    }
}

void mk_handle_release(mk_entry *e) {
    lock_handles();
    e->busy = false;
    if (!e->closing) {
        unlock_handles();
        return;
    }
    resources r = take_and_free(e);
    unlock_handles();
    (void)release_resources(r); /* the close already returned 0 to its caller */
}

int64_t mk_handle_close_held(mk_entry *e) {
    lock_handles();
    resources r = take_and_free(e);
    unlock_handles();
    return release_resources(r);
}

int64_t mk_handle_close(int64_t h, unsigned kinds) {
    lock_handles();
    mk_entry *e = find_entry(h, kinds);
    if (!e) {
        unlock_handles();
        return -EBADF;
    }
    if (e->busy) {
        e->closing = true;
        if (e->waiter) mk_rt_wake_closed(e->waiter);
        unlock_handles();
        return 0;
    }
    resources r = take_and_free(e);
    unlock_handles();
    return release_resources(r);
}

bool mk_handle_set_waiter(mk_entry *e, struct mk_task *t) {
    lock_handles();
    bool ok = !e->closing;
    if (ok) e->waiter = t, e->blocked = true;
    unlock_handles();
    return ok;
}

bool mk_handle_clear_waiter(mk_entry *e) {
    lock_handles();
    e->waiter = NULL;
    e->blocked = false;
    bool closed = e->closing;
    unlock_handles();
    return closed;
}

void mk_handle_offload(mk_entry *e, void (*fn)(void *), void *arg) {
    lock_handles();
    e->blocked = true;
    unlock_handles();
    mk_rt_offload(fn, arg);
    lock_handles();
    e->blocked = false;
    unlock_handles();
}

/* --- Console (io) ---------------------------------------------------------------------- */

/* The same FILE streams as the generated print operations, so output stays in order. */
static int64_t put_bytes(FILE *stream, const uint8_t *b, uint64_t len) {
    if (len && fwrite(b, 1, (size_t)len, stream) != len) return -EIO;
    return 0;
}
int64_t mk_print_bytes(const uint8_t *b, uint64_t len) { return put_bytes(stdout, b, len); }
int64_t mk_eprint_bytes(const uint8_t *b, uint64_t len) { return put_bytes(stderr, b, len); }

/* --- Arguments and environment (env) -------------------------------------------------- */

/* Contract: 0 <= result <= cap; window [0, cap). */
int64_t mk_os_arg(uint64_t i, uint8_t *out, uint64_t cap) {
    if (i >= (uint64_t)program_argc || !program_argv[i]) return -ENOENT;
    size_t len = strlen(program_argv[i]);
    if (len > cap) return -ENOBUFS;
    if (len) memcpy(out, program_argv[i], len);
    return (int64_t)len;
}

/* The process environment is read-only (D-184): nothing in a Makoto program or this
 * runtime changes it, so reading `environ` without a lock is safe.
 * Contract: 0 <= result (the value's full length); min(result, cap) bytes are written;
 * window [0, cap). */
int64_t mk_os_env_get(const uint8_t *name, uint64_t name_len, uint8_t *out, uint64_t cap) {
    if (name_len == 0 || memchr(name, '=', (size_t)name_len) || memchr(name, 0, (size_t)name_len))
        return -EINVAL;
    for (char **p = environ; p && *p; ++p) {
        if (strncmp(*p, (const char *)name, (size_t)name_len) == 0 && (*p)[name_len] == '=') {
            const char *value = *p + name_len + 1;
            size_t len = strlen(value);
            size_t n = len < cap ? len : (size_t)cap;
            if (n) memcpy(out, value, n);
            return (int64_t)len;
        }
    }
    return -ENOENT;
}

/* --- Process attributes (env, D-206) ---------------------------------------------------
 *
 * What a private Linux service does before it reads keys: no core dump (RLIMIT_CORE soft
 * and hard limits 0) and not dumpable, which also stops a ptrace attach by another process
 * of the same user. Each setting is read back, so success means the kernel holds both.
 * Both are process-wide, never raised again by this runtime, and kept by every thread and
 * task. A second call is harmless. Elsewhere nothing changes and the result is -ENOTSUP:
 * whether to run unprotected is the caller's decision.
 * Contract: result = 0. */
int64_t mk_os_harden_process(void) {
#if MK_EPOLL
    const struct rlimit zero = {0, 0};
    struct rlimit now;
    if (setrlimit(RLIMIT_CORE, &zero) != 0) return mk_err(errno);
    if (getrlimit(RLIMIT_CORE, &now) != 0) return mk_err(errno);
    if (now.rlim_cur != 0 || now.rlim_max != 0) return -EPERM;
    if (prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0) return mk_err(errno);
    int dumpable = prctl(PR_GET_DUMPABLE, 0, 0, 0, 0);
    if (dumpable < 0) return mk_err(errno);
    return dumpable == 0 ? 0 : -EPERM;
#else
    return -ENOTSUP;
#endif
}

/* --- Stop signals (env, D-215) ----------------------------------------------------------
 * The first os_signal_wait installs one handler for SIGINT, SIGQUIT and SIGTERM, kept for
 * the rest of the process. The handler only writes the signal's number as one byte to a
 * non-blocking pipe, with write(2), which is async-signal-safe, and restores errno. A
 * waiter reads the next byte, so each delivered signal is reported once, to one waiter,
 * in arrival order. A signal that arrives while the same signal is still pending merges
 * with it (POSIX), and a full pipe (thousands of unread signals) drops the newest. Before
 * the first call these signals keep their action; afterwards they no longer end the
 * process, so a program that calls this keeps waiting for as long as it should stop on
 * request. SA_RESTART restarts interrupted system calls; the runtime's own waits treat
 * EINTR as a spurious wake-up. */
static const int stop_signals[3] = {SIGINT, SIGQUIT, SIGTERM};
static int stop_pipe[2] = {-1, -1};
static int stop_error;
static pthread_once_t stop_once = PTHREAD_ONCE_INIT;

static void stop_handler(int sig) {
    int saved = errno;
    unsigned char b = (unsigned char)sig;
    ssize_t r = write(stop_pipe[1], &b, 1);
    (void)r;
    errno = saved;
}

static void stop_install(void) {
    int p[2];
#if MK_EPOLL
    if (pipe2(p, O_CLOEXEC | O_NONBLOCK) != 0) {
        stop_error = errno;
        return;
    }
#else
    if (pipe(p) != 0) {
        stop_error = errno;
        return;
    }
    for (int i = 0; i < 2; ++i) {
        int fl = fcntl(p[i], F_GETFL);
        if (fl < 0 || fcntl(p[i], F_SETFL, fl | O_NONBLOCK) != 0 || fcntl(p[i], F_SETFD, FD_CLOEXEC) != 0) {
            stop_error = errno;
            close(p[0]);
            close(p[1]);
            return;
        }
    }
#endif
    stop_pipe[0] = p[0];
    stop_pipe[1] = p[1];
    struct sigaction sa, old[3];
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = stop_handler;
    sa.sa_flags = SA_RESTART;
    sigemptyset(&sa.sa_mask);
    for (int i = 0; i < 3; ++i) (void)sigaddset(&sa.sa_mask, stop_signals[i]);
    for (int i = 0; i < 3; ++i) {
        if (sigaction(stop_signals[i], &sa, &old[i]) != 0) {
            stop_error = errno;
            while (i--) (void)sigaction(stop_signals[i], &old[i], NULL);
            return;
        }
    }
    /* A mask inherited across exec could block them in every thread: unblock them here. */
    (void)pthread_sigmask(SIG_UNBLOCK, &sa.sa_mask, NULL);
}

/* Contract: result in {2, 3, 15}. `ms` is at most INT_MAX; 0 reports a signal already
 * received and otherwise returns -ETIMEDOUT at once. */
int64_t mk_os_signal_wait(uint32_t ms) {
    if (ms > INT_MAX) return -EINVAL;
    int64_t err = mk_rt_check_cancel();
    if (err) return err;
    (void)pthread_once(&stop_once, stop_install);
    if (stop_error) return mk_err(stop_error);
    uint64_t deadline = mk_rt_now_ms() + ms;
    /* Each waiter waits on its own descriptor of the pipe: a reactor keys registrations on
     * the descriptor, so two waiters on one worker must not share one. */
    int fd = fcntl(stop_pipe[0], F_DUPFD_CLOEXEC, 0);
    if (fd < 0) return mk_err(errno);
    for (;;) {
        unsigned char b;
        ssize_t got = read(fd, &b, 1);
        if (got == 1) {
            err = b == SIGINT || b == SIGQUIT || b == SIGTERM ? (int64_t)b : -EIO;
            break;
        }
        if (got < 0 && errno == EINTR) continue;
        if (got == 0 || (errno != EAGAIN && errno != EWOULDBLOCK)) {
            err = got == 0 ? -EIO : mk_err(errno);
            break;
        }
        if (ms == 0) {
            err = -ETIMEDOUT;
            break;
        }
        int w = mk_rt_wait_fd(NULL, fd, MK_WAIT_READ, deadline);
        if (w) {
            err = w;
            break;
        }
    }
    close(fd);
    return err;
}

/* --- Files and directories (fs) -------------------------------------------------------- */

struct open_job { const char *path; uint8_t mode; int64_t result; };

/* Modes 6 and 7 take "/" or "/c1/.../ck" only: absolute, every component nonempty and
 * neither "." nor "..", no trailing slash. With no link followed either, the opened object
 * is the one the path names lexically. */
static bool canonical_absolute(const char *p) {
    if (p[0] != '/') return false;
    if (!p[1]) return true;
    for (const char *c = p + 1;;) {
        const char *slash = strchr(c, '/');
        size_t n = slash ? (size_t)(slash - c) : strlen(c);
        if (n == 0 || (n == 1 && c[0] == '.') || (n == 2 && c[0] == '.' && c[1] == '.')) return false;
        if (!slash) return true;
        c = slash + 1;
    }
}

/* Each intermediate directory of the walk: a directory, never through a link, opened for
 * search only (O_PATH on Linux, O_SEARCH on macOS), so search permission suffices, as for
 * an ordinary path lookup. With O_PATH, O_NOFOLLOW opens a link itself; O_DIRECTORY then
 * refuses it (ENOTDIR). */
#if defined(O_PATH)
#define WALK_FLAGS (O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)
#elif defined(O_SEARCH)
#define WALK_FLAGS (O_SEARCH | O_NOFOLLOW | O_CLOEXEC)
#else
#define WALK_FLAGS (O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)
#endif

static int open_at(int dir, const char *name, int flags) {
    int fd;
    do { fd = openat(dir, name, flags); } while (fd < 0 && errno == EINTR);
    return fd;
}

/* After a failed O_NOFOLLOW openat of `name` in `dir`: -ELOOP when `name` is a symbolic
 * link (systems report ELOOP or ENOTDIR for one, depending on the other flags), else the
 * error itself. */
static int64_t walk_error(int dir, const char *name, int e) {
    struct stat st;
    if (fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISLNK(st.st_mode)) return -ELOOP;
    return mk_err(e);
}

/* Open a canonical absolute path from "/" one component at a time, each relative to the
 * descriptor of its parent, which stays open until the child is open, so no component can
 * be replaced by a link between two steps. Intermediate components use WALK_FLAGS, the last
 * one `flags` (which hold O_NOFOLLOW). A descriptor, or a negative status. */
static int64_t open_walk(const char *path, int flags) {
    char buf[PATH_MAX];
    size_t len = strlen(path);
    if (len >= sizeof buf) return -ENAMETOOLONG;
    memcpy(buf, path, len + 1);
    if (!buf[1]) {
        int fd = open_at(AT_FDCWD, "/", flags);
        return fd < 0 ? mk_err(errno) : fd;
    }
    int dir = open_at(AT_FDCWD, "/", WALK_FLAGS);
    if (dir < 0) return mk_err(errno);
    for (char *c = buf + 1;;) {
        char *slash = strchr(c, '/');
        if (slash) *slash = 0;
        int fd = open_at(dir, c, slash ? WALK_FLAGS : flags);
        int64_t err = fd < 0 ? walk_error(dir, c, errno) : 0;
        close(dir);
        if (err) return err;
        if (!slash) return fd;
        /* O_DIRECTORY | O_NOFOLLOW already refuse a link; check what was opened anyway. */
        struct stat st;
        if (fstat(fd, &st) != 0) err = mk_err(errno);
        else if (S_ISLNK(st.st_mode)) err = -ELOOP;
        else if (!S_ISDIR(st.st_mode)) err = -ENOTDIR;
        if (err) {
            close(fd);
            return err;
        }
        dir = fd;
        c = slash + 1;
    }
}

#if MK_EPOLL
/* openat2(2) (Linux 5.6) resolves the whole path with RESOLVE_NO_SYMLINKS. The layout is
 * the kernel's struct open_how; the system call number is the same on x86-64 and arm64. */
#ifndef SYS_openat2
#define SYS_openat2 437
#endif
struct mk_open_how { uint64_t flags, mode, resolve; };
#define MK_RESOLVE_NO_SYMLINKS UINT64_C(0x04)

static int64_t open_no_links(const char *path, int flags) {
    /* RESOLVE_NO_SYMLINKS rejects every link, including the final component.
     * O_NOFOLLOW would instead make O_DIRECTORY report ENOTDIR for a final
     * link. Keep it on each openat in the fallback walk below. */
    struct mk_open_how how = {(uint64_t)(unsigned)(flags & ~O_NOFOLLOW), 0, MK_RESOLVE_NO_SYMLINKS};
    long fd;
    do { fd = syscall(SYS_openat2, AT_FDCWD, path, &how, sizeof how); } while (fd < 0 && errno == EINTR);
    if (fd >= 0) return fd;
    /* An older kernel, or a seccomp filter written before openat2, which reports EPERM. */
    if (errno != ENOSYS && errno != EPERM) return mk_err(errno);
    return open_walk(path, flags);
}
#else
static int64_t open_no_links(const char *path, int flags) { return open_walk(path, flags); }
#endif

int64_t mk_path_parent(char *path, const char **name, struct stat *st) {
    if (!canonical_absolute(path) || !path[1]) return -EINVAL;
    char *last = strrchr(path, '/');
    *name = last + 1;
    int64_t dir;
    if (last == path) {
        int fd = open_at(AT_FDCWD, "/", WALK_FLAGS);
        dir = fd < 0 ? mk_err(errno) : fd;
    } else {
        *last = 0;
        dir = open_no_links(path, WALK_FLAGS);
        *last = '/';
    }
    if (dir < 0) return dir;
    int fd = (int)dir, rc;
    struct stat parent;
    int64_t err = 0;
    if (fstat(fd, &parent) != 0) err = mk_err(errno);
    else if (!S_ISDIR(parent.st_mode)) err = -ENOTDIR;
    else {
        do { rc = fstatat(fd, *name, st, AT_SYMLINK_NOFOLLOW); } while (rc != 0 && errno == EINTR);
        if (rc != 0) err = mk_err(errno);
        else if (S_ISLNK(st->st_mode)) err = -ELOOP;
    }
    if (err) {
        close(fd);
        return err;
    }
    return fd;
}

static void open_run(void *arg) {
    struct open_job *j = arg;
    int flags = O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
    switch (j->mode) {
        case 0:
        case 4:
        case 6: flags |= O_RDONLY; break;
        case 1: flags |= O_WRONLY | O_CREAT | O_EXCL; break;
        case 5: flags |= O_RDWR | O_CREAT | O_EXCL; break;
        case 2:
        case 7: flags |= O_RDONLY | O_DIRECTORY; break;
        default: flags |= O_RDWR | O_CREAT; break; /* 3: lock file */
    }
    int fd;
    if (j->mode >= 6) {
        int64_t r = open_no_links(j->path, flags);
        if (r < 0) {
            j->result = r;
            return;
        }
        fd = (int)r;
    } else if ((fd = open(j->path, flags, 0600)) < 0) {
        j->result = mk_err(errno);
        return;
    }
    struct stat st;
    int64_t err = 0;
    bool directory = j->mode == 2 || j->mode == 7;
    if (fstat(fd, &st) < 0) err = mk_err(errno);
    else if (!directory && !S_ISREG(st.st_mode)) err = -EINVAL; /* O_DIRECTORY checks 2, 7 */
    else if (j->mode == 4 && (st.st_uid != geteuid() || (st.st_mode & 0077))) err = -EACCES;
    else if (j->mode == 3 && flock(fd, LOCK_EX | LOCK_NB)) err = mk_err(errno);
    if (err) close(fd);
    j->result = err ? err : fd;
}

/* Modes: 0 read, 1 create for writing, 2 directory, 3 lock file (created, exclusively
 * locked), 4 read an owner-only file, 5 create for reading and writing, and (D-206) 6 read
 * and 7 directory by a canonical absolute path with no link in any component (-ELOOP).
 * Contract: result >= 1. */
int64_t mk_os_open(const uint8_t *path, uint64_t cap, uint64_t n, uint8_t mode) {
    char p[PATH_MAX];
    int64_t err = mk_string_arg(path, cap, n, p, sizeof p);
    if (err) return err;
    if (mode > 7 || (mode >= 6 && !canonical_absolute(p))) return -EINVAL;
    if ((err = mk_rt_check_cancel())) return err;
    struct open_job j = {p, mode, 0};
    mk_rt_offload(open_run, &j);
    if (j.result < 0) return j.result;
    mk_kind kind = mode == 2 || mode == 7 ? MK_DIR : mode == 3 ? MK_LOCK : MK_FILE;
    return mk_handle_save((int)j.result, kind, 0);
}

struct path_job { int op; const char *a, *b; int64_t result; };

static void path_run(void *arg) {
    struct path_job *j = arg;
    int rc = j->op == 0 ? mkdir(j->a, 0700) : j->op == 1 ? unlink(j->a) : link(j->a, j->b);
    j->result = rc == 0 ? 0 : mk_err(errno);
}

static int64_t path_op(int op, const char *a, const char *b) {
    int64_t err = mk_rt_check_cancel();
    if (err) return err;
    struct path_job j = {op, a, b, 0};
    mk_rt_offload(path_run, &j);
    return j.result;
}

/* Contract of mkdir, unlink and link: result = 0. */
int64_t mk_os_mkdir(const uint8_t *path, uint64_t cap, uint64_t n) {
    char p[PATH_MAX];
    int64_t err = mk_string_arg(path, cap, n, p, sizeof p);
    return err ? err : path_op(0, p, NULL);
}

int64_t mk_os_unlink(const uint8_t *path, uint64_t cap, uint64_t n) {
    char p[PATH_MAX];
    int64_t err = mk_string_arg(path, cap, n, p, sizeof p);
    return err ? err : path_op(1, p, NULL);
}

int64_t mk_os_link(const uint8_t *src, uint64_t sc, uint64_t sn, const uint8_t *dst, uint64_t dc,
                   uint64_t dn) {
    char a[PATH_MAX], b[PATH_MAX];
    int64_t err = mk_string_arg(src, sc, sn, a, sizeof a);
    if (!err) err = mk_string_arg(dst, dc, dn, b, sizeof b);
    return err ? err : path_op(2, a, b);
}

struct io_job { int op; int fd; uint8_t *buf; size_t n; off_t position; int64_t result; };

static void io_run(void *arg) {
    struct io_job *j = arg;
    ssize_t rc;
    do {
        switch (j->op) {
            case 0: rc = read(j->fd, j->buf, j->n); break;
            case 1: rc = pread(j->fd, j->buf, j->n, j->position); break;
            case 2: rc = write(j->fd, j->buf, j->n); break;
            default: rc = fsync(j->fd); break;
        }
    } while (rc < 0 && errno == EINTR);
    j->result = rc < 0 ? mk_err(errno) : rc;
}

/* A file operation on a held entry: cancellation is checked first, and the result of
 * read, pread and write never exceeds n. */
static int64_t file_io(mk_entry *e, int op, uint8_t *buf, uint64_t n, uint64_t position) {
    int64_t err = mk_rt_check_cancel();
    if (err) return err;
    struct io_job j = {op, e->fd, buf, (size_t)n, (off_t)position, 0};
    mk_handle_offload(e, io_run, &j);
    return j.result;
}

/* File handles only (04 §9.12). Contract: 0 <= result <= n; window [start, start + n). */
int64_t mk_os_read(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_FILE), &err);
    if (!e) return err;
    int64_t rc = !mk_span_ok(cap, start, n) || n > SSIZE_MAX ? -EINVAL
               : n == 0 ? 0 : file_io(e, 0, out + start, n, 0);
    mk_handle_release(e);
    return rc;
}

int64_t mk_os_read_at(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n,
                      uint64_t position) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_FILE), &err);
    if (!e) return err;
    int64_t rc = !mk_span_ok(cap, start, n) || n > SSIZE_MAX || position > INT64_MAX ||
                         n > (uint64_t)INT64_MAX - position ? -EINVAL
               : n == 0 ? 0 : file_io(e, 1, out + start, n, position);
    mk_handle_release(e);
    return rc;
}

/* Contract: 0 <= result <= n. */
int64_t mk_os_write(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start, uint64_t n) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_FILE), &err);
    if (!e) return err;
    int64_t rc = !mk_span_ok(cap, start, n) || n > SSIZE_MAX ? -EINVAL
               : n == 0 ? 0 : file_io(e, 2, (uint8_t *)(uintptr_t)(in + start), n, 0);
    mk_handle_release(e);
    return rc;
}

/* Files and directories (a directory is synced after a link or unlink in it).
 * Contract: result = 0. */
int64_t mk_os_sync(int64_t h) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_FILE) | MK_KIND(MK_DIR), &err);
    if (!e) return err;
    int64_t rc = file_io(e, 3, NULL, 0, 0);
    mk_handle_release(e);
    return rc;
}

/* Every kind of handle; never cancelled. Contract: result = 0. */
int64_t mk_os_close(int64_t h) { return mk_handle_close(h, MK_ANY_KIND); }

struct dir_job { DIR *dir; uint8_t *out; uint64_t cap; int64_t result; };

static void dir_run(void *arg) {
    struct dir_job *j = arg;
    for (;;) {
        errno = 0;
        struct dirent *item = readdir(j->dir);
        if (!item) {
            j->result = errno ? mk_err(errno) : 0;
            return;
        }
        if (!strcmp(item->d_name, ".") || !strcmp(item->d_name, "..")) continue;
        size_t n = strlen(item->d_name);
        if (n > j->cap) {
            j->result = -ENOBUFS; /* the entry is consumed, as in 0.1 */
            return;
        }
        memcpy(j->out, item->d_name, n);
        j->result = (int64_t)n;
        return;
    }
}

/* Contract: 0 <= result <= cap (0 at the end); window [0, cap). */
int64_t mk_os_dir_next(int64_t h, uint8_t *out, uint64_t cap) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_DIR), &err);
    if (!e) return err;
    struct dir_job j = {e->dir, out, cap, 0};
    if ((j.result = mk_rt_check_cancel()) == 0) mk_handle_offload(e, dir_run, &j);
    mk_handle_release(e);
    return j.result;
}

/* tmpfile creates a private, anonymous read/write file. Keep an independent close-on-exec
 * descriptor for the same open file description. */
static void temp_run(void *arg) {
    int64_t *result = arg;
    FILE *file = tmpfile();
    if (!file) {
        *result = mk_err(errno);
        return;
    }
    int fd = fcntl(fileno(file), F_DUPFD_CLOEXEC, 0);
    int err = errno;
    fclose(file);
    *result = fd < 0 ? mk_err(err) : fd;
}

/* Contract: result >= 1. */
int64_t mk_os_tempfile(void) {
    int64_t result = mk_rt_check_cancel();
    if (result) return result;
    mk_rt_offload(temp_run, &result);
    return result < 0 ? result : mk_handle_save((int)result, MK_FILE, 0);
}

/* Stable file identity and modification metadata: eight little-endian words (device,
 * inode, links, size, modification and change times). The caller compares them across its
 * own reads and a pathname re-open. Contract: result = 64; window [0, cap). */
int64_t mk_os_file_snapshot(int64_t h, uint8_t *out, uint64_t cap) {
    if (cap < 64) return -ENOBUFS;
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_FILE), &err);
    if (!e) return err;
    struct stat st;
    int rc;
    do { rc = fstat(e->fd, &st); } while (rc < 0 && errno == EINTR);
    int saved = errno;
    mk_handle_release(e);
    if (rc < 0) return mk_err(saved);
    if (!S_ISREG(st.st_mode)) return -EINVAL;
#if MK_KQUEUE
    const struct timespec modified = st.st_mtimespec, changed = st.st_ctimespec;
#else
    const struct timespec modified = st.st_mtim, changed = st.st_ctim;
#endif
    const uint64_t words[8] = {
        (uint64_t)st.st_dev, (uint64_t)st.st_ino, (uint64_t)st.st_nlink,
        (uint64_t)st.st_size, (uint64_t)modified.tv_sec, (uint64_t)modified.tv_nsec,
        (uint64_t)changed.tv_sec, (uint64_t)changed.tv_nsec
    };
    for (unsigned i = 0; i < 8; ++i)
        for (unsigned j = 0; j < 8; ++j) out[8 * i + j] = (uint8_t)(words[i] >> (8 * j));
    return 64;
}

/* Type, permission bits and owner of a file, directory or lock handle (D-206): eight
 * little-endian words (st_mode with its type and twelve permission bits, owner uid, owner
 * gid, the process's effective uid and gid at the call, device, inode, links). Device,
 * inode and links are encoded as os_file_snapshot encodes them, so the two compare.
 * Contract: result = 64; window [0, 64). */
static int64_t stat_words(const struct stat *st, uint8_t *out) {
    const uint64_t words[8] = {
        (uint64_t)st->st_mode, (uint64_t)st->st_uid, (uint64_t)st->st_gid,
        (uint64_t)geteuid(), (uint64_t)getegid(),
        (uint64_t)st->st_dev, (uint64_t)st->st_ino, (uint64_t)st->st_nlink
    };
    for (unsigned i = 0; i < 8; ++i)
        for (unsigned j = 0; j < 8; ++j) out[8 * i + j] = (uint8_t)(words[i] >> (8 * j));
    return 64;
}

int64_t mk_os_file_stat(int64_t h, uint8_t *out, uint64_t cap) {
    if (cap < 64) return -ENOBUFS;
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_FILE) | MK_KIND(MK_DIR) | MK_KIND(MK_LOCK), &err);
    if (!e) return err;
    struct stat st;
    int rc;
    do { rc = fstat(e->fd, &st); } while (rc < 0 && errno == EINTR);
    int saved = errno;
    mk_handle_release(e);
    if (rc < 0) return mk_err(saved);
    return stat_words(&st, out);
}

struct path_stat_job { char *path; struct stat st; int64_t result; };

static void path_stat_run(void *arg) {
    struct path_stat_job *j = arg;
    const char *name;
    int64_t dir = mk_path_parent(j->path, &name, &j->st);
    if (dir >= 0) close((int)dir);
    j->result = dir < 0 ? dir : 0;
}

/* The object a canonical absolute path names, with no link in any component, the last
 * included (-ELOOP), described as os_file_stat describes a handle (D-214): a socket, which
 * cannot be opened, can be checked before and after a connection. -EINVAL for any other
 * path. Contract: result = 64; window [0, 64). */
int64_t mk_os_path_stat(const uint8_t *path, uint64_t cap, uint64_t n, uint8_t *out, uint64_t out_cap) {
    if (out_cap < 64) return -ENOBUFS;
    char p[PATH_MAX];
    int64_t err = mk_string_arg(path, cap, n, p, sizeof p);
    if (err) return err;
    if (!canonical_absolute(p) || !p[1]) return -EINVAL;
    if ((err = mk_rt_check_cancel())) return err;
    struct path_stat_job j;
    memset(&j, 0, sizeof j);
    j.path = p;
    mk_rt_offload(path_stat_run, &j);
    return j.result < 0 ? j.result : stat_words(&j.st, out);
}

/* --- Clocks and sleeps (time) ---------------------------------------------------------- */

/* Contract: result >= 0. Monotonicity is not promised (04 §9.12, H5). */
int64_t mk_os_steady_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) < 0) return mk_err(errno);
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

int64_t mk_os_steady_ns(void) {
    struct timespec ts;
    /* Darwin rounds CLOCK_MONOTONIC to whole microseconds. A small native
     * batch can finish inside one such tick. Keep the raw counter precision. */
#if MK_KQUEUE
    const clockid_t clock_id = CLOCK_MONOTONIC_RAW;
#else
    const clockid_t clock_id = CLOCK_MONOTONIC;
#endif
    if (clock_gettime(clock_id, &ts) < 0) return mk_err(errno);
    if (ts.tv_sec < 0 || ts.tv_sec > (INT64_MAX - ts.tv_nsec) / 1000000000) return -ERANGE;
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

/* Contract: any i64 (a time before 1970 is negative). */
int64_t mk_os_unix_seconds(void) {
    struct timespec ts;
    return clock_gettime(CLOCK_REALTIME, &ts) == 0 ? (int64_t)ts.tv_sec : mk_err(errno);
}

int64_t mk_os_unix_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) < 0) return mk_err(errno);
    if (ts.tv_sec > INT64_MAX / 1000 - 1 || ts.tv_sec < INT64_MIN / 1000 + 1) return -ERANGE;
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

/* Contract of both sleeps: result = 0 (-ECANCELED for a cancelled task). */
int64_t mk_os_sleep_ms(uint32_t ms) { return mk_rt_sleep_until(mk_rt_now_ms() + ms); }

int64_t mk_os_sleep_until(uint64_t deadline_ms) { return mk_rt_sleep_until(deadline_ms); }

/* --- Entropy (rand) -------------------------------------------------------------------- */

/* Contract: result = 0; window [0, n). */
int64_t mk_os_random(uint8_t *out, uint64_t cap, uint64_t n) {
    if (n > cap) return -EINVAL;
#if MK_KQUEUE
    if (n) arc4random_buf(out, (size_t)n);
#else
    uint64_t done = 0;
    while (done < n) {
        size_t chunk = n - done > 33554431 ? 33554431 : (size_t)(n - done);
        ssize_t got = getrandom(out + done, chunk, 0);
        if (got < 0) {
            if (errno == EINTR) continue;
            return mk_err(errno);
        }
        done += (uint64_t)got;
    }
#endif
    return 0;
}

/* Read-only environment (D-184). The size query passes a zero-capacity
 * vector. A short allocation is left untouched, including its logical length.
 * Only complete NAME=value NUL records become visible to the caller. */
int64_t mk_vec_env_copy(uint8_t *data, uint64_t cap, uint64_t *len) {
    uint64_t size = 0;
    for (char **p = environ; p && *p; ++p) {
        size_t n = strlen(*p);
        const char *eq = memchr(*p, '=', n);
        if (!eq || eq == *p) return -EINVAL;
        if (n >= (uint64_t)INT64_MAX - size) return -EOVERFLOW;
        size += n + 1;
    }
    if (size <= cap) {
        uint64_t at = 0;
        for (char **p = environ; p && *p; ++p) {
            size_t n = strlen(*p) + 1;
            if (n > size - at) return -EOVERFLOW;
            memcpy(data + at, *p, n);
            at += n;
        }
        if (at != size) return -EOVERFLOW;
        *len = size;
    }
    return (int64_t)size;
}
