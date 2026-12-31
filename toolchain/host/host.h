// Operating system calls for the Makoto tools, included by bind.sh after
// the generated runtime. Paths are byte strings without NUL. Starting a
// program needs the ordinary single-threaded entry point.
#ifdef _WIN32
#include "host_windows.h"
#else
#include <signal.h>
#include <spawn.h>
#include <sys/file.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#ifdef M_TASK_PERMITS
#error "host.h requires a single-threaded program"
#endif
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif
#if defined(__linux__)
#include <sys/syscall.h>
#ifndef RENAME_NOREPLACE
#define RENAME_NOREPLACE 1
#endif
#endif

extern char **environ;

static int tool_path(char *out, m_slice path) { return path_copy(out, path, path.len); }

// Request fields end in NUL. Return NULL after the last one.
static const char *tool_field(m_slice request, uint64_t *at) {
    const char *start = (const char *)request.data + *at;
    const void *end = *at < request.len ? memchr(start, 0, request.len - *at) : NULL;
    if (!end) return NULL;
    *at = (uint64_t)((const char *)end - (const char *)request.data) + 1;
    return start;
}

static int tool_stream(m_i64 h, int number) {
    if (h == -1) return number;
    if (h == -2) return 2;
    int i = handle_slot(h);
    if (!i || !streams[i] || stream_mode[i] == 3) return -EBADF;
    if (stream_mode[i] == 1 && fflush(streams[i])) return -EIO;
    return fileno(streams[i]);
}

static int tool_removed(const char *entry, char **removed, size_t count) {
    for (size_t i = 0; i < count; i++)
        if (!strncmp(entry, removed[i], strlen(removed[i]))) return 1;
    return 0;
}

// Later settings replace earlier ones and inherited values.
static void tool_set(char **env, size_t *count, const char *entry) {
    size_t name = (size_t)(strchr(entry, '=') - entry) + 1;
    for (size_t i = 0; i < *count; i++)
        if (!strncmp(env[i], entry, name)) { env[i] = (char *)entry; return; }
    env[(*count)++] = (char *)entry;
}

static void tool_child(char **argv, char **env, const char *cwd, const int *fd, int report) {
    int error = 0;
    // The three sources may already be numbers 0 to 2, so move them first.
    int moved[3];
    for (int i = 0; i < 3; i++) {
        moved[i] = fd[i] < 0 ? open("/dev/null", i ? O_WRONLY : O_RDONLY) : fd[i];
        if (moved[i] >= 0) moved[i] = fcntl(moved[i], F_DUPFD_CLOEXEC, 3);
        if (moved[i] < 0) { error = errno; goto failed; }
    }
    for (int i = 0; i < 3; i++)
        if (dup2(moved[i], i) < 0) { error = errno; goto failed; }
    // tmpfile() does not set the close-on-exec flag.
    for (int i = 1; i < 128; i++)
        if (streams[i]) fcntl(fileno(streams[i]), F_SETFD, FD_CLOEXEC);
    struct sigaction plain;
    memset(&plain, 0, sizeof plain);
    plain.sa_handler = SIG_DFL;
    sigaction(SIGPIPE, &plain, NULL);
    sigset_t none;
    sigemptyset(&none);
    sigprocmask(SIG_SETMASK, &none, NULL);
    if (cwd[0] && chdir(cwd)) { error = errno; goto failed; }
    environ = env;
    // A name without a slash is looked up in the child's own PATH.
    if (strchr(argv[0], '/')) execve(argv[0], argv, env);
    else execvp(argv[0], argv);
    error = errno;
failed:
    while (write(report, &error, sizeof error) < 0 && errno == EINTR) {}
    _exit(127);
}

m_i64 HOST_SPAWN(m_slice request, m_i64 input, m_i64 output, m_i64 errors) {
    uint64_t at = 0;
    const char *program = tool_field(request, &at), *cwd = tool_field(request, &at);
    const char *mode = tool_field(request, &at), *number = tool_field(request, &at);
    if (!number || !program[0] || (strcmp(mode, "c") && strcmp(mode, "i"))) return -EINVAL;
    size_t count = 0;
    if (!number[0]) return -EINVAL;
    for (const char *p = number; *p; p++) {
        if (*p < '0' || *p > '9' || count > 1000000) return -EINVAL;
        count = count * 10 + (size_t)(*p - '0');
    }
    if (count > request.len) return -EINVAL;
    size_t inherited = 0;
    if (mode[0] == 'i') while (environ[inherited]) inherited++;
    size_t changes = 0;
    for (uint64_t i = at; i < request.len; i++) changes += !request.data[i];
    char **argv = calloc(count + 2, sizeof *argv);
    char **env = calloc(inherited + changes + 1, sizeof *env);
    char **removed = calloc(changes + 1, sizeof *removed);
    m_i64 result = -ENOMEM;
    int pipefd[2] = {-1, -1};
    if (!argv || !env || !removed) goto done;
    result = -EINVAL;
    argv[0] = (char *)program;
    for (size_t i = 1; i <= count; i++)
        if (!(argv[i] = (char *)tool_field(request, &at))) goto done;
    uint64_t first = at;
    size_t gone = 0, kept = 0;
    for (const char *f; (f = tool_field(request, &at));) {
        if (f[0] == '-' && f[1]) removed[gone++] = (char *)f + 1;
        else if (f[0] != '=' || f[1] == '=' || !f[1] || !strchr(f + 1, '=')) goto done;
    }
    if (at != request.len) goto done;
    for (size_t i = 0; i < inherited; i++)
        if (!tool_removed(environ[i], removed, gone)) env[kept++] = environ[i];
    at = first;
    for (const char *f; (f = tool_field(request, &at));)
        if (f[0] == '=') tool_set(env, &kept, f + 1);
    int fd[3] = {-1, -1, -1};
    m_i64 handles3[3] = {input, output, errors};
    for (int i = 0; i < 3; i++) {
        if (!handles3[i]) continue;
        fd[i] = tool_stream(handles3[i], i);
        if (fd[i] < 0) { result = fd[i]; goto done; }
    }
    if (fflush(stdout) || pipe(pipefd)) { result = -errno; goto done; }
    fcntl(pipefd[0], F_SETFD, FD_CLOEXEC);
    fcntl(pipefd[1], F_SETFD, FD_CLOEXEC);
    pid_t pid = fork();
    if (pid < 0) { result = -errno; goto done; }
    if (!pid) tool_child(argv, env, cwd, fd, pipefd[1]);
    close(pipefd[1]);
    pipefd[1] = -1;
    int error = 0;
    ssize_t got;
    do { got = read(pipefd[0], &error, sizeof error); } while (got < 0 && errno == EINTR);
    result = pid;
    if (got == (ssize_t)sizeof error) {
        while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
        result = error ? -error : -EIO;
    }
done:
    if (pipefd[0] >= 0) close(pipefd[0]);
    if (pipefd[1] >= 0) close(pipefd[1]);
    free(argv); free(env); free(removed);
    return result;
}

static m_i64 tool_status(int status) {
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    return WIFSIGNALED(status) ? 256 + WTERMSIG(status) : -EIO;
}

static uint64_t tool_clock(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000 + (uint64_t)t.tv_nsec / 1000000;
}

m_i64 HOST_WAIT(m_i64 pid, m_u64 timeout) {
    if (pid <= 0 || pid > INT32_MAX) return -ECHILD;
    int status;
    pid_t got;
    if (timeout == UINT64_MAX) {
        do { got = waitpid((pid_t)pid, &status, 0); } while (got < 0 && errno == EINTR);
        return got < 0 ? -errno : tool_status(status);
    }
    uint64_t start = tool_clock();
    for (long pause = 200000;; pause = pause < 10000000 ? pause * 2 : 20000000) {
        do { got = waitpid((pid_t)pid, &status, WNOHANG); } while (got < 0 && errno == EINTR);
        if (got < 0) return -errno;
        if (got) return tool_status(status);
        if (tool_clock() - start >= timeout) return -60000;
        struct timespec nap = {0, pause};
        nanosleep(&nap, NULL);
    }
}

m_i64 HOST_STOP(m_i64 pid) {
    if (pid <= 0 || pid > INT32_MAX) return -ECHILD;
    // An uncollected child keeps its number, so this cannot reach a stranger.
    int status;
    pid_t got = waitpid((pid_t)pid, &status, WNOHANG);
    if (got < 0) return -errno;
    if (got) return tool_status(status);
    if (kill((pid_t)pid, SIGKILL)) return -errno;
    return HOST_WAIT(pid, UINT64_MAX);
}

m_i64 HOST_REWIND(m_i64 h) {
    int i = handle_slot(h);
    if (!i || !streams[i]) return -EBADF;
    if (stream_mode[i] != 2) return -EINVAL;
    return lseek(fileno(streams[i]), 0, SEEK_SET) < 0 ? -errno : 0;
}

m_i64 HOST_RENAME(m_slice src, m_slice dst, m_bool fresh) {
    char a[4096], b[4096];
    int rc = tool_path(a, src);
    if (rc || (rc = tool_path(b, dst))) return rc;
    if (!fresh) return rename(a, b) ? -errno : 0;
#if defined(__APPLE__)
    return renamex_np(a, b, RENAME_EXCL) ? -errno : 0;
#elif defined(__linux__)
    return syscall(SYS_renameat2, AT_FDCWD, a, AT_FDCWD, b, RENAME_NOREPLACE) ? -errno : 0;
#else
    return -ENOSYS;
#endif
}

m_i64 HOST_RMDIR(m_slice path) {
    char name[4096];
    int rc = tool_path(name, path);
    return rc ? rc : rmdir(name) ? -errno : 0;
}

m_i64 HOST_MKDIR(m_slice path, m_u32 mode) {
    char name[4096];
    int rc = tool_path(name, path);
    return rc ? rc : mkdir(name, (mode_t)(mode & 0777)) ? -errno : 0;
}

m_i64 HOST_EXIT(m_i32 status) {
    if (fflush(NULL) && !status) status = 1;
    exit((int)status);
}

static m_i64 take_lock(m_slice path, int kind) {
    char name[4096];
    int rc = tool_path(name, path);
    if (rc) return rc;
    int i = reserve_handle();
    if (!i) return -EMFILE;
    int fd = open(name, O_RDONLY | O_NONBLOCK | O_CLOEXEC);
    int bad = fd < 0;
    while (!bad && flock(fd, kind))
        if (errno != EINTR) bad = 1;
    FILE *file = bad ? NULL : fdopen(fd, "rb");
    if (!file) {
        int error = errno;
        if (fd >= 0) close(fd);
        slot_state[i] = SLOT_FREE;
        return -error;
    }
    streams[i] = file;
    stream_mode[i] = 0;
    return publish_handle(i);
}

m_i64 HOST_LOCK(m_slice path, m_bool wait) { return take_lock(path, LOCK_EX | (wait ? 0 : LOCK_NB)); }

m_i64 HOST_SHARE(m_slice path, m_bool wait) { return take_lock(path, LOCK_SH | (wait ? 0 : LOCK_NB)); }

m_i64 HOST_CREATE(m_slice path, m_u32 mode) {
    char name[4096];
    int rc = tool_path(name, path);
    if (rc) return rc;
    int i = reserve_handle();
    if (!i) return -EMFILE;
    int fd = open(name, O_CREAT | O_WRONLY | O_EXCL | O_NOFOLLOW | O_CLOEXEC, (mode_t)(mode & 0777));
    FILE *file = fd < 0 ? NULL : fdopen(fd, "wb");
    if (!file) {
        int error = errno;
        if (fd >= 0) { close(fd); unlink(name); }
        slot_state[i] = SLOT_FREE;
        return -error;
    }
    streams[i] = file;
    stream_mode[i] = 1;
    return publish_handle(i);
}

m_i64 HOST_CHMOD(m_i64 h, m_u32 mode) {
    int i = handle_slot(h);
    if (!i || !streams[i]) return -EBADF;
    return fchmod(fileno(streams[i]), (mode_t)(mode & 0777)) ? -errno : 0;
}

m_i64 HOST_SYMLINK(m_slice target, m_slice path) {
    char a[4096], b[4096];
    int rc = tool_path(a, target);
    if (rc || (rc = tool_path(b, path))) return rc;
    return symlink(a, b) ? -errno : 0;
}

static m_i64 tool_copy(m_bytes out, const char *text, size_t n) {
    if (n > out.len) return -ENOBUFS;
    if (n) memcpy(out.data, text, n);
    return (m_i64)n;
}

m_i64 HOST_READLINK(m_slice path, m_bytes out) {
    char name[4096], text[4096];
    int rc = tool_path(name, path);
    if (rc) return rc;
    ssize_t n = readlink(name, text, sizeof text);
    if (n < 0) return -errno;
    return n == (ssize_t)sizeof text ? -ENAMETOOLONG : tool_copy(out, text, (size_t)n);
}

m_i64 HOST_REALPATH(m_slice path, m_bytes out) {
    char name[4096];
    int rc = tool_path(name, path);
    if (rc) return rc;
    char *text = realpath(name, NULL);
    if (!text) return -errno;
    m_i64 n = tool_copy(out, text, strlen(text));
    free(text);
    return n;
}

static m_i64 stat_words(const struct stat *st, m_bytes out) {
    if (out.len < 80) return -ENOBUFS;
#if defined(__APPLE__)
    struct timespec m = st->st_mtimespec, c = st->st_ctimespec;
#else
    struct timespec m = st->st_mtim, c = st->st_ctim;
#endif
    uint64_t words[10] = {st->st_mode, st->st_uid, st->st_gid, (uint64_t)st->st_dev, st->st_ino, st->st_nlink,
        (uint64_t)st->st_size, (uint64_t)m.tv_sec, (uint64_t)m.tv_nsec, (uint64_t)c.tv_sec};
    for (int i = 0; i < 80; i++) out.data[i] = (m_u8)(words[i / 8] >> (i % 8 * 8));
    return 80;
}

m_i64 HOST_STAT(m_slice path, m_bool follow, m_bytes out) {
    char name[4096];
    struct stat st;
    int rc = tool_path(name, path);
    if (rc) return rc;
    if (follow ? stat(name, &st) : lstat(name, &st)) return -errno;
    return stat_words(&st, out);
}

// Give an open descriptor a handle, or close it.
static m_i64 keep_descriptor(int i, int fd, int writes) {
    FILE *file = fdopen(fd, writes ? "wb" : "rb");
    if (!file) {
        int error = errno;
        close(fd);
        slot_state[i] = SLOT_FREE;
        return -error;
    }
    streams[i] = file;
    stream_mode[i] = (m_u8)writes;
    return publish_handle(i);
}

// The descriptor of a parent directory and one checked component.
static int inside(m_i64 parent, m_slice text, char name[4096]) {
    int i = handle_slot(parent);
    if (!i || !streams[i]) return -EBADF;
    int rc = tool_path(name, text);
    if (rc) return rc;
    if (!*name || strchr(name, '/') || !strcmp(name, ".") || !strcmp(name, "..")) return -EINVAL;
    return fileno(streams[i]);
}

m_i64 HOST_FOLDER(m_i64 parent, m_slice path, m_bool create) {
    char name[4096];
    int flags = O_RDONLY | O_DIRECTORY | O_CLOEXEC, dir = AT_FDCWD;
    if (parent == -1) {
        int rc = tool_path(name, path);
        if (rc) return rc;
    } else {
        if ((dir = inside(parent, path, name)) < 0) return dir;
        flags |= O_NOFOLLOW;
    }
    int i = reserve_handle();
    if (!i) return -EMFILE;
    int fd = openat(dir, name, flags);
    if (fd < 0 && errno == ENOENT && create && (!mkdirat(dir, name, 0777) || errno == EEXIST)) fd = openat(dir, name, flags);
    if (fd >= 0) return keep_descriptor(i, fd, 0);
    int error = errno;
    slot_state[i] = SLOT_FREE;
    return -error;
}

m_i64 HOST_OPEN_IN(m_i64 parent, m_slice text, m_u32 how, m_u32 mode) {
    char name[4096];
    int dir = inside(parent, text, name);
    if (dir < 0) return dir;
    if (how > 2) return -EINVAL;
    int i = reserve_handle();
    if (!i) return -EMFILE;
    int flags = (how ? O_WRONLY : O_RDONLY) | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC | O_NOCTTY;
    int fd = openat(dir, name, how == 1 ? flags | O_CREAT | O_EXCL : how ? flags | O_CREAT : flags, (mode_t)(mode & 0777));
    // Of two programs that create a lock at once, macOS can refuse one.
    if (fd < 0 && how == 2 && errno == ENOENT) fd = openat(dir, name, flags);
    struct stat st;
    int error = fd < 0 || fstat(fd, &st) ? errno : S_ISREG(st.st_mode) && (how != 2 || st.st_nlink == 1) ? 0 : EINVAL;
    while (!error && how == 2 && flock(fd, LOCK_EX))
        if (errno != EINTR) error = errno;
    if (!error) return keep_descriptor(i, fd, how != 0);
    if (fd >= 0) close(fd);
    slot_state[i] = SLOT_FREE;
    return -error;
}

m_i64 HOST_RENAME_IN(m_i64 parent, m_slice src, m_slice dst) {
    char a[4096], b[4096];
    int dir = inside(parent, src, a);
    if (dir < 0 || (dir = inside(parent, dst, b)) < 0) return dir;
    return renameat(dir, a, dir, b) ? -errno : 0;
}

m_i64 HOST_UNLINK_IN(m_i64 parent, m_slice text) {
    char name[4096];
    int dir = inside(parent, text, name);
    return dir < 0 ? dir : unlinkat(dir, name, 0) ? -errno : 0;
}

m_i64 HOST_STAT_IN(m_i64 parent, m_slice text, m_bytes out) {
    char name[4096];
    struct stat st;
    int dir = inside(parent, text, name);
    if (dir < 0) return dir;
    return fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW) ? -errno : stat_words(&st, out);
}

m_i64 HOST_MKDIR_IN(m_i64 parent, m_slice text, m_u32 mode) {
    char name[4096];
    int dir = inside(parent, text, name);
    return dir < 0 ? dir : mkdirat(dir, name, (mode_t)(mode & 0777)) ? -errno : 0;
}

m_i64 HOST_RMDIR_IN(m_i64 parent, m_slice text) {
    char name[4096];
    int dir = inside(parent, text, name);
    return dir < 0 ? dir : unlinkat(dir, name, AT_REMOVEDIR) ? -errno : 0;
}

m_i64 HOST_MOVE_IN(m_i64 from, m_slice src, m_i64 to, m_slice dst) {
    char a[4096], b[4096];
    int old = inside(from, src, a), new = inside(to, dst, b);
    return old < 0 ? old : new < 0 ? new : renameat(old, a, new, b) ? -errno : 0;
}

m_i64 HOST_LINK_IN(m_i64 from, m_slice src, m_i64 to, m_slice dst) {
    char a[4096], b[4096];
    int old = inside(from, src, a), new = inside(to, dst, b);
    return old < 0 ? old : new < 0 ? new : linkat(old, a, new, b, 0) ? -errno : 0;
}

static m_i64 hold_open(m_i64 h, int kind) {
    int i = handle_slot(h);
    if (!i || !streams[i]) return -EBADF;
    while (flock(fileno(streams[i]), kind))
        if (errno != EINTR) return -errno;
    return 0;
}

m_i64 HOST_HOLD(m_i64 h, m_bool wait) { return hold_open(h, LOCK_EX | (wait ? 0 : LOCK_NB)); }

m_i64 HOST_HOLD_SHARED(m_i64 h, m_bool wait) { return hold_open(h, LOCK_SH | (wait ? 0 : LOCK_NB)); }

m_i64 HOST_CWD(m_bytes out) {
    char text[4096];
    return getcwd(text, sizeof text) ? tool_copy(out, text, strlen(text)) : -errno;
}

m_i64 HOST_PROGRAM(m_bytes out) {
    char name[4096];
#if defined(__APPLE__)
    uint32_t size = sizeof name;
    if (_NSGetExecutablePath(name, &size)) return -ENAMETOOLONG;
#elif defined(__linux__)
    ssize_t size = readlink("/proc/self/exe", name, sizeof name);
    if (size < 0) return -errno;
    if ((size_t)size == sizeof name) return -ENAMETOOLONG;
    name[size] = 0;
#else
    return -ENOSYS;
#endif
    char *text = realpath(name, NULL);
    if (!text) return -errno;
    m_i64 n = tool_copy(out, text, strlen(text));
    free(text);
    return n;
}

m_i64 HOST_ENV(m_slice name, m_bytes out) {
    char key[4096];
    int rc = tool_path(key, name);
    const char *value = rc ? NULL : getenv(key);
    return rc ? rc : value ? tool_copy(out, value, strlen(value)) : -ENOENT;
}

m_i64 HOST_PROCESS_ID(void) { return getpid(); }

m_i64 HOST_SYSTEM(m_u32 field, m_bytes out) {
    struct utsname u;
    if (uname(&u) < 0) return -errno;
    const char *text = field == 0 ? u.sysname : field == 1 ? u.release : field == 2 ? u.machine : NULL;
    return text ? tool_copy(out, text, strlen(text)) : -EINVAL;
}

m_i64 HOST_PROCESSORS(void) {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return n < 1 ? 1 : n;
}

m_i64 HOST_TERMINAL(m_u32 stream) { return stream < 3 && isatty((int)stream) ? 1 : 0; }

// build-tool.sh --embed names a list of byte values here.
#ifdef HOST_EMBEDDED_FILE
static const unsigned char embedded_file[] = {
#include HOST_EMBEDDED_FILE
};
#endif

m_i64 HOST_EMBEDDED(m_u64 at, m_bytes out) {
#ifdef HOST_EMBEDDED_FILE
    if (at > sizeof embedded_file) return -EINVAL;
    size_t rest = sizeof embedded_file - (size_t)at;
    size_t count = rest < out.len ? rest : (size_t)out.len;
    if (count) memcpy(out.data, embedded_file + at, count);
    return (m_i64)count;
#else
    (void)at, (void)out;
    return -ENOENT;
#endif
}

m_i64 HOST_MESSAGE(m_i64 code, m_bytes out) {
    if (code >= 0 || code < -4095) return -EINVAL;
    const char *text = strerror((int)-code);
    return tool_copy(out, text, strlen(text));
}
#endif
