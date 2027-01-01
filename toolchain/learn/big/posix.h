// Included after the generated runtime. Only single components may be
// resolved relative to a live Makoto directory handle.
static int checkpoint_leaf(char *out, m_slice name) {
    int rc = path_copy(out, name, name.len);
    if (rc) return rc;
    if (strchr(out, '/') || !strcmp(out, ".") || !strcmp(out, "..")) return -EINVAL;
    return 0;
}

static int checkpoint_dir(m_i64 dir, m_slice name, char *out) {
    int i = handle_slot(dir);
    if (!i || !dirs[i]) return -EBADF;
    int rc = checkpoint_leaf(out, name);
    if (rc) return rc;
    int fd = dirfd(dirs[i]);
    return fd < 0 ? -errno : fd;
}

m_i64 CHECKPOINT_STATUS(m_i64 dir, m_slice name, m_bytes data) {
    if (data.len < 64) return -ENOBUFS;
    char leaf[4096];
    int parent = checkpoint_dir(dir, name, leaf);
    if (parent < 0) return parent;
    struct stat st;
    if (fstatat(parent, leaf, &st, AT_SYMLINK_NOFOLLOW)) return -errno;
    return metadata_words(st, data, 0);
}

// Return the same kind of generation-checked stream as os_open mode 1.
m_i64 CHECKPOINT_CREATE(m_i64 dir, m_slice name, m_u64 mode) {
    char leaf[4096];
    int parent = checkpoint_dir(dir, name, leaf);
    if (parent < 0) return parent;
    int i = reserve_handle();
    if (!i) return -EMFILE;
    int flags = O_CREAT | O_WRONLY | O_EXCL | O_NOFOLLOW | O_CLOEXEC;
    int fd = openat(parent, leaf, flags, (mode_t)(mode & 0666));
    FILE *file = fd < 0 ? NULL : fdopen(fd, "wb");
    if (!file) {
        int error = errno;
        if (fd >= 0) {
            close(fd);
            unlinkat(parent, leaf, 0);
        }
        slot_state[i] = SLOT_FREE;
        return -error;
    }
    streams[i] = file;
    stream_mode[i] = 1;
    return publish_handle(i);
}

m_i64 CHECKPOINT_LINK(m_i64 dir, m_slice stage, m_slice name) {
    char src[4096], dst[4096];
    int parent = checkpoint_dir(dir, name, dst);
    if (parent < 0) return parent;
    int rc = checkpoint_leaf(src, stage);
    if (rc) return rc;
    return linkat(parent, src, parent, dst, 0) ? -errno : 0;
}

m_i64 CHECKPOINT_REPLACE(m_i64 dir, m_slice stage, m_slice name) {
    char src[4096], dst[4096];
    int parent = checkpoint_dir(dir, name, dst);
    if (parent < 0) return parent;
    int rc = checkpoint_leaf(src, stage);
    if (rc) return rc;
    return renameat(parent, src, parent, dst) ? -errno : 0;
}

m_i64 CHECKPOINT_REMOVE(m_i64 dir, m_slice name) {
    char leaf[4096];
    int parent = checkpoint_dir(dir, name, leaf);
    if (parent < 0) return parent;
    return unlinkat(parent, leaf, 0) ? -errno : 0;
}

// Only linked for guides in a single-threaded frozen search. Publish
// anonymous local endpoints as normal generation-checked Makoto streams.
#ifdef GUIDE_CHILDSTART
#include <sys/wait.h>
#ifdef M_TASK_PERMITS
#error "locked guides require a single-threaded runner"
#endif
static pid_t guide_pid;
static m_i64 guide_channel;
static zstore *guide_base;

m_i64 GUIDE_CHILDWAIT(m_i64 pid) {
    if (pid <= 0 || pid != guide_pid) return -1;
    int status;
    pid_t got;
    do { got = waitpid(guide_pid, &status, 0); } while (got < 0 && errno == EINTR);
    guide_pid = 0;
    guide_channel = 0;
    return got == pid && WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

// A failed objective can exit before Makoto reaches disconnect().
static void guide_cleanup(void) {
    if (guide_pid > 0) {
        if (guide_channel > 0) f_os_net_close(guide_channel);
        GUIDE_CHILDWAIT(guide_pid);
    }
}

m_i64 GUIDE_CHILDSTART(m_mut channel) {
    static int registered;
    if (guide_pid || (!registered && atexit(guide_cleanup))) return -1;
    registered = 1;
    int fd[2];
    if (!channel.len || !net_vacant() || fflush(NULL) ||
        socketpair(AF_UNIX, SOCK_STREAM, 0, fd)) return -1;
    if (net_setup(fd[0]) || net_setup(fd[1])) {
        close(fd[0]); close(fd[1]); return -1;
    }
    pid_t pid = fork();
    if (pid < 0) { close(fd[0]); close(fd[1]); return -1; }
    close(fd[pid ? 1 : 0]);
    if (!pid && !freopen("/dev/null", "w", stderr)) _exit(1);
    m_i64 h = net_publish(fd[pid ? 0 : 1], NET_STREAM, 0);
    if (pid) { guide_pid = pid; guide_channel = h; }
    else { guide_pid = -1; guide_base = zhead; }
    channel.data[0] = h > 0 ? (m_u64)h : 0;
    return pid;
}

m_i64 GUIDE_CHILDRESET(void) {
    if (guide_pid != -1) return -1;
    zrestore(guide_base);
    return 0;
}

m_i64 GUIDE_CHILDEXIT(m_i64 code) {
    _exit((int)code);
}
#endif
