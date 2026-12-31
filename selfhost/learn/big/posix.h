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
