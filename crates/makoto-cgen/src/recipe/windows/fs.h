/* Regular files use overlapped transfers with one request per slot.
 * Do not follow a final reparse point.
 * A protected DACL grants the calling user alone access to new objects. */
typedef struct { DWORD size; void *descriptor; int inherit; } security_attributes;
typedef struct { uint8_t revision, reserved; uint16_t size, count, pad; } acl;
typedef struct {
    DWORD attributes, times[6], volume, size_hi, size_lo, links, index_hi, index_lo;
} file_info;
typedef struct { uint64_t created, accessed, modified, changed; DWORD attributes; } basic_info;
typedef struct {
    uintptr_t internal, high;
    DWORD offset, offset_high;
    HANDLE event;
} file_overlapped;
typedef struct { uint16_t size, cap; const WCHAR *data; } nt_name;
typedef struct {
    DWORD size;
    HANDLE root;
    nt_name *name;
    DWORD flags;
    void *security, *quality;
} nt_attributes;
typedef struct { void *status; uintptr_t info; } nt_io;
WIN long NtOpenFile(HANDLE *, DWORD, nt_attributes *, nt_io *, DWORD, DWORD);
WIN DWORD RtlNtStatusToDosError(long);
WIN DWORD GetFullPathNameW(const WCHAR *, DWORD, WCHAR *, WCHAR **);
WIN unsigned GetDriveTypeW(const WCHAR *);
WIN HANDLE GetCurrentProcess(void);
WIN int OpenProcessToken(HANDLE, DWORD, HANDLE *);
WIN int GetTokenInformation(HANDLE, int, void *, DWORD, DWORD *);
WIN int InitializeSecurityDescriptor(void *, DWORD);
WIN int SetSecurityDescriptorOwner(void *, void *, int);
WIN int SetSecurityDescriptorDacl(void *, int, void *, int);
WIN int SetSecurityDescriptorControl(void *, uint16_t, uint16_t);
WIN int InitializeAcl(void *, DWORD, DWORD);
WIN int AddAccessAllowedAce(void *, DWORD, DWORD, void *);
WIN DWORD GetSecurityInfo(HANDLE, int, DWORD, void **, void **, acl **, void **, void **);
WIN int EqualSid(void *, void *);
WIN int GetAce(acl *, DWORD, void **);
WIN HANDLE CreateFileW(const WCHAR *, DWORD, DWORD, security_attributes *, DWORD, DWORD, HANDLE);
WIN int ReadFile(HANDLE, void *, DWORD, DWORD *, void *);
WIN int WriteFile(HANDLE, const void *, DWORD, DWORD *, void *);
WIN int CancelIoEx(HANDLE, file_overlapped *);
WIN int GetOverlappedResult(HANDLE, file_overlapped *, DWORD *, int);
WIN int FlushFileBuffers(HANDLE);
WIN int GetFileInformationByHandle(HANDLE, file_info *);
WIN int GetFileInformationByHandleEx(HANDLE, int, void *, DWORD);
WIN DWORD GetFileType(HANDLE);
WIN int CreateDirectoryW(const WCHAR *, security_attributes *);
WIN int DeleteFileW(const WCHAR *);
WIN int CreateHardLinkW(const WCHAR *, const WCHAR *, security_attributes *);
WIN DWORD GetTempPathW(DWORD, WCHAR *);

typedef struct {
    security_attributes sa;
    void *user[16], *descriptor[8], *permissions[16];
} private_access;

static bool private_attributes(private_access *a) {
    HANDLE token;
    if (!OpenProcessToken(GetCurrentProcess(), 8, &token)) return false;
    DWORD bytes;
    int ok = GetTokenInformation(token, 1, a->user, sizeof a->user, &bytes);
    CloseHandle(token);
    a->sa = (security_attributes){sizeof a->sa, a->descriptor, 0};
    return ok && InitializeSecurityDescriptor(a->descriptor, 1)
        && SetSecurityDescriptorOwner(a->descriptor, a->user[0], 0)
        && InitializeAcl(a->permissions, sizeof a->permissions, 2)
        && AddAccessAllowedAce(a->permissions, 2, 0x1f01ff, a->user[0])
        && SetSecurityDescriptorDacl(a->descriptor, 1, a->permissions, 0)
        && SetSecurityDescriptorControl(a->descriptor, 0x1000, 0x1000);
}
// Mode 4 fails closed on an absent DACL or an unrecognized ACE type.
static bool private_file(HANDLE h, void *user) {
    void *owner, *descriptor;
    acl *list;
    if (GetSecurityInfo(h, 1, 5, &owner, NULL, &list, NULL, &descriptor)) return false;
    bool ok = owner && EqualSid(owner, user) && list;
    for (DWORD i = 0; ok && i < list->count; ++i) {
        void *ace;
        if (!GetAce(list, i, &ace)) { ok = false; break; }
        uint8_t *bytes = ace;
        if (bytes[0] == 1) continue;  // denied access
        if (bytes[0] != 0 || !EqualSid(bytes + 8, user)) ok = false;
    }
    LocalFree(descriptor);
    return ok;
}
static int64_t file_status(DWORD error) {
    switch (error) {
        case 2: case 3: return -2;
        case 5: return -13;
        case 19: return -30; // ERROR_WRITE_PROTECT
        case 32: case 33: return -16;
        case 80: case 183: return -17;
        case 112: return -28;
        case 995: return -125; // ERROR_OPERATION_ABORTED
        default: return -5;
    }
}
static int64_t file_error(void) { return file_status(GetLastError()); }
static WCHAR *path_arg(const uint8_t *bytes, uint64_t cap, uint64_t n) {
    if (!n || n > cap || n > 32767 * 4) return NULL;
    // A service path names a file on a local drive. Reject device paths
    // (including named pipes), UNC paths and alternate data streams before
    // opening anything. Checking the returned handle alone can block on a pipe.
    if (n >= 2 && (bytes[0] == '/' || bytes[0] == '\\')
               && (bytes[1] == '/' || bytes[1] == '\\')) return NULL;
    for (uint64_t i = 0; i < n; i++) {
        if (!bytes[i]) return NULL;
        if (bytes[i] == ':' && (i != 1 || (bytes[0] | 32) < 'a' || (bytes[0] | 32) > 'z')) return NULL;
    }
    int len = MultiByteToWideChar(65001, 8, (const char *)bytes, (int)n, NULL, 0);
    if (len <= 0 || len >= 32767) return NULL;
    WCHAR *path = calloc((size_t)len + 1, sizeof *path);
    if (path && MultiByteToWideChar(65001, 8, (const char *)bytes, (int)n, path, len) != len) {
        free(path);
        return NULL;
    }
    return path;
}
static int64_t open_path(const WCHAR *path, uint8_t mode, bool temporary) {
    const DWORD read = 0x80000000, write = 0x40000000;
    bool create = mode == 1 || mode == 3 || mode == 5;
    private_access access;
    if ((create || mode == 4) && !private_attributes(&access)) return -13;
    // FlushFileBuffers requires GENERIC_WRITE, including on directories.
    // Preserve read-only enumeration when Windows denies the extra access.
    DWORD rights = mode == 1 ? write : create || mode == 2 ? read | write : read;
    DWORD disposition = mode == 3 ? 4 : create ? 1 : 3;
    DWORD flags = 0x00200000; // FILE_FLAG_OPEN_REPARSE_POINT
    if (mode == 2) flags |= 0x02000000; // FILE_FLAG_BACKUP_SEMANTICS
    if (mode != 2 && mode != 3) flags |= 0x40000000; // FILE_FLAG_OVERLAPPED
    // Preserve arbitrary byte windows. NTFS requests write-through for new
    // persistent files without imposing FILE_FLAG_NO_BUFFERING alignment.
    if (!temporary && (mode == 1 || mode == 5)) flags |= 0x80000000;
    if (temporary) flags |= 0x04000000; // FILE_FLAG_DELETE_ON_CLOSE
    if (cancelled()) return -125;
    HANDLE h = CreateFileW(path, rights, mode == 3 || temporary ? 0 : 7,
                           create ? &access.sa : NULL, disposition, flags, NULL);
    if (h == (HANDLE)-1 && mode == 2) {
        int64_t error = file_error();
        if (error != -13 && error != -16 && error != -30) return error;
        if (cancelled()) return -125;
        h = CreateFileW(path, read, 7, NULL, disposition, flags, NULL);
    }
    if (h == (HANDLE)-1) return file_error();
    file_info info;
    if (GetFileType(h) != 1) { CloseHandle(h); return -22; }
    if (!GetFileInformationByHandle(h, &info)) {
        int64_t error = file_error();
        CloseHandle(h);
        return error;
    }
    if ((info.attributes & 0x400) || ((info.attributes & 16) != 0) != (mode == 2)) {
        CloseHandle(h);
        return -22;
    }
    if (mode == 4 && !private_file(h, access.user[0])) { CloseHandle(h); return -13; }
    return save_handle((uintptr_t)h, mode == 2 ? DIRECTORY : mode == 3 ? LOCKFILE : REGULAR);
}
// D-206. Resolve the drive root once, then give NT exactly one component
// relative to the preceding open directory. Never reopen a checked prefix
// by its name. Even a rename between calls cannot substitute a junction.
static int64_t open_no_links(const WCHAR *path, uint8_t mode) {
    WCHAR root[] = {'C', ':', '\\', 0};
    bool drive = path[1] == ':';
    if (drive) { root[0] = path[0]; path += 2; } // path_arg checked the drive letter
    WCHAR sep = *path++;
    if (sep != '/' && sep != '\\') return -22;
    // Check the entire spelling before looking up even the first component.
    for (const WCHAR *start = path, *p = path; *start; ++p) {
        if (*p && *p != sep) {
            if (*p == '/' || *p == '\\' || *p == ':' || *p == '?' || *p == '*') return -22;
            continue;
        }
        if (p == start || p[-1] == '.' || p[-1] == ' ') return -22;
        if (!*p) break;
        start = p + 1;
        if (!*start) return -22;
    }
    if (!drive && (GetFullPathNameW(L"\\", 4, root, NULL) != 3 || root[1] != ':')) return -22;
    unsigned type = GetDriveTypeW(root);
    if (type != 2 && type != 3 && type != 6) return -22; // local removable, fixed or RAM disk
    if (!*path) return mode == 7 ? open_path(root, 2, false) : -22;
    const DWORD traverse = 0xa0; // FILE_TRAVERSE | FILE_READ_ATTRIBUTES
    const DWORD read_data = 0x100081; // SYNCHRONIZE | FILE_READ_ATTRIBUTES | FILE_READ_DATA
    const DWORD write_dir = 0x40000000; // GENERIC_WRITE for FlushFileBuffers
    if (cancelled()) return -125;
    HANDLE parent = CreateFileW(root, traverse, 7, NULL, 3, 0x02200000, NULL);
    if (parent == (HANDLE)-1) return file_error();
    for (;;) {
        file_info info;
        int64_t error = 0;
        if (cancelled()) error = -125;
        else if (GetFileType(parent) != 1) error = -22;
        else if (!GetFileInformationByHandle(parent, &info)) error = file_error();
        else if (info.attributes & 0x400) error = -40; // ELOOP, including junctions
        else if (*path || mode == 7) {
            if (!(info.attributes & 16)) error = -20; // ENOTDIR
        } else if (info.attributes & 16) error = -22;
        if (error) { CloseHandle(parent); return error; }
        if (!*path) return save_handle((uintptr_t)parent, mode == 7 ? DIRECTORY : REGULAR);

        const WCHAR *end = path;
        while (*end && *end != sep) ++end;
        uint16_t bytes = (uint16_t)((end - path) * sizeof(WCHAR));
        nt_name component = {bytes, bytes, path};
        nt_attributes attrs = {sizeof attrs, parent, &component, 0x1040, NULL, NULL};
        // OBJ_DONT_REPARSE plus FILE_OPEN_REPARSE_POINT. Intermediate
        // directories are synchronous. Regular files use overlapped I/O.
        DWORD options = 0x00200000;
        if (*end || mode == 7) options |= 0x20;
        nt_io result;
        HANDLE next;
        DWORD rights = *end ? traverse | 0x100000 : read_data;
        bool flushable = !*end && mode == 7;
        long status = NtOpenFile(&next, flushable ? rights | write_dir : rights, &attrs, &result, 7, options);
        // As for mode 2, preserve enumeration if write access is refused.
        // Retry the same component with the same parent and reparse checks.
        if (status && flushable && !cancelled()) {
            int64_t why = file_status(RtlNtStatusToDosError(status));
            if (why == -13 || why == -16 || why == -30)
                status = NtOpenFile(&next, rights, &attrs, &result, 7, options);
        }
        CloseHandle(parent);
        if (status == (long)0xc000050b) return -40; // STATUS_REPARSE_POINT_ENCOUNTERED
        if (status != 0) return file_status(RtlNtStatusToDosError(status));
        parent = next;
        path = *end ? end + 1 : end;
    }
}

int64_t mk_os_open(const uint8_t *p, uint64_t cap, uint64_t n, uint8_t mode) {
    if (mode > 7) return -22;

    if (cancelled()) return -125;
    WCHAR *path = path_arg(p, cap, n);
    if (!path) return -22;
    leave_worker();
    int64_t result = !begin_disk() ? -125 : mode >= 6 ? open_no_links(path, mode) : open_path(path, mode, false);
    end_disk();
    enter_worker();
    free(path);
    return result;
}
int64_t mk_os_tempfile(void) {
    if (cancelled()) return -125;
    WCHAR name[512];
    DWORD n = GetTempPathW(480, name);
    if (!n || n >= 480) return -5;
    uint8_t bytes[16];
    if (mk_os_random(bytes, 16, 16)) return -5;
    for (unsigned i = 0; i < 16; i++) {
        name[n++] = "0123456789abcdef"[bytes[i] >> 4];
        name[n++] = "0123456789abcdef"[bytes[i] & 15];
    }
    name[n] = 0;
    leave_worker();
    int64_t result = begin_disk() ? open_path(name, 5, true) : -125;
    end_disk();
    enter_worker();
    return result;
}
int64_t mk_os_mkdir(const uint8_t *p, uint64_t cap, uint64_t n) {
    if (cancelled()) return -125;
    WCHAR *path = path_arg(p, cap, n);
    if (!path) return -22;
    private_access access;
    leave_worker();
    int64_t result = !begin_disk() ? -125 : !private_attributes(&access) ? -13 :
                     cancelled() ? -125 :
                     CreateDirectoryW(path, &access.sa) ? 0 : file_error();
    end_disk();
    enter_worker();
    free(path);
    return result;
}
int64_t mk_os_unlink(const uint8_t *p, uint64_t cap, uint64_t n) {
    if (cancelled()) return -125;
    WCHAR *path = path_arg(p, cap, n);
    if (!path) return -22;
    leave_worker();
    int64_t result = !begin_disk() ? -125 : DeleteFileW(path) ? 0 : file_error();
    end_disk();
    enter_worker();
    free(path);
    return result;
}
int64_t mk_os_link(const uint8_t *p, uint64_t pc, uint64_t pn,
                   const uint8_t *q, uint64_t qc, uint64_t qn) {
    if (cancelled()) return -125;
    WCHAR *from = path_arg(p, pc, pn), *to = path_arg(q, qc, qn);
    leave_worker();
    int64_t result = !begin_disk() ? -125 : !from || !to ? -22 :
                     CreateHardLinkW(to, from, NULL) ? 0 : file_error();
    end_disk();
    enter_worker();
    free(from);
    free(to);
    return result;
}

static int64_t release_io(slot *s, int64_t result) {
    mk_rt_unlock(&s->io_lock);
    release(s);
    enter_worker();
    return result;
}
static int64_t end_io(slot *s, int64_t result) {
    end_disk();
    return release_io(s, result);
}
static int64_t begin_io(int64_t id, unsigned kind, slot **out) {
    slot *s = acquire(id, kind);
    if (!s) return -9;
    if (__atomic_exchange_n(&s->io_lock.word, 1, __ATOMIC_ACQUIRE)) { release(s); return -16; }
    *out = s;
    leave_worker();
    return begin_disk() ? 0 : end_io(s, -125);
}
// An event set just before submission stays set. Unlike a single call to
// CancelSynchronousIo, this wait covers the gap between checking the task
// and Windows accepting the request. Only the issuing task owns the event.
static int64_t finish_transfer(HANDLE h, file_overlapped *op, DWORD error, bool reading) {
    if (error == 997) { // ERROR_IO_PENDING
        task *t = current();
        if (t) {
            HANDLE events[] = {op->event, t->cancel};
            if (WaitForMultipleObjects(2, events, 0, UINT32_MAX) != 0)
                (void)CancelIoEx(h, op);
        }
        // The cancellation request may lose to a successful transfer.
        // Always drain before dropping the slot, stack record or buffer.
        if (WaitForSingleObject(op->event, UINT32_MAX) != 0) exit(1);
        error = 0;
    }
    if (!error) {
        DWORD done;
        if (GetOverlappedResult(h, op, &done, 0)) return done;
        error = GetLastError();
        if (error == 996) exit(1); // ERROR_IO_INCOMPLETE violates event completion
    }
    if (reading && error == 38) return 0; // ERROR_HANDLE_EOF
    return file_status(error);
}
static int64_t file_transfer(int64_t id, uint8_t *out, const uint8_t *in,
                             uint64_t cap, uint64_t start, uint64_t n, int64_t pos) {
    if (start > cap || n > cap - start) return -22;
    if (cancelled()) return -125;
    slot *s;
    int64_t err = begin_io(id, REGULAR, &s);
    if (err || !n) return err ? err : end_io(s, 0);
    HANDLE h = (HANDLE)s->raw;
    DWORD amount = n > INT_MAX ? INT_MAX : (DWORD)n;
    uint64_t offset = pos < 0 ? s->cursor : (uint64_t)pos;
    if (offset > INT64_MAX - (uint64_t)amount) return end_io(s, -22);
    file_overlapped op = {0, 0, (DWORD)offset, (DWORD)(offset >> 32),
                          CreateEventW(NULL, 1, 0, NULL)};
    if (!op.event) return end_io(s, file_error());
    if (cancelled()) {
        CloseHandle(op.event);
        return end_io(s, -125);
    }
    int success = in ? WriteFile(h, in + start, amount, NULL, &op)
                     : ReadFile(h, out + start, amount, NULL, &op);
    DWORD error = success ? 0 : GetLastError();
    // End synchronous cancellation coverage as soon as submission returns.
    end_disk();
    int64_t result = finish_transfer(h, &op, error, !in);
    CloseHandle(op.event);
    if (result > amount) exit(1);
    if (pos < 0 && result > 0) s->cursor += (uint64_t)result;
    return release_io(s, result);
}
int64_t mk_os_read(int64_t id, uint8_t *p, uint64_t cap, uint64_t at, uint64_t n) {
    return file_transfer(id, p, NULL, cap, at, n, -1);
}
int64_t mk_os_read_at(int64_t id, uint8_t *p, uint64_t cap, uint64_t at, uint64_t n, uint64_t pos) {
    if (pos > INT64_MAX || n > INT64_MAX - pos) return -22;
    return file_transfer(id, p, NULL, cap, at, n, (int64_t)pos);
}
int64_t mk_os_write(int64_t id, const uint8_t *p, uint64_t cap, uint64_t at, uint64_t n) {
    return file_transfer(id, NULL, p, cap, at, n, -1);
}
int64_t mk_os_sync(int64_t id) {
    if (cancelled()) return -125;
    slot *s;
    int64_t err = begin_io(id, REGULAR | DIRECTORY, &s);
    if (err) return err;
    if (cancelled()) return end_io(s, -125);
    return end_io(s, FlushFileBuffers((HANDLE)s->raw) ? 0 : file_error());
}
static void stamp(uint64_t ticks, uint64_t *words) {
    words[0] = ticks / 10000000 - UNIX_EPOCH_TICKS / 10000000;
    words[1] = (ticks % 10000000) * 100;
}
int64_t mk_os_file_snapshot(int64_t id, uint8_t *out, uint64_t cap) {
    if (cap < 64) return -105;
    if (cancelled()) return -125;
    slot *s;
    int64_t err = begin_io(id, REGULAR, &s);
    if (err) return err;
    file_info info;
    basic_info times;
    HANDLE h = (HANDLE)s->raw;
    if (!GetFileInformationByHandle(h, &info) ||
        !GetFileInformationByHandleEx(h, 0, &times, sizeof times)) return end_io(s, file_error());
    uint64_t words[8] = {info.volume, ((uint64_t)info.index_hi << 32) | info.index_lo, info.links,
                         ((uint64_t)info.size_hi << 32) | info.size_lo};
    stamp(times.modified, words + 4);
    stamp(times.changed, words + 6);
    memcpy(out, words, 64);
    return end_io(s, 64);
}
// POSIX mode bits and numeric owners do not describe a Windows security descriptor
// (D-206). Nothing is written.
int64_t mk_os_file_stat(int64_t id, uint8_t *out, uint64_t cap) {
    (void)id;
    (void)out;
    (void)cap;
    return -95; // ENOTSUP
}

// D-214: the path form of os_file_stat, refused for the same reason. Nothing is written.
int64_t mk_os_path_stat(const uint8_t *path, uint64_t cap, uint64_t n, uint8_t *out, uint64_t out_cap) {
    (void)path;
    (void)cap;
    (void)n;
    (void)out;
    (void)out_cap;
    return -95; // ENOTSUP
}

// FileFullDirectoryInfo returns several records per call. Keep the unread
// records on this handle even when a caller supplied a short output slice.
typedef struct { DWORD offset; bool pending; uint64_t data[1024]; } directory_batch;
typedef struct {
    DWORD next, index;
    uint64_t times[4], size, allocation;
    DWORD attributes, name_bytes, ea_size;
    WCHAR name[];
} directory_record;
_Static_assert(offsetof(directory_record, name) == 68, "FILE_FULL_DIR_INFO layout");

int64_t mk_os_dir_next(int64_t id, uint8_t *out, uint64_t cap) {
    if (cancelled()) return -125;
    slot *s;
    int64_t err = begin_io(id, DIRECTORY, &s);
    if (err) return err;
    if (!s->directory) s->directory = calloc(1, sizeof(directory_batch));
    directory_batch *batch = s->directory;
    if (!batch) return end_io(s, -12);
    for (;;) {
        if (!batch->pending) {
            if (cancelled()) return end_io(s, -125);
            if (!GetFileInformationByHandleEx((HANDLE)s->raw, 14, batch->data, sizeof batch->data))
                return end_io(s, GetLastError() == 18 ? 0 : file_error());
            batch->offset = 0;
        }
        if (batch->offset > sizeof batch->data - sizeof(directory_record)) return end_io(s, -5);
        directory_record *row = (void *)((uint8_t *)batch->data + batch->offset);
        if (row->name_bytes % 2 || row->name_bytes > sizeof batch->data - batch->offset - 68 ||
            row->next % 8 || row->next > sizeof batch->data - batch->offset) return end_io(s, -5);
        batch->pending = row->next != 0;
        batch->offset += row->next;
        DWORD n = row->name_bytes / 2;
        if (n && row->name[0] == '.' && (n == 1 || (n == 2 && row->name[1] == '.'))) continue;
        char *name = utf8(row->name, (int)n);
        if (!name) return end_io(s, -22);
        size_t len = length(name);
        if (len <= cap) memcpy(out, name, len);
        free(name);
        return end_io(s, len <= cap ? (int64_t)len : -105);
    }
}
