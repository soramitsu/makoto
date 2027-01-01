// The calls of host.h for Windows, included by it after the generated
// runtime. windows/posix.h and windows/posix.c, which every program for
// Windows has, supply that runtime and what both share: paths, errors and
// the opening of files. An open file is a stream of the Universal C Runtime
// in streams[], as it is elsewhere.
//
// Results use '/' in paths. Every call returns the errno numbers of Linux.
//
// Two things differ from POSIX because Windows does not have them:
// - Permission bits. A file is 0644, or 0755 with the stream that marks an
//   executable source, and a directory is 0755. Other bits are ignored.
// - Symbolic links. None is made. Every reparse point counts as a link.
#ifdef M_TASK_PERMITS
#error "host_windows.h requires a single-threaded program"
#endif
#if defined(_WINDOWS_) && !defined(MAKOTO_WINDOWS_LAYOUT)
#error "host_windows.h declares the Windows calls itself"
#endif
#include <posix.h>

enum { WIN_KILLED = 256 + 9 };

typedef void *win_handle;
typedef wchar_t win_char;
#define WIN_BAD ((win_handle)(intptr_t)-1)
#define WIN_CALL __declspec(dllimport)

typedef struct { void *status; uintptr_t info; } win_io;
// FILE_RENAME_INFORMATION, its Ex form and FILE_LINK_INFORMATION.
typedef struct { win_dword flags; win_handle root; win_dword bytes; win_char name[]; } win_target;
typedef struct { win_dword size; void *descriptor; int inherit; } win_security;
typedef struct { win_handle process, thread; win_dword pid, tid; } win_process;
typedef struct {
    win_dword size;
    win_char *reserved, *desktop, *title;
    win_dword x, y, width, height, columns, rows, fill, flags;
    uint16_t show, extra;
    uint8_t *more;
    win_handle input, output, errors;
    void *attributes;
} win_startup;
typedef struct {
    uint16_t architecture, reserved;
    win_dword page;
    void *low, *high;
    uintptr_t mask;
    win_dword processors, type, granularity;
    uint16_t level, revision;
} win_system;
typedef struct { win_dword size, major, minor, build, platform; win_char pack[128]; } win_version;
_Static_assert(offsetof(win_target, name) == 20 && sizeof(win_startup) == 112, "Windows layout");
#ifndef MAKOTO_WINDOWS_LAYOUT  // layout_test.c wants the types alone

WIN_CALL win_long NtSetInformationFile(win_handle, win_io *, void *, win_dword, int);
WIN_CALL win_long RtlGetVersion(win_version *);
WIN_CALL win_dword GetLastError(void);
WIN_CALL int CloseHandle(win_handle);
WIN_CALL win_handle CreateFileW(const win_char *, win_dword, win_dword, win_security *, win_dword, win_dword, win_handle);
WIN_CALL int DeleteFileW(const win_char *);
WIN_CALL win_dword GetFileAttributesW(const win_char *);
WIN_CALL win_dword GetFinalPathNameByHandleW(win_handle, win_char *, win_dword, win_dword);
WIN_CALL win_dword GetFullPathNameW(const win_char *, win_dword, win_char *, win_char **);
WIN_CALL win_dword GetCurrentDirectoryW(win_dword, win_char *);
WIN_CALL win_dword GetModuleFileNameW(win_handle, win_char *, win_dword);
WIN_CALL int SetFilePointerEx(win_handle, int64_t, int64_t *, win_dword);
WIN_CALL int ReadFile(win_handle, void *, win_dword, win_dword *, void *);
WIN_CALL int WriteFile(win_handle, const void *, win_dword, win_dword *, void *);
WIN_CALL int MultiByteToWideChar(unsigned, win_dword, const char *, int, win_char *, int);
WIN_CALL int WideCharToMultiByte(unsigned, win_dword, const win_char *, int, char *, int, const char *, int *);
WIN_CALL int CompareStringOrdinal(const win_char *, int, const win_char *, int, int);
WIN_CALL win_char *GetEnvironmentStringsW(void);
WIN_CALL int FreeEnvironmentStringsW(win_char *);
WIN_CALL win_dword GetEnvironmentVariableW(const win_char *, win_char *, win_dword);
WIN_CALL win_handle GetStdHandle(win_dword);
WIN_CALL int GetConsoleMode(win_handle, win_dword *);
WIN_CALL win_handle GetCurrentProcess(void);
WIN_CALL win_dword GetCurrentProcessId(void);
WIN_CALL int DuplicateHandle(win_handle, win_handle, win_handle, win_handle *, win_dword, int, win_dword);
WIN_CALL int InitializeProcThreadAttributeList(void *, win_dword, win_dword, size_t *);
WIN_CALL int UpdateProcThreadAttribute(void *, win_dword, uintptr_t, void *, size_t, void *, size_t *);
WIN_CALL void DeleteProcThreadAttributeList(void *);
WIN_CALL int CreateProcessW(const win_char *, win_char *, win_security *, win_security *, int, win_dword, void *, const win_char *, win_startup *, win_process *);
WIN_CALL win_dword WaitForSingleObject(win_handle, win_dword);
WIN_CALL int GetExitCodeProcess(win_handle, win_dword *);
WIN_CALL int TerminateProcess(win_handle, unsigned);
WIN_CALL void GetSystemInfo(win_system *);
WIN_CALL win_dword FormatMessageW(win_dword, const void *, win_dword, win_dword, win_char *, win_dword, void *);
// The Universal C Runtime, whose streams the runtime uses. <stdio.h> has
// _fileno and _fdopen there.
#ifdef MAKOTO_WINDOWS_STAND_IN
int _fileno(FILE *);
FILE *_fdopen(int, const char *);
#endif
intptr_t _get_osfhandle(int);
int _close(int);

static size_t win_length(const win_char *text) {
    size_t n = 0;
    while (text[n]) n++;
    return n;
}

static win_char *win_text(const char *text, size_t room, int *error) {
    return win_wide((const m_u8 *)text, strlen(text), room, error);
}

static m_i64 win_copy(m_bytes out, const char *text, size_t n) {
    if (n > out.len) return -ENOBUFS;
    if (n) memcpy(out.data, text, n);
    return (m_i64)n;
}

static m_i64 win_put(m_bytes out, const win_char *text, size_t n) {
    if (!n) return 0;
    int size = n > INT32_MAX ? 0 : WideCharToMultiByte(65001, 0x80, text, (int)n, NULL, 0, NULL, NULL);
    if (size <= 0) return -EINVAL;
    if ((uint64_t)size > out.len) return -ENOBUFS;
    WideCharToMultiByte(65001, 0x80, text, (int)n, (char *)out.data, size, NULL, NULL);
    return size;
}

// A path that Windows reports, in the spelling of the tools.
static m_i64 win_put_path(m_bytes out, win_char *text, size_t n) {
    static const win_char share[] = {'\\', '\\', '?', '\\', 'U', 'N', 'C', '\\'};
    if (n >= 8 && !memcmp(text, share, sizeof share)) { text += 6; n -= 6; text[0] = '\\'; }
    else if (n >= 4 && !memcmp(text, share, 4 * sizeof *share)) { text += 4; n -= 4; }
    for (size_t i = 0; i < n; i++) if (text[i] == '\\') text[i] = '/';
    return win_put(out, text, n);
}

// The handle in a slot, or NULL.
static win_handle win_slot(m_i64 h, int *slot) {
    int i = handle_slot(h);
    if (slot) *slot = i;
    if (!i || !streams[i]) return NULL;
    intptr_t raw = _get_osfhandle(_fileno(streams[i]));
    return raw == -1 || raw == -2 ? NULL : (win_handle)raw;
}

// A parent directory and one checked component.
typedef struct { win_handle dir; win_char *name; } win_inside;

static int win_in(m_i64 parent, m_slice text, win_inside *out) {
    int error;
    out->name = NULL;
    out->dir = win_slot(parent, NULL);
    if (!out->dir) return -EBADF;
    if (!text.len) return -EINVAL;
    out->name = win_wide(text.data, text.len, 0, &error);
    if (!out->name) return error;
    if (win_component(out->name, win_length(out->name))) return 0;
    free(out->name);
    out->name = NULL;
    return -EINVAL;
}

static int win_child(const win_inside *in, win_dword access, win_dword share, win_dword how, win_dword options, win_handle *out) {
    return win_at(in->dir, in->name, win_length(in->name), access, share, how, options, out);
}

// Give an open file a slot, or close it.
static m_i64 win_keep(int i, win_handle h, int writes) {
    int fd = win_descriptor(h, writes != 0);
    FILE *file = fd < 0 ? NULL : _fdopen(fd, writes ? "wb" : "rb");
    if (!file) {
        if (fd >= 0) _close(fd);
        slot_state[i] = SLOT_FREE;
        return -EMFILE;
    }
    streams[i] = file;
    stream_mode[i] = (m_u8)writes;
    return publish_handle(i);
}

static m_i64 win_drop(int i, win_handle h, int error) {
    if (h && h != WIN_BAD) CloseHandle(h);
    slot_state[i] = SLOT_FREE;
    return error;
}

// Processes.

typedef struct { win_dword pid; win_handle process; } win_child_row;
static win_child_row *win_children;
static size_t win_child_count, win_child_room;

static const char *win_field(m_slice request, uint64_t *at) {
    const char *start = (const char *)request.data + *at;
    const void *end = *at < request.len ? memchr(start, 0, (size_t)(request.len - *at)) : NULL;
    if (!end) return NULL;
    *at = (uint64_t)((const char *)end - (const char *)request.data) + 1;
    return start;
}

typedef struct { win_char *text; size_t len, cap; bool bad; } win_buffer;

static void win_add(win_buffer *b, win_char c) {
    if (b->len == b->cap) {
        size_t cap = b->cap ? b->cap * 2 : 256;
        win_char *more = realloc(b->text, cap * sizeof *more);
        if (!more) { b->bad = true; return; }
        b->text = more;
        b->cap = cap;
    }
    b->text[b->len++] = c;
}

// An argument in the quoting that the C runtime of a program undoes.
static void win_argument(win_buffer *line, const win_char *text, bool always) {
    bool quote = always || !*text;
    for (const win_char *p = text; *p; p++) if (*p == ' ' || *p == '\t') quote = true;
    if (line->len) win_add(line, ' ');
    if (quote) win_add(line, '"');
    size_t slashes = 0;
    for (const win_char *p = text; *p; p++) {
        if (*p == '\\') slashes++;
        else {
            if (*p == '"') for (size_t i = 0; i <= slashes; i++) win_add(line, '\\');
            slashes = 0;
        }
        win_add(line, *p);
    }
    if (quote) {
        while (slashes--) win_add(line, '\\');
        win_add(line, '"');
    }
}

// The length of the name in NAME=VALUE. Windows keeps the directory of each
// drive in a name that starts with '='.
static size_t win_key(const win_char *entry) {
    size_t n = 1;
    while (entry[n] && entry[n] != '=') n++;
    return n;
}

// Names do not differ by case.
static int win_order(const void *a, const void *b) {
    const win_char *x = *(win_char *const *)a, *y = *(win_char *const *)b;
    return CompareStringOrdinal(x, (int)win_key(x), y, (int)win_key(y), 1) - 2;
}

static bool win_begins(const win_char *entry, const win_char *prefix) {
    size_t n = win_length(prefix);
    return win_length(entry) >= n && CompareStringOrdinal(entry, (int)n, prefix, (int)n, 1) == 2;
}

// Later settings replace earlier ones and inherited values.
static void win_set(win_char **env, size_t *count, win_char *entry) {
    for (size_t i = 0; i < *count; i++)
        if (!win_order(&env[i], &entry)) { env[i] = entry; return; }
    env[(*count)++] = entry;
}

static bool win_is_file(const win_char *path) {
    win_dword found = GetFileAttributesW(path);
    return found != UINT32_MAX && !(found & 16);
}

// The program in one directory, with .exe if its name has no extension. A
// file without one is taken if there is no other.
static win_char *win_try(const win_char *dir, size_t n, const win_char *name) {
    size_t len = win_length(name);
    bool dot = false;
    for (size_t i = 0; i < len; i++) dot = name[i] == '.' || (dot && name[i] != '/' && name[i] != '\\');
    win_char *path = calloc(n + len + 6, sizeof *path), *whole = NULL;
    if (!path) return NULL;
    memcpy(path, dir, n * sizeof *path);
    if (n && path[n - 1] != '\\' && path[n - 1] != '/') path[n++] = '\\';
    memcpy(path + n, name, len * sizeof *path);
    if (!dot) memcpy(path + n + len, L".exe", 4 * sizeof *path);
    if (!dot && !win_is_file(path)) path[n + len] = 0;
    win_dword size = win_is_file(path) ? GetFullPathNameW(path, 0, NULL, NULL) : 0;
    if (size && (whole = calloc((size_t)size + 1, sizeof *whole))) GetFullPathNameW(path, size, whole, NULL);
    free(path);
    return whole;
}

// A name without a separator is looked up in the child's own PATH, never in
// the current directory or beside this program.
static win_char *win_find(const win_char *program, win_char **env, size_t count) {
    for (const win_char *p = program; *p; p++) if (*p == '/' || *p == '\\' || *p == ':') return win_try(L"", 0, program);
    for (size_t i = 0; i < count; i++) {
        if (!win_begins(env[i], L"PATH=")) continue;
        for (const win_char *at = env[i] + 5; *at;) {
            size_t n = 0;
            while (at[n] && at[n] != ';') n++;
            const win_char *dir = at;
            size_t len = n;
            if (len > 1 && dir[0] == '"' && dir[len - 1] == '"') { dir++; len -= 2; }
            win_char *found = len > 2 && (dir[1] == ':' || dir[0] == '\\') ? win_try(dir, len, program) : NULL;
            if (found) return found;
            at += n + (at[n] != 0);
        }
    }
    return NULL;
}

// Batch files run in a shell with quoting rules of its own.
static bool win_is_batch(const win_char *path) {
    size_t n = win_length(path);
    return n > 4 && (CompareStringOrdinal(path + n - 4, 4, L".bat", 4, 1) == 2 || CompareStringOrdinal(path + n - 4, 4, L".cmd", 4, 1) == 2);
}

// A copy of a stream that the child inherits.
static int win_stream(m_i64 h, int number, win_handle *out) {
    win_handle from;
    *out = NULL;
    if (h == 0) {
        win_security inherit = {sizeof inherit, NULL, 1};
        *out = CreateFileW(L"NUL", number ? 0x40000000 : 0x80000000, 3, &inherit, 3, 0, NULL);
        if (*out == WIN_BAD) { *out = NULL; return win_error(); }
        return 0;
    }
    if (h == -1 || h == -2) {
        from = GetStdHandle((win_dword)(-10 - (h == -2 ? 2 : number)));
        // A program without a console has no stream to pass on.
        if (!from || from == WIN_BAD) return win_stream(0, number, out);
    } else {
        int i;
        from = win_slot(h, &i);
        if (!from || stream_mode[i] == 3) return -EBADF;
        if (stream_mode[i] == 1 && fflush(streams[i])) return -EIO;
    }
    win_handle self = GetCurrentProcess();
    return DuplicateHandle(self, from, self, out, 0, 1, 2) ? 0 : win_error();
}

static m_i64 win_start(const win_char *program, win_char *line, win_char *block, const win_char *cwd, win_handle *streams3) {
    if (win_child_count == win_child_room) {
        size_t room = win_child_room ? win_child_room * 2 : 8;
        win_child_row *more = realloc(win_children, room * sizeof *more);
        if (!more) return -ENOMEM;
        win_children = more;
        win_child_room = room;
    }
    // Only these three handles reach the child, even if others are marked
    // as inheritable.
    size_t size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &size);
    void *attributes = size ? calloc(1, size) : NULL;
    if (!attributes) return -ENOMEM;
    m_i64 result;
    if (!InitializeProcThreadAttributeList(attributes, 1, 0, &size)) { result = win_error(); free(attributes); return result; }
    win_startup start = {0};
    win_process made;
    start.size = sizeof start;
    start.flags = 0x100;  // STARTF_USESTDHANDLES
    start.input = streams3[0];
    start.output = streams3[1];
    start.errors = streams3[2];
    start.attributes = attributes;
    // PROC_THREAD_ATTRIBUTE_HANDLE_LIST. The flags are
    // EXTENDED_STARTUPINFO_PRESENT and CREATE_UNICODE_ENVIRONMENT.
    if (!UpdateProcThreadAttribute(attributes, 0, 0x20002, streams3, 3 * sizeof *streams3, NULL, NULL)
        || !CreateProcessW(program, line, NULL, NULL, 1, 0x80400, block, cwd, &start, &made)) result = win_error();
    else {
        CloseHandle(made.thread);
        win_children[win_child_count++] = (win_child_row){made.pid, made.process};
        result = made.pid;
    }
    DeleteProcThreadAttributeList(attributes);
    free(attributes);
    return result;
}

m_i64 HOST_SPAWN(m_slice request, m_i64 input, m_i64 output, m_i64 errors) {
    uint64_t at = 0;
    const char *program = win_field(request, &at), *cwd = win_field(request, &at);
    const char *mode = win_field(request, &at), *number = win_field(request, &at);
    if (!number || !program[0] || (strcmp(mode, "c") && strcmp(mode, "i")) || !number[0]) return -EINVAL;
    size_t count = 0;
    for (const char *p = number; *p; p++) {
        if (*p < '0' || *p > '9' || count > 1000000) return -EINVAL;
        count = count * 10 + (size_t)(*p - '0');
    }
    if (count > request.len) return -EINVAL;
    win_char *own = mode[0] == 'i' ? GetEnvironmentStringsW() : NULL;
    size_t inherited = 0, changes = 0, kept = 0, made = 0;
    if (own) for (win_char *p = own; *p; p += win_length(p) + 1) inherited++;
    for (uint64_t i = at; i < request.len; i++) changes += !request.data[i];
    win_char **env = calloc(inherited + changes + 1, sizeof *env);
    win_char **texts = calloc(changes + 1, sizeof *texts);
    win_char *name = NULL, *found = NULL;
    win_path folder = {NULL, false};
    win_char *start = NULL;
    win_buffer line = {0}, block = {0};
    win_handle fd[3] = {NULL, NULL, NULL};
    int error = -ENOMEM;
    if (!env || !texts || (mode[0] == 'i' && !own) || !(name = win_text(program, 0, &error))) goto done;
    win_argument(&line, name, true);
    for (size_t i = 0; i < count; i++) {
        error = -EINVAL;
        const char *f = win_field(request, &at);
        win_char *text = f ? win_text(f, 0, &error) : NULL;
        if (!text) goto done;
        win_argument(&line, text, false);
        free(text);
    }
    win_add(&line, 0);
    if (own) for (win_char *p = own; *p; p += win_length(p) + 1) env[kept++] = p;
    for (int pass = 0; pass < 2; pass++) {
        uint64_t next = at;
        for (const char *f; (f = win_field(request, &next));) {
            error = -EINVAL;
            if (f[0] == '-' ? !f[1] : f[0] != '=' || f[1] == '=' || !f[1] || !strchr(f + 1, '=')) goto done;
            // Remove what is inherited before anything is set.
            if ((f[0] == '-') != (pass == 0)) continue;
            win_char *text = win_text(f + 1, 0, &error);
            if (!text) goto done;
            texts[made++] = text;
            if (pass) { win_set(env, &kept, text); continue; }
            size_t left = 0;
            for (size_t i = 0; i < kept; i++) if (!win_begins(env[i], text)) env[left++] = env[i];
            kept = left;
        }
        error = -EINVAL;
        if (next != request.len) goto done;
    }
    qsort(env, kept, sizeof *env, win_order);
    for (size_t i = 0; i < kept; i++)
        for (const win_char *p = env[i];; p++) { win_add(&block, *p); if (!*p) break; }
    if (!kept) win_add(&block, 0);
    win_add(&block, 0);
    error = -ENOMEM;
    if (line.bad || block.bad) goto done;
    error = -E2BIG;
    if (line.len > 32767) goto done;
    if (cwd[0]) {
        if ((error = win_whole((const m_u8 *)cwd, strlen(cwd), &folder))) goto done;
        win_dword kind = GetFileAttributesW(folder.text);
        error = kind == UINT32_MAX ? win_error() : kind & 16 ? 0 : -ENOTDIR;
        if (error) goto done;
        // The child gets the ordinary spelling, since few programs take the
        // other one, and only that one can be joined with a relative path.
        start = folder.text + (folder.share ? 6 : 4);
        if (folder.share) start[0] = '\\';
    }
    // A relative program is looked up where the child starts.
    if (cwd[0] && (strchr(program, '/') || strchr(program, '\\')) && program[0] != '/' && program[0] != '\\' && program[1] != ':')
        found = win_try(start, win_length(start), name);
    else found = win_find(name, env, kept);
    error = -ENOENT;
    if (!found) goto done;
    error = -ENOEXEC;
    if (win_is_batch(found)) goto done;
    m_i64 given[3] = {input, output, errors};
    if (fflush(stdout)) { error = -EIO; goto done; }
    for (int i = 0; i < 3; i++) if ((error = win_stream(given[i], i, &fd[i]))) goto done;
    m_i64 result = win_start(found, line.text, block.text, start, fd);
    goto shut;
done:
    result = error;
shut:
    for (int i = 0; i < 3; i++) if (fd[i]) CloseHandle(fd[i]);
    for (size_t i = 0; i < made; i++) free(texts[i]);
    if (own) FreeEnvironmentStringsW(own);
    free(env); free(texts); free(name); free(found); free(folder.text); free(line.text); free(block.text);
    return result;
}

static win_child_row *win_started(m_i64 pid) {
    for (size_t i = 0; i < win_child_count; i++) if ((m_i64)win_children[i].pid == pid) return &win_children[i];
    return NULL;
}

// Collect an ended child. A code above 255, such as that of an access
// violation, is reported like a signal so that no smaller code is hidden.
static m_i64 win_collect(win_child_row *child) {
    win_dword code;
    m_i64 result = GetExitCodeProcess(child->process, &code) ? (m_i64)code + (code > 255 ? 256 : 0) : win_error();
    CloseHandle(child->process);
    *child = win_children[--win_child_count];
    return result;
}

m_i64 HOST_WAIT(m_i64 pid, m_u64 timeout) {
    win_child_row *child = win_started(pid);
    if (!child) return -ECHILD;
    for (;;) {
        win_dword part = timeout == UINT64_MAX ? UINT32_MAX : timeout < 0x7fffffff ? (win_dword)timeout : 0x7fffffff;
        win_dword got = WaitForSingleObject(child->process, part);
        if (!got) return win_collect(child);
        if (got != 258) return win_error();  // WAIT_TIMEOUT
        if (timeout != UINT64_MAX && !(timeout -= part)) return -60000;
    }
}

m_i64 HOST_STOP(m_i64 pid) {
    win_child_row *child = win_started(pid);
    if (!child) return -ECHILD;
    // An open handle keeps the number, so this cannot reach a stranger.
    if (!WaitForSingleObject(child->process, 0)) return win_collect(child);
    int stopped = TerminateProcess(child->process, 1);
    // It may be ending by itself already, which refuses the call.
    if (!stopped && WaitForSingleObject(child->process, 5000)) return win_error();
    WaitForSingleObject(child->process, UINT32_MAX);
    m_i64 status = win_collect(child);
    return stopped ? WIN_KILLED : status;
}

// Files by path.

m_i64 HOST_REWIND(m_i64 h) {
    int i;
    win_handle file = win_slot(h, &i);
    if (!file) return -EBADF;
    if (stream_mode[i] != 2) return -EINVAL;
    return SetFilePointerEx(file, 0, NULL, 0) ? 0 : win_error();
}

// Give an open file a name in an open directory, as its only name or as one
// more. A reader of a replaced file keeps the old one.
static int win_rename(win_handle file, win_handle dir, const win_char *name, bool replace, bool link) {
    size_t n = win_length(name), size = sizeof(win_target) + n * sizeof *name;
    win_target *to = calloc(1, size + sizeof *name);
    if (!to) return -ENOMEM;
    to->root = dir;
    to->bytes = (win_dword)(n * sizeof *name);
    memcpy(to->name, name, n * sizeof *name);
    win_io io;
    // FILE_RENAME_REPLACE_IF_EXISTS and FILE_RENAME_POSIX_SEMANTICS in
    // FileRenameInformationEx. Other file systems have only the old form.
    to->flags = replace ? 3 : 2;
    win_long status = link ? -1 : NtSetInformationFile(file, &io, to, (win_dword)size, 65);
    if (link || status == (win_long)0xc0000003 || status == (win_long)0xc000000d || status == (win_long)0xc0000010 || status == (win_long)0xc00000bb) {
        to->flags = replace;
        status = NtSetInformationFile(file, &io, to, (win_dword)size, link ? 11 : 10);
    }
    free(to);
    return win_status(status);
}

m_i64 HOST_RENAME(m_slice src, m_slice dst, m_bool fresh) {
    win_path a, b;
    int rc = win_whole(src.data, src.len, &a);
    if (rc) return rc;
    if ((rc = win_whole(dst.data, dst.len, &b))) { free(a.text); return rc; }
    size_t n = win_length(b.text);
    win_char *low = win_below(&b), *name = b.text + n;
    if (name > low && name[-1] == '\\') *--name = 0;
    while (name > low && name[-1] != '\\') name--;
    win_char *own = win_length(name) ? calloc(win_length(name) + 1, sizeof *own) : NULL;
    if (!own) { free(a.text); free(b.text); return -EINVAL; }
    memcpy(own, name, win_length(name) * sizeof *own);
    *name = 0;
    win_handle file = win_open(a.text, 0x110080, 7, 3, 0x00200000), dir = WIN_BAD;  // DELETE
    if (file == WIN_BAD || (dir = win_open(b.text, 0xa0, 7, 3, 0)) == WIN_BAD) rc = win_error();
    else rc = win_rename(file, dir, own, !fresh, false);
    if (file != WIN_BAD) CloseHandle(file);
    if (dir != WIN_BAD) CloseHandle(dir);
    free(a.text); free(b.text); free(own);
    return rc;
}

m_i64 HOST_RMDIR(m_slice path) {
    win_path p;
    win_info info;
    int rc = win_whole(path.data, path.len, &p);
    if (rc) return rc;
    win_handle h = win_open(p.text, 0x110080, 7, 3, 0x00200000);
    rc = h == WIN_BAD ? win_error() : win_kind(h, &info);
    if (rc >= 0) rc = rc == WIN_DIRECTORY ? win_delete(h) : -ENOTDIR;
    if (h != WIN_BAD) CloseHandle(h);
    free(p.text);
    return rc;
}

m_i64 HOST_MKDIR(m_slice path, m_u32 mode) {
    (void)mode;
    win_path p;
    int rc = win_whole(path.data, path.len, &p);
    if (rc) return rc;
    rc = win_mkdir(p.text);
    free(p.text);
    return rc;
}

m_i64 HOST_EXIT(m_i32 status) {
    if (fflush(NULL) && !status) status = 1;
    exit((int)status);
}

static m_i64 win_take(m_slice path, bool alone, bool wait) {
    win_path p;
    win_info info;
    int rc = win_whole(path.data, path.len, &p);
    if (rc) return rc;
    int i = reserve_handle();
    if (!i) { free(p.text); return -EMFILE; }
    win_handle h = win_open(p.text, 0x80000000, 3, 3, 0x00200000);
    rc = h == WIN_BAD ? win_error() : win_kind(h, &info);
    if (rc == WIN_DIRECTORY && h != WIN_BAD) {
        // It can still be renamed or removed.
        CloseHandle(h);
        h = win_open(p.text, 0x80000000, 7, 3, 0x00200000);
        rc = h == WIN_BAD ? win_error() : win_kind(h, &info);
    }
    free(p.text);
    if (rc >= 0) rc = rc == WIN_LINK ? -ELOOP : win_lock(h, alone, wait);
    return rc ? win_drop(i, h, rc) : win_keep(i, h, 0);
}

m_i64 HOST_LOCK(m_slice path, m_bool wait) { return win_take(path, true, wait); }

m_i64 HOST_SHARE(m_slice path, m_bool wait) { return win_take(path, false, wait); }

static m_i64 win_hold(m_i64 h, bool alone, bool wait) {
    win_info info;
    win_handle file = win_slot(h, NULL);
    if (!file) return -EBADF;
    int kind = win_kind(file, &info);
    if (kind < 0) return kind;
    if (kind == WIN_LINK) return -ELOOP;
    // A lock of the same handle would otherwise stand in the way.
    win_unlock(file);
    return win_lock(file, alone, wait);
}

m_i64 HOST_HOLD(m_i64 h, m_bool wait) { return win_hold(h, true, wait); }

m_i64 HOST_HOLD_SHARED(m_i64 h, m_bool wait) { return win_hold(h, false, wait); }

static int win_set_mode(win_handle h, m_u32 mode) {
    win_info info;
    int rc = win_kind(h, &info);
    if (rc) return rc == WIN_DIRECTORY ? 0 : rc < 0 ? rc : -ELOOP;
    win_char *mark = win_mark(h);
    if (!mark) return -EIO;
    if (mode & 0100) {
        win_dword done = 0;
        // FILE_SHARE_DELETE matches the open file's DELETE access for rollback.
        win_handle to = CreateFileW(mark, 0x40000000, 4, NULL, 2, 0, NULL);
        rc = to == WIN_BAD ? win_error() : WriteFile(to, "100755", 6, &done, NULL) && done == 6 ? 0 : -EIO;
        if (to != WIN_BAD) CloseHandle(to);
    } else rc = DeleteFileW(mark) || win_unmarked(GetLastError()) ? 0 : win_error();
    free(mark);
    return rc;
}

// A new file opened for writing. One that cannot be finished is removed.
static m_i64 win_new(int i, win_handle h, m_u32 mode) {
    int rc = mode & 0100 ? win_set_mode(h, mode) : 0;
    if (!rc) return win_keep(i, h, 1);
    win_delete(h);
    return win_drop(i, h, rc);
}

m_i64 HOST_CREATE(m_slice path, m_u32 mode) {
    win_path p;
    int rc = win_whole(path.data, path.len, &p);
    if (rc) return rc;
    int i = reserve_handle();
    if (!i) { free(p.text); return -EMFILE; }
    win_handle h = win_open(p.text, 0x40010080, 7, 1, 0x00200000);  // GENERIC_WRITE, DELETE and CREATE_NEW
    rc = h == WIN_BAD ? win_error() : 0;
    free(p.text);
    return rc ? win_drop(i, h, rc) : win_new(i, h, mode);
}

m_i64 HOST_CHMOD(m_i64 h, m_u32 mode) {
    int i;
    win_handle file = win_slot(h, &i);
    return file ? win_set_mode(file, mode) : -EBADF;
}

m_i64 HOST_SYMLINK(m_slice target, m_slice path) { (void)target, (void)path; return -ENOTSUP; }

static m_i64 win_words(win_handle h, m_bytes out) {
    struct stat st;
    if (out.len < 80) return -ENOBUFS;
    int rc = win_facts(h, &st);
    if (rc) return rc;
    uint64_t words[10] = {st.st_mode, st.st_uid, st.st_gid, st.st_dev, st.st_ino, st.st_nlink, st.st_size,
        (uint64_t)st.st_mtim.tv_sec, (uint64_t)st.st_mtim.tv_nsec, (uint64_t)st.st_ctim.tv_sec};
    for (int i = 0; i < 80; i++) out.data[i] = (m_u8)(words[i / 8] >> (i % 8 * 8));
    return 80;
}

m_i64 HOST_STAT(m_slice path, m_bool follow, m_bytes out) {
    win_path p;
    m_i64 rc = win_whole(path.data, path.len, &p);
    if (rc) return rc;
    win_handle h = win_open(p.text, 0x80, 7, 3, follow ? 0 : 0x00200000);
    rc = h == WIN_BAD ? win_error() : win_words(h, out);
    if (h != WIN_BAD) CloseHandle(h);
    free(p.text);
    return rc;
}

m_i64 HOST_READLINK(m_slice path, m_bytes out) {
    m_u8 room[80];
    (void)out;
    m_i64 rc = HOST_STAT(path, false, (m_bytes){room, sizeof room});
    if (rc < 0) return rc;
    return room[1] >> 4 == 10 ? -ENOTSUP : -EINVAL;
}

static m_i64 win_final(const win_char *path, m_bytes out) {
    win_handle h = win_open(path, 0x80, 7, 3, 0);
    if (h == WIN_BAD) return win_error();
    win_dword size = GetFinalPathNameByHandleW(h, NULL, 0, 0);
    win_char *text = size ? calloc((size_t)size + 1, sizeof *text) : NULL;
    win_dword n = text ? GetFinalPathNameByHandleW(h, text, size, 0) : 0;
    m_i64 rc = !size ? win_error() : !text ? -ENOMEM : !n || n >= size ? -EIO : win_put_path(out, text, n);
    CloseHandle(h);
    free(text);
    return rc;
}

m_i64 HOST_REALPATH(m_slice path, m_bytes out) {
    win_path p;
    m_i64 rc = win_whole(path.data, path.len, &p);
    if (rc) return rc;
    rc = win_final(p.text, out);
    free(p.text);
    return rc;
}

// Files in an open directory.

enum { WIN_LIST = 0x21 };  // FILE_LIST_DIRECTORY and FILE_TRAVERSE

// Check that an opened name is a directory and not a link to one.
static int win_directory(win_handle h) {
    win_info info;
    int kind = win_kind(h, &info);
    return kind < 0 ? kind : kind == WIN_LINK ? -ELOOP : kind == WIN_DIRECTORY ? 0 : -ENOTDIR;
}

// Open a directory by path, one component after the other. Nothing on the
// way may be a link, and each step starts from the handle of the last one.
static int win_walk(const win_path *path, bool create, win_handle *out) {
    win_char *at = win_below(path), first = *at;
    *at = 0;
    win_handle dir = win_open(path->text, WIN_LIST | 0x100080, 7, 3, 0x00200000);
    *at = first;
    int rc = dir == WIN_BAD ? win_error() : win_directory(dir);
    while (!rc && *at) {
        size_t n = 0;
        while (at[n] && at[n] != '\\') n++;
        const win_char *next = at + n + (at[n] != 0);
        win_handle child = WIN_BAD;
        // FILE_OPEN_IF makes the last one if it is missing.
        rc = win_at(dir, at, n, WIN_LIST, 7, create && !*next ? 3 : 1, 1, &child);
        if (rc) break;
        CloseHandle(dir);
        dir = child;
        rc = win_directory(dir);
        at = (win_char *)next;
    }
    if (rc && dir != WIN_BAD) CloseHandle(dir);
    *out = rc ? NULL : dir;
    return rc;
}

m_i64 HOST_FOLDER(m_i64 parent, m_slice path, m_bool create) {
    win_handle h = NULL;
    win_path whole = {NULL, false};
    win_inside in = {NULL, NULL};
    int rc = parent == -1 ? win_whole(path.data, path.len, &whole) : win_in(parent, path, &in);
    if (rc) return rc;
    int i = reserve_handle();
    if (!i) rc = -EMFILE;
    else if (parent == -1) rc = win_walk(&whole, create, &h);
    else if (!(rc = win_child(&in, WIN_LIST, 7, create ? 3 : 1, 1, &h))) rc = win_directory(h);
    free(whole.text);
    free(in.name);
    if (!i) return rc;
    return rc ? win_drop(i, h, rc) : win_keep(i, h, 0);
}

m_i64 HOST_OPEN_IN(m_i64 parent, m_slice text, m_u32 how, m_u32 mode) {
    // FILE_GENERIC_READ; FILE_GENERIC_WRITE and DELETE; both generic rights.
    static const win_dword access[] = {0x120089, 0x130116, 0x12019f}, share[] = {3, 7, 3}, open[] = {1, 2, 3};
    win_inside in;
    win_info info;
    win_handle h = NULL;
    int rc = win_in(parent, text, &in);
    if (rc) return rc;
    if (how > 2) { free(in.name); return -EINVAL; }
    int i = reserve_handle();
    if (!i) { free(in.name); return -EMFILE; }
    rc = win_child(&in, access[how], share[how], open[how], 0, &h);
    free(in.name);
    if (!rc && (rc = win_kind(h, &info)) > 0) rc = rc == WIN_LINK ? -ELOOP : -EINVAL;
    if (!rc && how == 2) rc = info.links == 1 ? win_lock(h, true, true) : -EINVAL;
    if (rc) return win_drop(i, h, rc);
    return how == 1 ? win_new(i, h, mode) : win_keep(i, h, how != 0);
}

m_i64 HOST_UNLINK_IN(m_i64 parent, m_slice text) {
    win_inside in;
    win_info info;
    win_handle h = NULL;
    int rc = win_in(parent, text, &in);
    if (rc) return rc;
    rc = win_child(&in, 0x10000, 7, 1, 0, &h);
    // A link to a directory is removed like any other link.
    if (!rc && (rc = win_kind(h, &info)) >= 0) rc = rc == WIN_DIRECTORY ? -EISDIR : win_delete(h);
    if (h) CloseHandle(h);
    free(in.name);
    return rc;
}

m_i64 HOST_RMDIR_IN(m_i64 parent, m_slice text) {
    win_inside in;
    win_info info;
    win_handle h = NULL;
    int rc = win_in(parent, text, &in);
    if (rc) return rc;
    rc = win_child(&in, 0x10000, 7, 1, 0, &h);
    if (!rc && (rc = win_kind(h, &info)) >= 0) rc = rc == WIN_DIRECTORY ? win_delete(h) : -ENOTDIR;
    if (h) CloseHandle(h);
    free(in.name);
    return rc;
}

m_i64 HOST_STAT_IN(m_i64 parent, m_slice text, m_bytes out) {
    win_inside in;
    win_handle h = NULL;
    int rc = win_in(parent, text, &in);
    if (rc) return rc;
    m_i64 result = rc = win_child(&in, 0, 7, 1, 0, &h);
    if (!rc) { result = win_words(h, out); CloseHandle(h); }
    free(in.name);
    return result;
}

m_i64 HOST_MKDIR_IN(m_i64 parent, m_slice text, m_u32 mode) {
    (void)mode;
    win_inside in;
    win_handle h = NULL;
    int rc = win_in(parent, text, &in);
    if (rc) return rc;
    if (!(rc = win_child(&in, WIN_LIST, 7, 2, 1, &h))) CloseHandle(h);
    free(in.name);
    return rc;
}

static m_i64 win_between(m_i64 from, m_slice src, m_i64 to, m_slice dst, bool link) {
    win_inside a, b = {NULL, NULL};
    win_info info;
    win_handle h = NULL;
    int rc = win_in(from, src, &a);
    if (rc) return rc;
    if (!(rc = win_in(to, dst, &b)) && !(rc = win_child(&a, link ? 0x100 : 0x10000, 7, 1, 0, &h))) {
        // A second name for a directory or a link is refused.
        if (link && (rc = win_kind(h, &info)) > 0) rc = -EPERM;
        if (!rc) rc = win_rename(h, b.dir, b.name, !link, link);
        CloseHandle(h);
    }
    free(a.name);
    free(b.name);
    return rc;
}

m_i64 HOST_RENAME_IN(m_i64 parent, m_slice src, m_slice dst) { return win_between(parent, src, parent, dst, false); }

m_i64 HOST_MOVE_IN(m_i64 from, m_slice src, m_i64 to, m_slice dst) { return win_between(from, src, to, dst, false); }

m_i64 HOST_LINK_IN(m_i64 from, m_slice src, m_i64 to, m_slice dst) { return win_between(from, src, to, dst, true); }

// The program and its system.

m_i64 HOST_CWD(m_bytes out) {
    win_dword size = GetCurrentDirectoryW(0, NULL);
    win_char *text = size ? calloc((size_t)size + 1, sizeof *text) : NULL;
    win_dword n = text ? GetCurrentDirectoryW(size, text) : 0;
    m_i64 rc = !size ? win_error() : !text ? -ENOMEM : !n || n >= size ? -EIO : win_put_path(out, text, n);
    free(text);
    return rc;
}

m_i64 HOST_PROGRAM(m_bytes out) {
    win_char *text = calloc(32768, sizeof *text);
    if (!text) return -ENOMEM;
    win_dword n = GetModuleFileNameW(NULL, text, 32767);
    m_i64 rc = !n ? win_error() : n >= 32767 ? -ENAMETOOLONG : win_final(text, out);
    free(text);
    return rc;
}

m_i64 HOST_ENV(m_slice name, m_bytes out) {
    int error;
    win_char *key = name.len ? win_wide(name.data, name.len, 0, &error) : NULL;
    if (!key) return name.len ? error : -EINVAL;
    // An empty value has the length 1 here, with its end.
    win_dword size = GetEnvironmentVariableW(key, NULL, 0);
    win_char *text = size ? calloc((size_t)size + 1, sizeof *text) : NULL;
    m_i64 rc = !size ? win_error() : -ENOMEM;
    if (text) {
        win_dword n = GetEnvironmentVariableW(key, text, size);
        rc = n >= size ? -EIO : win_put(out, text, n);
    }
    free(key);
    free(text);
    return rc;
}

m_i64 HOST_PROCESS_ID(void) { return GetCurrentProcessId(); }

m_i64 HOST_SYSTEM(m_u32 field, m_bytes out) {
#if defined(__aarch64__) || defined(_M_ARM64)
    const char *text = field == 0 ? "Windows" : field == 2 ? "arm64" : NULL;
#elif defined(__x86_64__) || defined(_M_X64)
    const char *text = field == 0 ? "Windows" : field == 2 ? "x86_64" : NULL;
#else
#error "unsupported Windows architecture"
#endif
    if (text) return win_copy(out, text, strlen(text));
    if (field != 1) return -EINVAL;
    win_version v = {.size = sizeof v};
    char release[40];
    if (RtlGetVersion(&v)) return -EIO;
    int n = snprintf(release, sizeof release, "%u.%u.%u", (unsigned)v.major, (unsigned)v.minor, (unsigned)v.build);
    return n <= 0 || n >= (int)sizeof release ? -EIO : win_copy(out, release, (size_t)n);
}

m_i64 HOST_PROCESSORS(void) {
    win_system s;
    GetSystemInfo(&s);
    return s.processors ? s.processors : 1;
}

m_i64 HOST_TERMINAL(m_u32 stream) {
    win_dword mode;
    return stream < 3 && GetConsoleMode(GetStdHandle((win_dword)(-10 - (int)stream)), &mode) ? 1 : 0;
}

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
    win_dword known = win_code((int)-code);
    win_char text[1024];
    // FORMAT_MESSAGE_FROM_SYSTEM and FORMAT_MESSAGE_IGNORE_INSERTS.
    win_dword n = known ? FormatMessageW(0x1200, NULL, known, 0, text, 1024, NULL) : 0;
    while (n && (text[n - 1] == '\r' || text[n - 1] == '\n' || text[n - 1] == ' ')) n--;
    return n ? win_put(out, text, n) : win_copy(out, "Unknown error", 13);
}
#endif
