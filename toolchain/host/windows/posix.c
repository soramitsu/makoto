// The functions of posix.h over the Windows API and the Universal C
// Runtime. Every program that is built for Windows includes this file. It
// needs Windows 10 or later, and the libraries ntdll, bcrypt, shell32 and
// advapi32.
#define MAKOTO_WINDOWS_CALLS
#define WIN32_LEAN_AND_MEAN
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#endif
#ifndef NTDDI_VERSION
#define NTDDI_VERSION 0x0A000006
#endif
#include <windows.h>
#include <winternl.h>
#include <bcrypt.h>
#include <shellapi.h>
#include <fcntl.h>
#include <io.h>
#include <process.h>
#include "posix.h"

NTSTATUS NTAPI NtSetInformationFile(HANDLE, PIO_STATUS_BLOCK, PVOID, ULONG, FILE_INFORMATION_CLASS);
_Static_assert(sizeof(wchar_t) == 2 && sizeof(win_info) == sizeof(BY_HANDLE_FILE_INFORMATION)
               && offsetof(win_info, index_lo) == offsetof(BY_HANDLE_FILE_INFORMATION, nFileIndexLow), "Windows layout");

// Errors.

static const struct { DWORD code; int number; } win_codes[] = {
    // The first row of a number gives its message.
    {2, ENOENT}, {3, ENOENT}, {53, ENOENT}, {67, ENOENT}, {203, ENOENT},
    {5, EACCES}, {740, EACCES}, {1314, EPERM}, {4, EMFILE}, {6, EBADF},
    {8, ENOMEM}, {14, ENOMEM}, {17, EXDEV}, {19, EROFS}, {32, EBUSY}, {33, EBUSY},
    {80, EEXIST}, {183, EEXIST}, {87, EINVAL}, {123, EINVAL}, {161, EINVAL}, {1113, EINVAL},
    {112, ENOSPC}, {39, ENOSPC}, {109, EPIPE}, {232, EPIPE}, {122, ENOBUFS}, {145, ENOTEMPTY},
    {193, ENOEXEC}, {206, ENAMETOOLONG}, {267, ENOTDIR}, {336, EISDIR}, {50, ENOTSUP}, {1, ENOTSUP},
    {128, ECHILD}, {995, ECANCELED}, {1142, EMLINK}, {1921, ELOOP}, {1117, EIO},
};

int win_number(win_dword code) {
    for (size_t i = 0; i < sizeof win_codes / sizeof *win_codes; i++)
        if (win_codes[i].code == code) return -win_codes[i].number;
    return -EIO;
}

// The Windows error whose message describes an errno number, or 0.
win_dword win_code(int number) {
    for (size_t i = 0; i < sizeof win_codes / sizeof *win_codes; i++)
        if (win_codes[i].number == number) return win_codes[i].code;
    return 0;
}

int win_error(void) { return win_number(GetLastError()); }

int win_status(win_long status) {
    if (status >= 0) return 0;
    if (status == (NTSTATUS)0xc000050b) return -ELOOP;   // STATUS_REPARSE_POINT_ENCOUNTERED
    if (status == (NTSTATUS)0xc00000ba) return -EISDIR;  // STATUS_FILE_IS_A_DIRECTORY
    return win_number(RtlNtStatusToDosError(status));
}

// The result of a POSIX call.
static int answer(int rc) {
    if (rc >= 0) return rc;
    errno = -rc;
    return -1;
}

// Paths.

// New UTF-16 text with `room` unused places after it, or NULL.
wchar_t *win_wide(const uint8_t *text, uint64_t n, size_t room, int *error) {
    *error = -EINVAL;
    if (n > 32767 * 4 || (n && memchr(text, 0, (size_t)n))) return NULL;
    int count = n ? MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)text, (int)n, NULL, 0) : 0;
    if (n && count <= 0) return NULL;
    wchar_t *out = calloc((size_t)count + room + 1, sizeof *out);
    if (!out) { *error = -ENOMEM; return NULL; }
    if (n) MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)text, (int)n, out, count);
    return out;
}

// New UTF-8 text, or NULL.
static char *narrow(const wchar_t *text) {
    int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, text, -1, NULL, 0, NULL, NULL);
    char *out = n > 0 ? malloc((size_t)n) : NULL;
    if (out) WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, text, -1, out, n, NULL, NULL);
    return out;
}

static bool is_letter(int c) { return (c | 32) >= 'a' && (c | 32) <= 'z'; }

// The rules of Windows for names. It gives some a meaning of their own and
// drops a point or a space at the end of others.
bool win_component(const wchar_t *name, size_t n) {
    static const char *const devices[] = {"CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$"};
    size_t stem = 0;
    if (!n || name[n - 1] == '.' || name[n - 1] == ' ') return false;
    for (size_t i = 0; i < n; i++)
        if (name[i] < ' ' || (name[i] < 128 && strchr("<>:\"/\\|?*", (int)name[i]))) return false;
    while (stem < n && name[stem] != '.') stem++;
    while (stem && name[stem - 1] == ' ') stem--;
    char upper[8] = {0};
    if (stem > 7) return true;
    for (size_t i = 0; i < stem; i++) {
        wchar_t c = name[i];
        // The three superscript digits also number devices.
        if (c == 0xb9 || c == 0xb2 || c == 0xb3) c = '1';
        if (c > 127) return true;
        upper[i] = (char)(c >= 'a' && c <= 'z' ? c - 32 : c);
    }
    for (size_t i = 0; i < sizeof devices / sizeof *devices; i++)
        if (!strcmp(upper, devices[i])) return false;
    return !(stem == 4 && (!strncmp(upper, "COM", 3) || !strncmp(upper, "LPT", 3)) && upper[3] >= '1' && upper[3] <= '9');
}

// An absolute path that Windows takes as it stands, however long it is.
int win_whole(const uint8_t *path, uint64_t len, win_path *out) {
    int error;
    if (!len) return -ENOENT;
    wchar_t *text = win_wide(path, len, 1, &error);
    if (!text) return error;
    size_t n = wcslen(text), at = 0;
    if (n > 1 && text[1] == ':') {
        // C: alone is the drive. C:name would depend on a directory that
        // Windows remembers for each drive.
        if (!is_letter(text[0]) || (n > 2 && text[2] != '/' && text[2] != '\\')) { free(text); return -EINVAL; }
        if (n == 2) text[n++] = '\\';
        at = 2;
    }
    for (size_t i = at; i <= n; i++) {
        if (i < n && text[i] != '/' && text[i] != '\\') continue;
        size_t size = i - at;
        bool dots = (size == 1 && text[at] == '.') || (size == 2 && text[at] == '.' && text[at + 1] == '.');
        if (size && !dots && !win_component(text + at, size)) { free(text); return -EINVAL; }
        at = i + 1;
    }
    DWORD size = GetFullPathNameW(text, 0, NULL, NULL);
    wchar_t *whole = size ? calloc((size_t)size + 9, sizeof *whole) : NULL;
    if (!whole) { error = size ? -ENOMEM : win_error(); free(text); return error; }
    DWORD got = GetFullPathNameW(text, size, whole + 8, NULL);
    free(text);
    if (!got || got >= size) { free(whole); return -EIO; }
    wchar_t *from = whole + 8;
    out->share = from[0] == '\\';
    const char *before = "\\\\?\\";
    if (out->share) {
        // \\.\ and \\?\ name devices.
        if (got < 3 || from[1] != '\\' || from[2] == '.' || from[2] == '?' || from[2] == '\\') { free(whole); return -EINVAL; }
        before = "\\\\?\\UNC\\";
        from += 2;
        got -= 2;
    } else if (got < 3 || from[1] != ':' || from[2] != '\\') { free(whole); return -EINVAL; }
    size_t head = strlen(before);
    memmove(whole + head, from, ((size_t)got + 1) * sizeof *whole);
    for (size_t i = 0; i < head; i++) whole[i] = (wchar_t)before[i];
    out->text = whole;
    return 0;
}

// Where the part of a whole path after its drive or share starts.
wchar_t *win_below(const win_path *path) {
    wchar_t *at = path->text + (path->share ? 8 : 4);
    for (int left = path->share ? 2 : 1; *at; at++)
        if (*at == '\\' && !--left) return at + 1;
    return at;
}

static int whole_name(const char *name, win_path *out) { return win_whole((const uint8_t *)name, strlen(name), out); }

bool posix_from_root(char *name) {
    size_t n = strlen(name), room = 1;
    char drive = name[0];
    if (n < 2 || name[1] != ':') {
        // An absolute path without a drive is on the current one.
        wchar_t whole[4];
        if (name[0] != '/' || name[1] == '/' || GetFullPathNameW(L"\\", 4, whole, NULL) != 3 || whole[1] != ':') return false;
        drive = (char)whole[0];
        room = 3;
    } else if (!is_letter(drive) || (n > 2 && name[2] != '/')) return false;
    if (n + room >= 4096) return false;
    memmove(name + room, name, n + 1);
    name[0] = '/';
    name[1] = drive;
    name[2] = ':';
    // The root of a drive ends in a separator and other paths do not.
    if (!strcmp(name + 3, "/")) name[3] = 0;
    return true;
}

// Open files.

void *win_open(const wchar_t *path, win_dword access, win_dword share, win_dword how, win_dword flags) {
    // Directories open only with FILE_FLAG_BACKUP_SEMANTICS.
    return CreateFileW(path, access, share, NULL, how, flags | FILE_FLAG_BACKUP_SEMANTICS, NULL);
}

int win_kind(void *h, win_info *info) {
    if (GetFileType(h) != FILE_TYPE_DISK) return -EINVAL;
    if (!GetFileInformationByHandle(h, (BY_HANDLE_FILE_INFORMATION *)info)) return win_error();
    if (info->attributes & FILE_ATTRIBUTE_REPARSE_POINT) return WIN_LINK;
    return info->attributes & FILE_ATTRIBUTE_DIRECTORY ? WIN_DIRECTORY : WIN_FILE;
}

// Open one component relative to an open directory. The name is not looked
// up through a link, and a link itself is opened, not followed.
int win_at(void *dir, const wchar_t *text, size_t n, win_dword access, win_dword share, win_dword how,
           win_dword options, void **out) {
    if (n > 32767 / 2) return -ENAMETOOLONG;
    UNICODE_STRING name = {(USHORT)(n * 2), (USHORT)(n * 2), (wchar_t *)text};
    OBJECT_ATTRIBUTES object;
    InitializeObjectAttributes(&object, &name, OBJ_CASE_INSENSITIVE, dir, NULL);
    IO_STATUS_BLOCK io;
    // FILE_SYNCHRONOUS_IO_NONALERT, FILE_OPEN_FOR_BACKUP_INTENT and
    // FILE_OPEN_REPARSE_POINT.
    return win_status(NtCreateFile(out, access | SYNCHRONIZE | FILE_READ_ATTRIBUTES, &object, &io, NULL,
                                   FILE_ATTRIBUTE_NORMAL, share, how, options | 0x204020, NULL, 0));
}

wchar_t *win_mark(void *h) {
    static const char mark[] = ":makoto.git-mode";
    DWORD size = GetFinalPathNameByHandleW(h, NULL, 0, 0);
    wchar_t *path = size ? calloc((size_t)size + sizeof mark, sizeof *path) : NULL;
    if (!path) return NULL;
    DWORD n = GetFinalPathNameByHandleW(h, path, size, 0);
    if (!n || n >= size) { free(path); return NULL; }
    for (size_t i = 0; i < sizeof mark; i++) path[n + i] = (wchar_t)mark[i];
    return path;
}

// Whether an error says that a file has no such stream. File systems
// without streams reject the name.
bool win_unmarked(win_dword code) { return code == 2 || code == 3 || code == 87 || code == 123; }

// Whether an open file has a stream besides its content. True if that is
// not known.
static bool has_streams(HANDLE h) {
    union { FILE_STREAM_INFO row; char space[1024]; } list;
    if (!GetFileInformationByHandleEx(h, FileStreamInfo, &list, sizeof list)) return GetLastError() != ERROR_HANDLE_EOF;
    return list.row.NextEntryOffset != 0;
}

// 1 for an executable source file, 0 for any other.
static int is_marked(HANDLE h) {
    if (!has_streams(h)) return 0;
    wchar_t *mark = win_mark(h);
    if (!mark) return -EIO;
    char text[7];
    DWORD n = 0;
    int rc = 0;
    HANDLE from = CreateFileW(mark, GENERIC_READ, 7, NULL, OPEN_EXISTING, 0, NULL);
    if (from == INVALID_HANDLE_VALUE) rc = win_unmarked(GetLastError()) ? 0 : win_error();
    else {
        rc = !ReadFile(from, text, sizeof text, &n, NULL) ? win_error() : n == 6 && !memcmp(text, "100755", 6) ? 1 : -EINVAL;
        CloseHandle(from);
    }
    free(mark);
    return rc;
}

// From units of 100 ns since 1601.
static struct timespec unix_time(int64_t ticks) {
    ticks -= INT64_C(116444736000000000);
    int64_t part = (ticks % 10000000 + 10000000) % 10000000;
    struct timespec t;
    t.tv_sec = (time_t)((ticks - part) / 10000000);
    t.tv_nsec = (long)(part * 100);
    return t;
}

int win_facts(void *h, struct stat *st) {
    win_info info;
    FILE_BASIC_INFO times;
    int kind = win_kind(h, &info);
    if (kind < 0) return kind;
    if (!GetFileInformationByHandleEx(h, FileBasicInfo, &times, sizeof times)) return win_error();
    int marked = kind == WIN_FILE ? is_marked(h) : 0;
    if (marked < 0) return marked;
    memset(st, 0, sizeof *st);
    st->st_mode = kind == WIN_LINK ? 0120777 : kind == WIN_DIRECTORY ? 040755 : marked ? 0100755 : 0100644;
    st->st_dev = info.volume;
    st->st_ino = (uint64_t)info.index_hi << 32 | info.index_lo;
    st->st_nlink = (uint32_t)info.links;
    st->st_size = (uint64_t)info.size_hi << 32 | info.size_lo;
    st->st_mtim = unix_time(times.LastWriteTime.QuadPart);
    st->st_ctim = unix_time(times.ChangeTime.QuadPart);
    return 0;
}

int win_mkdir(const wchar_t *path) {
    if (CreateDirectoryW(path, NULL)) return 0;
    int rc = win_error();
    // The root of a drive exists and is refused with another error.
    return rc == -EACCES && GetFileAttributesW(path) != INVALID_FILE_ATTRIBUTES ? -EEXIST : rc;
}

// Delete an open file or an empty directory. Its name is gone at once, also
// if another program still has it open.
int win_delete(void *h) {
    // FILE_DISPOSITION_DELETE, _POSIX_SEMANTICS and _IGNORE_READONLY_ATTRIBUTE
    // for FileDispositionInformationEx. Other file systems have only the old
    // form, FileDispositionInformation.
    ULONG flags = 0x13;
    IO_STATUS_BLOCK io;
    NTSTATUS status = NtSetInformationFile(h, &io, &flags, sizeof flags, (FILE_INFORMATION_CLASS)64);
    if (status == (NTSTATUS)0xc0000003 || status == (NTSTATUS)0xc000000d || status == (NTSTATUS)0xc0000010 || status == (NTSTATUS)0xc00000bb) {
        BOOLEAN yes = 1;
        status = NtSetInformationFile(h, &io, &yes, sizeof yes, (FILE_INFORMATION_CLASS)13);
    }
    return win_status(status);
}

// One byte far behind any content. It lies in the range that a lock of the
// whole file covers, and the content stays readable while it is held.
static OVERLAPPED far_away(void) {
    OVERLAPPED range = {0};
    range.Offset = 0xfffffffe;
    range.OffsetHigh = 0x7fffffff;
    return range;
}

// Windows locks no directories. An object of the system stands for one: its
// name has the identity of the directory, and it goes with its last handle,
// also when a program is killed. One kind means that a program holds the
// directory alone and the other that programs share it. They count between
// the programs of one machine, whoever runs them, and leave no file behind.
static struct { HANDLE dir, object; } locks[256];

static bool lock_name(HANDLE dir, char kind, wchar_t *out) {
    struct { uint64_t volume; uint8_t file[16]; } id = {0};
    win_info info;
    // FileIdInfo. Some file systems have only the shorter identity.
    if (!GetFileInformationByHandleEx(dir, 18, &id, sizeof id)) {
        if (win_kind(dir, &info) < 0) return false;
        id.volume = info.volume;
        memcpy(id.file, &info.index_lo, 4);
        memcpy(id.file + 4, &info.index_hi, 4);
    }
    char text[80];
    int n = snprintf(text, sizeof text, "Global\\makoto-%c-%016llx-", kind, (unsigned long long)id.volume);
    for (int i = 0; i < 16; i++) n += snprintf(text + n, sizeof text - (size_t)n, "%02x", id.file[i]);
    for (int i = 0; i <= n; i++) out[i] = (wchar_t)text[i];
    return true;
}

// Make the object, which every user may open, or open the one that exists.
static HANDLE lock_object(const wchar_t *name, bool *existed) {
    SECURITY_DESCRIPTOR all;
    SECURITY_ATTRIBUTES open = {sizeof open, &all, 0};
    if (!InitializeSecurityDescriptor(&all, SECURITY_DESCRIPTOR_REVISION) || !SetSecurityDescriptorDacl(&all, 1, NULL, 0)) return NULL;
    SetLastError(0);
    HANDLE h = CreateEventW(&open, 1, 0, name);
    *existed = h && GetLastError() == ERROR_ALREADY_EXISTS;
    return h;
}

static int try_directory(HANDLE dir, bool alone, HANDLE *out) {
    wchar_t own[80], other[80];
    bool existed;
    if (!lock_name(dir, alone ? 'x' : 's', own) || !lock_name(dir, alone ? 's' : 'x', other)) return -EIO;
    HANDLE mine = lock_object(own, &existed);
    if (!mine) return win_error();
    if (!alone || !existed) {
        // Whoever comes second sees the object of the first one.
        HANDLE theirs = OpenEventW(SYNCHRONIZE, 0, other);
        if (!theirs && GetLastError() == ERROR_FILE_NOT_FOUND) { *out = mine; return 0; }
        if (theirs) CloseHandle(theirs);
    }
    CloseHandle(mine);
    return -EWOULDBLOCK;
}

static int lock_directory(HANDLE dir, bool alone, bool wait) {
    HANDLE object;
    size_t at = 0;
    while (at < sizeof locks / sizeof *locks && locks[at].object) at++;
    if (at == sizeof locks / sizeof *locks) return -EMFILE;
    for (int tries = 0;; tries++) {
        int rc = try_directory(dir, alone, &object);
        if (!rc) {
            locks[at].dir = dir;
            locks[at].object = object;
            return 0;
        }
        // Two that try at the same moment can refuse each other.
        if (rc != -EWOULDBLOCK || (!wait && tries == 3)) return rc;
        Sleep(tries < 3 ? 1 : 20);
    }
}

int win_lock(void *h, bool alone, bool wait) {
    win_info info;
    if (win_kind(h, &info) == WIN_DIRECTORY) return lock_directory(h, alone, wait);
    OVERLAPPED range = far_away();
    DWORD flags = (alone ? LOCKFILE_EXCLUSIVE_LOCK : 0) | (wait ? 0 : LOCKFILE_FAIL_IMMEDIATELY);
    if (LockFileEx(h, flags, 0, 1, 0, &range)) return 0;
    DWORD code = GetLastError();
    return code == ERROR_LOCK_VIOLATION || code == ERROR_IO_PENDING ? -EWOULDBLOCK : win_number(code);
}

static void unlock_directory(HANDLE h) {
    for (size_t i = 0; i < sizeof locks / sizeof *locks; i++)
        if (locks[i].object && locks[i].dir == h) {
            CloseHandle(locks[i].object);
            locks[i].object = NULL;
        }
}

void win_unlock(void *h) {
    win_info info;
    unlock_directory(h);
    if (win_kind(h, &info) != WIN_FILE) return;
    OVERLAPPED range = far_away();
    UnlockFileEx(h, 0, 1, 0, &range);
}

// A descriptor for an open file, or -EMFILE after closing it.
int win_descriptor(void *h, bool writes) {
    int fd = _open_osfhandle((intptr_t)h, _O_BINARY | _O_NOINHERIT | (writes ? 0 : _O_RDONLY));
    if (fd >= 0) return fd;
    CloseHandle(h);
    return -EMFILE;
}

static HANDLE handle_of(int fd) { return (HANDLE)_get_osfhandle(fd); }

// The directory above all drives. It is no real descriptor.
enum { ROOT = 1 << 30 };

// Check that what was opened is what the flags ask for.
static int opened(HANDLE h, int flags) {
    win_info info;
    int kind = win_kind(h, &info);
    int rc = kind < 0 ? kind : kind == WIN_LINK ? -ELOOP : flags & O_DIRECTORY && kind != WIN_DIRECTORY ? -ENOTDIR : 0;
    if (!rc) return win_descriptor(h, (flags & (O_WRONLY | O_RDWR)) != 0);
    CloseHandle(h);
    return rc;
}

int posix_open(const char *name, int flags, int mode) {
    (void)mode;
    win_path p;
    int rc = whole_name(name, &p);
    if (rc) return answer(rc);
    DWORD access = flags & O_RDWR ? GENERIC_READ | GENERIC_WRITE : flags & O_WRONLY ? GENERIC_WRITE : GENERIC_READ;
    DWORD how = !(flags & O_CREAT) ? OPEN_EXISTING : flags & O_EXCL ? CREATE_NEW : OPEN_ALWAYS;
    HANDLE h = win_open(p.text, access, 7, how, FILE_FLAG_OPEN_REPARSE_POINT);
    rc = h == INVALID_HANDLE_VALUE ? win_error() : 0;
    free(p.text);
    return answer(rc ? rc : opened(h, flags));
}

int posix_open_root(const char *name, int flags) {
    return strcmp(name, "/") || !(flags & O_DIRECTORY) ? answer(-EINVAL) : ROOT;
}

static int open_drive(const char *name, DWORD access, HANDLE *out) {
    if (!is_letter(name[0]) || name[1] != ':' || name[2]) return -ENOENT;
    wchar_t path[] = {'\\', '\\', '?', '\\', (wchar_t)name[0], ':', '\\', 0};
    *out = win_open(path, access, 7, OPEN_EXISTING, FILE_FLAG_OPEN_REPARSE_POINT);
    return *out == INVALID_HANDLE_VALUE ? win_error() : 0;
}

static int open_below(int dir, const char *name, DWORD access, DWORD options, HANDLE *out) {
    if (dir == ROOT) return open_drive(name, access, out);
    int error;
    wchar_t *text = win_wide((const uint8_t *)name, strlen(name), 0, &error);
    if (!text) return error;
    size_t n = wcslen(text);
    // FILE_OPEN.
    error = win_component(text, n) ? win_at(handle_of(dir), text, n, access, 7, 1, options, out) : -EINVAL;
    free(text);
    return error;
}

int posix_openat(int dir, const char *name, int flags) {
    HANDLE h;
    bool folder = (flags & O_DIRECTORY) != 0;
    // FILE_DIRECTORY_FILE for a directory.
    int rc = open_below(dir, name, folder ? FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES : FILE_GENERIC_READ,
                        folder ? 1 : 0, &h);
    return answer(rc ? rc : opened(h, flags));
}

int posix_fstatat(int dir, const char *name, struct stat *st) {
    HANDLE h;
    int rc = open_below(dir, name, FILE_READ_ATTRIBUTES, 0, &h);
    if (rc) return answer(rc);
    rc = win_facts(h, st);
    CloseHandle(h);
    return answer(rc);
}

int posix_fstat(int fd, struct stat *st) { return answer(win_facts(handle_of(fd), st)); }

int posix_flock(int fd, int how) { return answer(win_lock(handle_of(fd), (how & LOCK_EX) != 0, !(how & LOCK_NB))); }

// The lock of a directory lasts until its descriptor is closed.
int posix_close(int fd) {
    if (fd == ROOT) return 0;
    unlock_directory(handle_of(fd));
    return _close(fd);
}

int posix_fclose(FILE *file) {
    int unwritten = fflush(file);
    unlock_directory(handle_of(_fileno(file)));
    return (fclose)(file) || unwritten ? EOF : 0;
}

int posix_fileno(FILE *file) { return _fileno(file); }

FILE *posix_fdopen(int fd, const char *mode) { return _fdopen(fd, mode); }

// Whether the end of the data is no error.
static int64_t transferred(BOOL good, DWORD n) {
    if (good) return n;
    DWORD code = GetLastError();
    return code == ERROR_HANDLE_EOF || code == ERROR_BROKEN_PIPE ? 0 : answer(win_number(code));
}

int64_t posix_read(int fd, void *out, size_t n) {
    DWORD got = 0;
    BOOL good = ReadFile(handle_of(fd), out, n > 1 << 30 ? 1 << 30 : (DWORD)n, &got, NULL);
    return transferred(good, got);
}

int64_t posix_write(int fd, const void *data, size_t n) {
    DWORD done = 0;
    if (!WriteFile(handle_of(fd), data, n > 1 << 30 ? 1 << 30 : (DWORD)n, &done, NULL)) return answer(win_error());
    return done;
}

// Reading at a place moves the position here, so it is put back.
int64_t posix_pread(int fd, void *out, size_t n, int64_t at) {
    HANDLE h = handle_of(fd);
    LARGE_INTEGER zero = {0}, before;
    if (!SetFilePointerEx(h, zero, &before, FILE_CURRENT)) return answer(win_error());
    OVERLAPPED place = {0};
    place.Offset = (DWORD)at;
    place.OffsetHigh = (DWORD)(at >> 32);
    DWORD got = 0;
    BOOL good = ReadFile(h, out, n > 1 << 30 ? 1 << 30 : (DWORD)n, &got, &place);
    int64_t result = transferred(good, got);
    if (!SetFilePointerEx(h, before, NULL, FILE_BEGIN)) return answer(win_error());
    return result;
}

// Windows writes a file out only through a handle that can change it.
int posix_fsync(int fd) {
    HANDLE h = handle_of(fd);
    if (FlushFileBuffers(h)) return 0;
    if (GetLastError() != ERROR_ACCESS_DENIED) return answer(win_error());
    HANDLE again = ReOpenFile(h, GENERIC_WRITE, 7, FILE_FLAG_BACKUP_SEMANTICS);
    if (again == INVALID_HANDLE_VALUE) return answer(win_error());
    int rc = FlushFileBuffers(again) ? 0 : win_error();
    CloseHandle(again);
    return answer(rc);
}

int posix_mkdir(const char *name) {
    win_path p;
    int rc = whole_name(name, &p);
    if (rc) return answer(rc);
    rc = win_mkdir(p.text);
    free(p.text);
    return answer(rc);
}

int posix_unlink(const char *name) {
    win_path p;
    win_info info;
    int rc = whole_name(name, &p);
    if (rc) return answer(rc);
    HANDLE h = win_open(p.text, DELETE | FILE_READ_ATTRIBUTES, 7, OPEN_EXISTING, FILE_FLAG_OPEN_REPARSE_POINT);
    free(p.text);
    if (h == INVALID_HANDLE_VALUE) return answer(win_error());
    // A link to a directory is removed like any other link.
    rc = win_kind(h, &info);
    if (rc >= 0) rc = rc == WIN_DIRECTORY ? -EISDIR : win_delete(h);
    CloseHandle(h);
    return answer(rc);
}

int posix_link(const char *from, const char *to) {
    win_path a, b;
    int rc = whole_name(from, &a);
    if (rc) return answer(rc);
    rc = whole_name(to, &b);
    if (!rc) {
        rc = CreateHardLinkW(b.text, a.text, NULL) ? 0 : win_error();
        free(b.text);
    }
    free(a.text);
    return answer(rc);
}

// Directories.

struct posix_dir {
    int fd;
    bool more;
    size_t at;
    struct dirent entry;
    _Alignas(8) char rows[16384];
};

DIR *posix_fdopendir(int fd) {
    DIR *dir = calloc(1, sizeof *dir);
    if (!dir) { errno = ENOMEM; return NULL; }
    dir->fd = fd;
    return dir;
}

int posix_dirfd(DIR *dir) { return dir->fd; }

int posix_closedir(DIR *dir) {
    int fd = dir->fd;
    free(dir);
    return posix_close(fd);
}

// The runtime tells the end from an error by errno, which it clears before.
struct dirent *posix_readdir(DIR *dir) {
    if (!dir->more) {
        if (!GetFileInformationByHandleEx(handle_of(dir->fd), FileFullDirectoryInfo, dir->rows, sizeof dir->rows)) {
            // The root of an empty drive has no entry at all.
            DWORD code = GetLastError();
            if (code != ERROR_NO_MORE_FILES && code != ERROR_FILE_NOT_FOUND) errno = -win_number(code);
            return NULL;
        }
        dir->at = 0;
    }
    const FILE_FULL_DIR_INFO *row = (const void *)(dir->rows + dir->at);
    dir->more = row->NextEntryOffset != 0;
    dir->at += row->NextEntryOffset;
    int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, row->FileName, (int)(row->FileNameLength / 2),
                                dir->entry.d_name, sizeof dir->entry.d_name - 1, NULL, NULL);
    if (n <= 0) { errno = EINVAL; return NULL; }
    dir->entry.d_name[n] = 0;
    return &dir->entry;
}

// Random bytes, clocks and a file without a lasting name.

int posix_getentropy(void *out, size_t n) {
    return answer(BCryptGenRandom(NULL, out, (ULONG)n, BCRYPT_USE_SYSTEM_PREFERRED_RNG) ? -EIO : 0);
}

int posix_clock_gettime(int id, struct timespec *t) {
    if (id == CLOCK_REALTIME) {
        FILETIME now;
        GetSystemTimePreciseAsFileTime(&now);
        *t = unix_time((int64_t)((uint64_t)now.dwHighDateTime << 32 | now.dwLowDateTime));
        return 0;
    }
    LARGE_INTEGER count, rate;
    QueryPerformanceCounter(&count);
    QueryPerformanceFrequency(&rate);
    t->tv_sec = (time_t)(count.QuadPart / rate.QuadPart);
    t->tv_nsec = (long)(count.QuadPart % rate.QuadPart * 1000000000 / rate.QuadPart);
    return 0;
}

int posix_nanosleep(const struct timespec *wait, struct timespec *left) {
    uint64_t ms = (uint64_t)wait->tv_sec * 1000 + ((uint64_t)wait->tv_nsec + 999999) / 1000000;
    for (; ms > 1000000000; ms -= 1000000000) Sleep(1000000000);
    Sleep((DWORD)ms);
    left->tv_sec = 0;
    left->tv_nsec = 0;
    return 0;
}

FILE *posix_tmpfile(void) {
    static const char digits[] = "0123456789abcdef";
    wchar_t name[MAX_PATH + 48];
    uint8_t random[16];
    DWORD n = GetTempPathW(MAX_PATH + 1, name);
    if (!n || n > MAX_PATH) { errno = ENOENT; return NULL; }
    if (posix_getentropy(random, sizeof random)) return NULL;
    for (const char *p = "makoto-"; *p; p++) name[n++] = (wchar_t)*p;
    for (int i = 0; i < 32; i++) name[n++] = (wchar_t)digits[random[i / 2] >> (i % 2 * 4) & 15];
    name[n] = 0;
    // The file goes when its last handle does, also after a crash.
    HANDLE h = CreateFileW(name, GENERIC_READ | GENERIC_WRITE | DELETE, 7, NULL, CREATE_NEW,
                           FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE, NULL);
    if (h == INVALID_HANDLE_VALUE) { answer(win_error()); return NULL; }
    int fd = win_descriptor(h, true);
    if (fd < 0) { answer(fd); return NULL; }
    FILE *file = _fdopen(fd, "w+b");
    if (!file) _close(fd);
    return file;
}

// The environment and the start of the program.

// All variables as UTF-8. The directories that Windows remembers for each
// drive have names that start with '=' and are left out. Text that is not
// UTF-16 becomes an entry without a name, which the runtime refuses.
char ***posix_environ(void) {
    static char **rows;
    if (rows) return &rows;
    static char *bad[] = {"=", NULL};
    rows = bad;
    wchar_t *own = GetEnvironmentStringsW();
    if (!own) return &rows;
    size_t count = 0;
    for (const wchar_t *p = own; *p; p += wcslen(p) + 1) count++;
    char **list = calloc(count + 1, sizeof *list);
    if (!list) return &rows;
    count = 0;
    for (const wchar_t *p = own; *p; p += wcslen(p) + 1)
        if (*p != '=' && !(list[count++] = narrow(p))) return &rows;
    FreeEnvironmentStringsW(own);
    rows = list;
    return &rows;
}

typedef struct { int argc; char **argv; } start;

// Programs written for POSIX expect more than the megabyte of stack that a
// first thread has here.
static unsigned __stdcall run(void *data) {
    const start *s = data;
    return (unsigned)posix_main(s->argc, s->argv);
}

static UINT old_code_page;
static void restore_console(void) { SetConsoleOutputCP(old_code_page); }

#undef main
int main(void) {
    FILE *streams[] = {stdin, stdout, stderr};
    for (int i = 0; i < 3; i++) {
        DWORD mode;
        int fd = _fileno(streams[i]);
        if (fd < 0) continue;
        _setmode(fd, _O_BINARY);
        // A console shows the bytes in its own code page.
        if (i && !old_code_page && GetConsoleMode(handle_of(fd), &mode) && GetConsoleOutputCP() != CP_UTF8) {
            old_code_page = GetConsoleOutputCP();
            if (SetConsoleOutputCP(CP_UTF8)) atexit(restore_console);
        }
    }
    int count = 0;
    wchar_t **words = CommandLineToArgvW(GetCommandLineW(), &count);
    char **argv = words ? calloc((size_t)count + 1, sizeof *argv) : NULL;
    for (int i = 0; argv && i < count; i++)
        if (!(argv[i] = narrow(words[i]))) argv = NULL;
    if (!argv) { fputs("Makoto cannot read the command line\n", stderr); return 2; }
    LocalFree(words);
    start s = {count, argv};
    HANDLE thread = (HANDLE)_beginthreadex(NULL, 64 << 20, run, &s, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    DWORD status;
    if (!thread || WaitForSingleObject(thread, INFINITE) || !GetExitCodeThread(thread, &status)) {
        fputs("Makoto cannot start a thread\n", stderr);
        return 2;
    }
    return (int)status;
}

#if defined(_MSC_VER) || defined(MAKOTO_TEST_DIVISION)
#include "divide.h"
#endif
