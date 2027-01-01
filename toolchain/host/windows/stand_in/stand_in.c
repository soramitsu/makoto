// Stands in for Windows so that posix.c, host_windows.h and the programs
// built with them can be tested on macOS. The root of the file system is
// the drive C:. This shows how the code uses the Windows API and not how
// Windows behaves, which only a run there can show. The rules that a
// program for POSIX tends to break are enforced here:
// - an open file cannot be deleted, renamed or opened against its sharing;
// - a directory cannot be renamed while something in it is open;
// - each call needs the access rights that its handle was opened with;
// - directories cannot be locked, and a read-only file cannot be flushed.
#define _DARWIN_C_SOURCE
#define STAND_IN_ITSELF
#include <crt_externs.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <time.h>
#include <unistd.h>
#include "windows.h"

typedef struct {
    DWORD size;
    wchar_t *reserved, *desktop, *title;
    DWORD x, y, width, height, columns, rows, fill, flags;
    uint16_t show, extra;
    uint8_t *more;
    HANDLE input, output, errors;
    void *attributes;
} startup;
typedef struct { HANDLE process, thread; DWORD pid, tid; } process_made;
typedef struct { DWORD flags; HANDLE root; DWORD bytes; wchar_t name[]; } target;

static DWORD last;
DWORD GetLastError(void) { return last; }
void SetLastError(DWORD code) { last = code; }
static int fail(DWORD code) { last = code; return 0; }
static DWORD code_of(int error) {
    switch (error) {
        case ENOENT: return 2;
        case EACCES: case EPERM: case EISDIR: return 5;
        case EEXIST: return 183;
        case ENOTDIR: return 3;
        case ENOTEMPTY: return 145;
        case ELOOP: return 1921;
        case ENAMETOOLONG: return 206;
        case EBADF: return 6;
        case EXDEV: return 17;
        case ENOSPC: return 112;
        default: return 1117;
    }
}
static int failed(void) { return fail(code_of(errno)); }

// What each open descriptor may do. A handle is its number plus one.
enum { FILES = 4096, PROCESSES = 0x100000, STREAM = 0x200000, THREAD = 0x300000 };
static struct { DWORD access, share; char open; dev_t dev; ino_t ino; } rights[FILES];
static struct { pid_t pid; int done, status; } children[256];
static int child_count;
static char stream_path[4096];

static int number(HANDLE h) { return (int)(intptr_t)h - 1; }
static HANDLE handle(int fd) { return (HANDLE)(intptr_t)(fd + 1); }
static int is_file(HANDLE h) { intptr_t n = (intptr_t)h; return n > 0 && n <= FILES; }

size_t stand_in_length(const wchar_t *s) { size_t n = 0; while (s[n]) n++; return n; }

int MultiByteToWideChar(UINT page, DWORD flags, const char *s, int n, wchar_t *out, int cap) {
    if (page != 65001) abort();
    if (n < 0) n = (int)strlen(s) + 1;
    int count = 0;
    for (int i = 0; i < n;) {
        unsigned char c = (unsigned char)s[i++];
        int more = c < 0x80 ? 0 : c >= 0xc2 && c < 0xe0 ? 1 : c >= 0xe0 && c < 0xf0 ? 2 : c >= 0xf0 && c < 0xf5 ? 3 : -1;
        if (more < 0 || i + more > n) { if (flags & 8) return fail(1113); abort(); }
        uint32_t v = more ? c & (0x3fu >> more) : c;
        for (int k = 0; k < more; k++) {
            if ((s[i] & 0xc0) != 0x80) return fail(1113);
            v = v << 6 | ((unsigned char)s[i++] & 0x3f);
        }
        if ((more == 2 && (v < 0x800 || (v >= 0xd800 && v < 0xe000))) || (more == 3 && (v < 0x10000 || v > 0x10ffff))) return fail(1113);
        int units = v > 0xffff ? 2 : 1;
        if (cap) {
            if (count + units > cap) return fail(122);
            if (units == 1) out[count] = (wchar_t)v;
            else { out[count] = (wchar_t)(0xd800 + ((v - 0x10000) >> 10)); out[count + 1] = (wchar_t)(0xdc00 + ((v - 0x10000) & 0x3ff)); }
        }
        count += units;
    }
    return count;
}

int WideCharToMultiByte(UINT page, DWORD flags, const wchar_t *s, int n, char *out, int cap, const char *d, BOOL *used) {
    if (page != 65001 || !(flags & 0x80) || d || used) abort();
    if (n < 0) n = (int)stand_in_length(s) + 1;
    int count = 0;
    for (int i = 0; i < n; i++) {
        uint32_t v = s[i];
        if (v >= 0xd800 && v < 0xe000) {
            if (v >= 0xdc00 || i + 1 >= n || s[i + 1] < 0xdc00 || s[i + 1] >= 0xe000) return fail(1113);
            v = 0x10000 + ((v - 0xd800) << 10) + (s[++i] - 0xdc00u);
        }
        char text[4];
        int size = v < 0x80 ? 1 : v < 0x800 ? 2 : v < 0x10000 ? 3 : 4;
        if (size == 1) text[0] = (char)v;
        else {
            for (int k = size - 1; k > 0; k--) { text[k] = (char)(0x80 | (v & 0x3f)); v >>= 6; }
            text[0] = (char)((0xf00 >> size & 0xff) | v);
        }
        if (cap) { if (count + size > cap) return fail(122); memcpy(out + count, text, (size_t)size); }
        count += size;
    }
    return count;
}

static wchar_t *widen(const char *s) {
    int n = MultiByteToWideChar(65001, 8, s, -1, NULL, 0);
    wchar_t *out = calloc((size_t)n + 1, 2);
    MultiByteToWideChar(65001, 8, s, -1, out, n);
    return out;
}
static char *narrow(const wchar_t *s) {
    int n = WideCharToMultiByte(65001, 0x80, s, -1, NULL, 0, NULL, NULL);
    char *out = calloc((size_t)n + 1, 1);
    WideCharToMultiByte(65001, 0x80, s, -1, out, n, NULL, NULL);
    return out;
}

// The path of a file here for one of Windows, or 0. `stream` tells whether
// it names the stream of an executable source.
static int place(const wchar_t *path, char *out, int *stream) {
    char *text = narrow(path), *at = text;
    for (char *p = text; *p; p++) if (*p == '\\') *p = '/';
    int whole = !strncmp(text, "//?/", 4);
    if (whole) {
        at += 4;
        // Such a path is taken as it stands.
        if (strstr(at, "//") || strstr(at, "/./") || strstr(at, "/../")) abort();
    }
    if (!strcasecmp(at, "NUL")) { strcpy(out, "/dev/null"); free(text); return 1; }
    if (at[0] && at[1] == ':') {
        if ((at[0] | 32) != 'c') { free(text); return fail(3); }
        at += 2;
    } else if (whole) { free(text); return fail(3); }
    char *colon = strchr(at, ':');
    if (stream) *stream = colon != NULL;
    if (colon) {
        if (!stream || strcmp(colon, ":makoto.git-mode")) { free(text); return fail(123); }
        *colon = 0;
    }
    if (strlen(at) >= 1024) { free(text); return fail(206); }
    strcpy(out, *at ? at : "/");
    free(text);
    return 1;
}

static int own_path(int fd, char *out) { return fcntl(fd, F_GETPATH, out) == 0; }

static DWORD kinds(DWORD access) {
    return (access & (GENERIC_READ | 1) ? 1u : 0) | (access & (GENERIC_WRITE | 6) ? 2u : 0) | (access & DELETE ? 4u : 0);
}

// Whether an open file stands against this use of the same one.
static int shares(const struct stat *st, DWORD access, DWORD share) {
    DWORD want = kinds(access);
    struct stat now;
    for (int i = 0; i < FILES; i++) {
        if (!rights[i].open || rights[i].dev != st->st_dev || rights[i].ino != st->st_ino) continue;
        // fclose has closed this one.
        if (fstat(i, &now) || now.st_ino != st->st_ino || now.st_dev != st->st_dev) { rights[i].open = 0; continue; }
        if ((want & ~rights[i].share) || (kinds(rights[i].access) & ~share)) return fail(32);
    }
    return 1;
}

static HANDLE keep(int fd, DWORD access, DWORD share) {
    struct stat st;
    if (fd < 0) { failed(); return INVALID_HANDLE_VALUE; }
    fcntl(fd, F_SETFD, FD_CLOEXEC);
    if (fstat(fd, &st) || fd >= FILES) abort();
    rights[fd].open = 0;
    if (!shares(&st, access, share)) { close(fd); return INVALID_HANDLE_VALUE; }
    rights[fd].open = 1;
    rights[fd].access = access;
    rights[fd].share = share;
    rights[fd].dev = st.st_dev;
    rights[fd].ino = st.st_ino;
    return handle(fd);
}

static int how_to_open(DWORD access) {
    DWORD want = kinds(access);
    return want & 2 ? (want & 1 ? O_RDWR : O_WRONLY) : O_RDONLY;
}

HANDLE CreateFileW(const wchar_t *path, DWORD access, DWORD share, void *sa, DWORD how, DWORD flags, HANDLE model) {
    char name[1024];
    int stream = 0;
    if (model) abort();
    if (!place(path, name, &stream)) return INVALID_HANDLE_VALUE;
    if (stream) {
        // One at a time is enough. Its content is an attribute of the file.
        if (access & GENERIC_WRITE) { if (setxattr(name, "makoto.git-mode", "", 0, 0, 0)) { failed(); return INVALID_HANDLE_VALUE; } }
        else if (getxattr(name, "makoto.git-mode", NULL, 0, 0, 0) < 0) { fail(2); return INVALID_HANDLE_VALUE; }
        strcpy(stream_path, name);
        return (HANDLE)(intptr_t)STREAM;
    }
    struct stat st;
    int follow = !(flags & FILE_FLAG_OPEN_REPARSE_POINT);
    int there = !(follow ? stat(name, &st) : lstat(name, &st));
    if (!there && errno != ENOENT) { failed(); return INVALID_HANDLE_VALUE; }
    size_t n = strlen(name);
    if (!there && how == OPEN_EXISTING) {
        // Windows tells a missing directory on the way from a missing file.
        while (n && name[n - 1] != '/') n--;
        name[n] = 0;
        fail(n && stat(name, &st) ? 3 : 2);
        return INVALID_HANDLE_VALUE;
    }
    if (there && how == CREATE_NEW) { fail(80); return INVALID_HANDLE_VALUE; }
    if (n > 1 && name[n - 1] == '/' && (!there || !S_ISDIR(st.st_mode))) { fail(123); return INVALID_HANDLE_VALUE; }
    if (there && S_ISDIR(st.st_mode) && !(flags & FILE_FLAG_BACKUP_SEMANTICS)) { fail(5); return INVALID_HANDLE_VALUE; }
    int o = (there && S_ISDIR(st.st_mode) ? O_RDONLY : how_to_open(access)) | O_NONBLOCK;
    if (!there) o |= O_CREAT | O_EXCL;
    else if (S_ISLNK(st.st_mode)) o = O_RDONLY | O_SYMLINK;
    int fd = open(name, o, 0644);
    HANDLE h = keep(fd, access, share);
    if (h != INVALID_HANDLE_VALUE && flags & FILE_FLAG_DELETE_ON_CLOSE) unlink(name);
    if (h != INVALID_HANDLE_VALUE && sa && ((SECURITY_ATTRIBUTES *)sa)->bInheritHandle) fcntl(fd, F_SETFD, 0);
    return h;
}

HANDLE ReOpenFile(HANDLE h, DWORD access, DWORD share, DWORD flags) {
    char name[1024];
    struct stat st;
    if (!own_path(number(h), name)) { failed(); return INVALID_HANDLE_VALUE; }
    if (stat(name, &st)) { failed(); return INVALID_HANDLE_VALUE; }
    if (S_ISDIR(st.st_mode) && !(flags & FILE_FLAG_BACKUP_SEMANTICS)) { fail(5); return INVALID_HANDLE_VALUE; }
    return keep(open(name, S_ISDIR(st.st_mode) ? O_RDONLY : how_to_open(access)), access, share);
}

BOOL CloseHandle(HANDLE h) {
    if ((intptr_t)h >= PROCESSES) return 1;
    if (!is_file(h)) abort();
    rights[number(h)].open = 0;
    if (close(number(h))) abort();
    return 1;
}

BOOL CreateDirectoryW(const wchar_t *path, void *sa) {
    char name[1024];
    (void)sa;
    if (!place(path, name, NULL)) return 0;
    if (!strcmp(name, "/")) return fail(5);
    if (!mkdir(name, 0755)) return 1;
    return errno == ENOENT ? fail(3) : failed();
}

BOOL CreateHardLinkW(const wchar_t *to, const wchar_t *from, void *sa) {
    char a[1024], b[1024];
    (void)sa;
    if (!place(from, a, NULL) || !place(to, b, NULL)) return 0;
    return link(a, b) ? failed() : 1;
}

BOOL DeleteFileW(const wchar_t *path) {
    char name[1024];
    int stream = 0;
    if (!place(path, name, &stream)) return 0;
    if (!stream) abort();
    return removexattr(name, "makoto.git-mode", 0) ? fail(2) : 1;
}

DWORD GetFileAttributesW(const wchar_t *path) {
    char name[1024];
    struct stat st;
    if (!place(path, name, NULL)) return UINT32_MAX;
    if (lstat(name, &st)) { failed(); return UINT32_MAX; }
    if (S_ISLNK(st.st_mode)) return 0x400 | (!stat(name, &st) && S_ISDIR(st.st_mode) ? 0x10 : 0);
    return S_ISDIR(st.st_mode) ? 0x10 : 0x80;
}

DWORD GetFileType(HANDLE h) {
    struct stat st;
    if (!is_file(h) || fstat(number(h), &st)) return 0;
    return S_ISCHR(st.st_mode) ? 2 : S_ISFIFO(st.st_mode) || S_ISSOCK(st.st_mode) ? 3 : 1;
}

static int64_t ticks(struct timespec t) { return ((int64_t)t.tv_sec * 10000000 + t.tv_nsec / 100) + INT64_C(116444736000000000); }
static DWORD attributes(const struct stat *st) { return S_ISLNK(st->st_mode) ? 0x400 : S_ISDIR(st->st_mode) ? 0x10 : 0x20; }

BOOL GetFileInformationByHandle(HANDLE h, BY_HANDLE_FILE_INFORMATION *out) {
    struct stat st;
    if (!is_file(h) || fstat(number(h), &st)) return fail(6);
    memset(out, 0, sizeof *out);
    out->dwFileAttributes = attributes(&st);
    out->dwVolumeSerialNumber = (DWORD)st.st_dev;
    out->nFileSizeHigh = S_ISREG(st.st_mode) ? (DWORD)((uint64_t)st.st_size >> 32) : 0;
    out->nFileSizeLow = S_ISREG(st.st_mode) ? (DWORD)st.st_size : 0;
    out->nNumberOfLinks = S_ISDIR(st.st_mode) ? 1 : (DWORD)st.st_nlink;
    out->nFileIndexHigh = (DWORD)(st.st_ino >> 32);
    out->nFileIndexLow = (DWORD)st.st_ino;
    return 1;
}

static struct { int fd; DIR *dir; struct dirent *next; } listing;

static int list(int fd, char *out, DWORD size) {
    if (!(rights[fd].access & (GENERIC_READ | 1))) return fail(5);
    if (listing.fd != fd + 1) {
        if (listing.dir) closedir(listing.dir);
        int copy = openat(fd, ".", O_RDONLY | O_DIRECTORY);
        listing.dir = copy < 0 ? NULL : fdopendir(copy);
        listing.fd = fd + 1;
        listing.next = listing.dir ? readdir(listing.dir) : NULL;
    }
    size_t at = 0, before = 0;
    int some = 0;
    // Few entries at a time, so that a short list also needs several calls.
    for (int k = 0; listing.next && k < 3; k++) {
        wchar_t *name = widen(listing.next->d_name);
        size_t bytes = stand_in_length(name) * 2, need = (offsetof(FILE_FULL_DIR_INFO, FileName) + bytes + 7) & ~(size_t)7;
        if (at + need > size) { free(name); break; }
        FILE_FULL_DIR_INFO *row = (void *)(out + at);
        memset(row, 0, offsetof(FILE_FULL_DIR_INFO, FileName));
        row->FileNameLength = (DWORD)bytes;
        memcpy(row->FileName, name, bytes);
        free(name);
        if (some) ((FILE_FULL_DIR_INFO *)(void *)(out + before))->NextEntryOffset = (DWORD)(at - before);
        before = at;
        at += need;
        some = 1;
        listing.next = readdir(listing.dir);
    }
    if (some) return 1;
    // A descriptor with this number may name another directory later.
    if (listing.dir) closedir(listing.dir);
    listing.dir = NULL;
    listing.fd = 0;
    return fail(18);
}

BOOL GetFileInformationByHandleEx(HANDLE h, int what, void *out, DWORD size) {
    struct stat st;
    int fd = number(h);
    if (!is_file(h) || fstat(fd, &st)) return fail(6);
    if (what == FileBasicInfo) {
        FILE_BASIC_INFO *b = out;
        if (size < sizeof *b) return fail(24);
        memset(b, 0, sizeof *b);
        b->LastWriteTime.QuadPart = ticks(st.st_mtimespec);
        b->ChangeTime.QuadPart = ticks(st.st_ctimespec);
        b->FileAttributes = attributes(&st);
        return 1;
    }
    if (what == FileStreamInfo) {
        FILE_STREAM_INFO *s = out;
        if (S_ISDIR(st.st_mode)) return fail(38);
        memset(s, 0, sizeof *s);
        s->NextEntryOffset = fgetxattr(fd, "makoto.git-mode", NULL, 0, 0, 0) >= 0 ? 40 : 0;
        return 1;
    }
    if (what == 18) {
        uint64_t *id = out;
        if (size != 24) return fail(24);
        id[0] = (uint64_t)st.st_dev;
        id[1] = st.st_ino;
        id[2] = 0;
        return 1;
    }
    return what == FileFullDirectoryInfo ? list(fd, out, size) : (abort(), 0);
}

static DWORD give(const char *text, wchar_t *out, DWORD cap) {
    wchar_t *wide = widen(text);
    DWORD n = (DWORD)stand_in_length(wide);
    for (DWORD i = 0; i < n; i++) if (wide[i] == '/') wide[i] = '\\';
    if (n < cap) memcpy(out, wide, ((size_t)n + 1) * 2);
    free(wide);
    return n < cap ? n : n + 1;
}

DWORD GetFinalPathNameByHandleW(HANDLE h, wchar_t *out, DWORD cap, DWORD flags) {
    char name[1100] = "//?/C:";
    if (flags || !is_file(h) || !own_path(number(h), name + 6)) return (DWORD)fail(6);
    return give(name, out, cap);
}

DWORD GetFullPathNameW(const wchar_t *path, DWORD cap, wchar_t *out, wchar_t **part) {
    if (part) abort();
    char *text = narrow(path), whole[4096], done[4096];
    for (char *p = text; *p; p++) if (*p == '\\') *p = '/';
    if (text[0] == '/' && text[1] == '/') { DWORD n = give(text, out, cap); free(text); return n; }
    if (text[0] && text[1] == ':') snprintf(whole, sizeof whole, "%s", text);
    else if (text[0] == '/') snprintf(whole, sizeof whole, "C:%s", text);
    else {
        char here[1024];
        if (!getcwd(here, sizeof here)) return (DWORD)failed();
        snprintf(whole, sizeof whole, "C:%s/%s", here, text);
    }
    free(text);
    // Remove points and repeated separators.
    size_t n = 2;
    memcpy(done, whole, 2);
    char *at = whole + 2;
    int slash = 0;
    while (*at) {
        while (*at == '/') { at++; slash = 1; }
        size_t len = strcspn(at, "/");
        if (!len) break;
        slash = at[len] == '/';
        if (len == 1 && *at == '.') { at += len; continue; }
        if (len == 2 && at[0] == '.' && at[1] == '.') { while (n > 2 && done[--n] != '/') {} at += len; continue; }
        done[n++] = '/';
        memcpy(done + n, at, len);
        n += len;
        at += len;
    }
    if (n == 2 || slash) done[n++] = '/';
    done[n] = 0;
    return give(done, out, cap);
}

DWORD GetCurrentDirectoryW(DWORD cap, wchar_t *out) {
    char here[1100] = "C:";
    if (!getcwd(here + 2, 1024)) return (DWORD)failed();
    return give(here, out, cap);
}

DWORD GetTempPathW(DWORD cap, wchar_t *out) {
    char name[1100];
    const char *set = getenv("TMPDIR");
    snprintf(name, sizeof name, "C:%s/", set && *set ? set : "/tmp");
    return give(name, out, cap);
}

DWORD GetModuleFileNameW(HANDLE h, wchar_t *out, DWORD cap) {
    char name[1100] = "C:";
    uint32_t size = 1024;
    if (h || _NSGetExecutablePath(name + 2, &size)) return (DWORD)fail(206);
    return give(name, out, cap);
}

BOOL SetFilePointerEx(HANDLE h, LARGE_INTEGER to, LARGE_INTEGER *was, DWORD from) {
    off_t at = lseek(number(h), to.QuadPart, from == 0 ? SEEK_SET : from == 1 ? SEEK_CUR : SEEK_END);
    if (at < 0) return failed();
    if (was) was->QuadPart = at;
    return 1;
}

BOOL ReadFile(HANDLE h, void *out, DWORD n, DWORD *got, OVERLAPPED *place_at) {
    if ((intptr_t)h == STREAM) {
        char text[64];
        ssize_t size = getxattr(stream_path, "makoto.git-mode", text, sizeof text, 0, 0);
        if (size < 0) return failed();
        *got = (DWORD)size < n ? (DWORD)size : n;
        memcpy(out, text, *got);
        return 1;
    }
    int fd = number(h);
    if (rights[fd].open && !(rights[fd].access & (GENERIC_READ | 1))) return fail(5);
    // A read at a place leaves the position behind it.
    if (place_at && lseek(fd, (off_t)((uint64_t)place_at->OffsetHigh << 32 | place_at->Offset), SEEK_SET) < 0) return failed();
    ssize_t size = read(fd, out, n);
    if (size < 0) return failed();
    *got = (DWORD)size;
    return size || !place_at || !n ? 1 : fail(38);
}

BOOL WriteFile(HANDLE h, const void *data, DWORD n, DWORD *done, OVERLAPPED *place_at) {
    if (place_at) abort();
    if ((intptr_t)h == STREAM) {
        if (setxattr(stream_path, "makoto.git-mode", data, n, 0, 0)) return failed();
        *done = n;
        return 1;
    }
    int fd = number(h);
    if (rights[fd].open && !(rights[fd].access & (GENERIC_WRITE | 2))) return fail(5);
    ssize_t size = write(fd, data, n);
    if (size < 0) return failed();
    *done = (DWORD)size;
    return 1;
}

BOOL FlushFileBuffers(HANDLE h) {
    return rights[number(h)].access & (GENERIC_WRITE | 6) ? 1 : fail(5);
}

BOOL LockFileEx(HANDLE h, DWORD flags, DWORD zero, DWORD low, DWORD high, OVERLAPPED *at) {
    struct stat st;
    if (zero || low != 1 || high || at->Offset != 0xfffffffe || at->OffsetHigh != 0x7fffffff) abort();
    if (fstat(number(h), &st) || !S_ISREG(st.st_mode)) return fail(87);
    if (!(rights[number(h)].access & (GENERIC_READ | GENERIC_WRITE | 3))) return fail(5);
    if (!flock(number(h), (flags & 2 ? LOCK_EX : LOCK_SH) | (flags & 1 ? LOCK_NB : 0))) return 1;
    return errno == EWOULDBLOCK ? fail(33) : failed();
}

BOOL UnlockFileEx(HANDLE h, DWORD zero, DWORD low, DWORD high, OVERLAPPED *at) {
    (void)zero, (void)low, (void)high, (void)at;
    return !flock(number(h), LOCK_UN);
}

// A named object is a file that every program with a handle of it has
// locked together with the others. It exists while one of them has it.
BOOL InitializeSecurityDescriptor(SECURITY_DESCRIPTOR *d, DWORD v) { d->present = 0; return v == 1; }
BOOL SetSecurityDescriptorDacl(SECURITY_DESCRIPTOR *d, BOOL there, void *list, BOOL by_default) {
    if (list || by_default) abort();
    return d->present = there;
}
static HANDLE object(const wchar_t *name, int flags, int *existed) {
    char path[1200];
    char *text = narrow(name);
    if (strncmp(text, "Global\\", 7) || strchr(text + 7, '\\')) abort();
    snprintf(path, sizeof path, "/tmp/makoto-objects-%u", (unsigned)getuid());
    mkdir(path, 0700);
    // Windows does this in one step. The second lock below gives up the first
    // for a moment, so one program at a time comes here.
    size_t n = strlen(path);
    snprintf(path + n, sizeof path - n, "/guard");
    int guard = open(path, O_RDWR | O_CREAT | O_CLOEXEC, 0600);
    if (guard < 0 || flock(guard, LOCK_EX)) abort();
    snprintf(path + n, sizeof path - n, "/%s", text + 7);
    free(text);
    int fd = open(path, flags | O_CLOEXEC, 0600);
    if (fd < 0) { failed(); close(guard); return NULL; }
    *existed = flock(fd, LOCK_EX | LOCK_NB) != 0;
    if (flock(fd, LOCK_SH)) abort();
    close(guard);
    return handle(fd);
}
HANDLE CreateEventW(SECURITY_ATTRIBUTES *s, BOOL manual, BOOL set, const wchar_t *name) {
    int existed;
    SECURITY_DESCRIPTOR *d = s->lpSecurityDescriptor;
    if (!manual || set || s->bInheritHandle || !d->present) abort();
    HANDLE h = object(name, O_RDWR | O_CREAT, &existed);
    if (h) last = existed ? 183 : 0;
    return h;
}
HANDLE OpenEventW(DWORD access, BOOL inherit, const wchar_t *name) {
    int existed;
    if (access != SYNCHRONIZE || inherit) abort();
    HANDLE h = object(name, O_RDWR, &existed);
    if (h && !existed) { close(number(h)); fail(2); return NULL; }
    return h;
}

// The NT calls. A status is made from the Windows error that it stands for.
static NTSTATUS status(DWORD code) { return (NTSTATUS)(0xe0000000 | code); }
ULONG RtlNtStatusToDosError(NTSTATUS s) { return (ULONG)s & 0xffff; }

NTSTATUS NtCreateFile(HANDLE *out, DWORD access, OBJECT_ATTRIBUTES *o, IO_STATUS_BLOCK *io, LARGE_INTEGER *size, ULONG attrs,
                      ULONG share, ULONG how, ULONG options, void *ea, ULONG ea_size) {
    (void)io, (void)attrs;
    if (size || ea || ea_size || !(options & 0x200000) || !(options & 0x20) || !(options & 0x4000)) abort();
    if (!is_file(o->RootDirectory)) return status(6);
    wchar_t text[1024];
    size_t n = o->ObjectName->Length / 2u;
    memcpy(text, o->ObjectName->Buffer, n * 2);
    text[n] = 0;
    for (size_t i = 0; i < n; i++) if (text[i] == '/' || text[i] == '\\') return status(123);
    char *name = narrow(text);
    int dir = number(o->RootDirectory), fd = -1;
    struct stat st;
    int there;
    NTSTATUS rc;
    // Another program can make the name between the two looks at it.
again:
    rc = 0;
    there = !fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW);
    if (!there && errno != ENOENT) rc = status(code_of(errno));
    else if (there && how == 2) rc = status(183);
    else if (!there && how == 1) rc = status(2);
    else if (there && options & 1 && !S_ISDIR(st.st_mode)) rc = status(267);
    else if (!there && options & 1) {
        if (!mkdirat(dir, name, 0755)) fd = openat(dir, name, O_RDONLY | O_DIRECTORY);
        else if (errno == EEXIST && how == 3) goto again;
        else rc = status(code_of(errno));
    } else if (there && S_ISLNK(st.st_mode)) fd = openat(dir, name, O_RDONLY | O_SYMLINK);
    else fd = openat(dir, name, (there && S_ISDIR(st.st_mode) ? O_RDONLY : how_to_open(access)) | O_NONBLOCK | (there ? 0 : O_CREAT | O_EXCL), 0644);
    if (fd < 0 && !rc && !there && errno == EEXIST && how == 3) goto again;
    free(name);
    if (rc) return rc;
    HANDLE h = keep(fd, access, share);
    if (h == INVALID_HANDLE_VALUE) return status(last);
    *out = h;
    return 0;
}

// Whether something below this directory is open in this program.
static int in_use(const char *path) {
    char other[1024];
    size_t n = strlen(path);
    for (int i = 0; i < FILES; i++)
        if (rights[i].open && own_path(i, other) && !strncmp(other, path, n) && other[n] == '/') return 1;
    return 0;
}

NTSTATUS NtSetInformationFile(HANDLE h, IO_STATUS_BLOCK *io, void *data, ULONG size, int what) {
    char from[1024], to[2048];
    struct stat st;
    int fd = number(h);
    (void)io;
    if (!is_file(h) || !own_path(fd, from) || fstat(fd, &st)) return status(6);
    if (what == 64) {
        if (size != 4 || *(DWORD *)data != 0x13) abort();
        if (!(rights[fd].access & DELETE)) return status(5);
        return (S_ISDIR(st.st_mode) ? rmdir(from) : unlink(from)) ? status(code_of(errno)) : 0;
    }
    if (what != 65 && what != 11) abort();
    const target *t = data;
    if (offsetof(target, name) + t->bytes > size || !is_file(t->root) || !own_path(number(t->root), to)) return status(87);
    wchar_t text[1024];
    memcpy(text, t->name, t->bytes);
    text[t->bytes / 2] = 0;
    char *name = narrow(text);
    if (!strcmp(to, "/")) to[0] = 0;
    snprintf(to + strlen(to), sizeof to - strlen(to), "/%s", name);
    free(name);
    if (what == 11) return t->flags ? (abort(), 0) : link(from, to) ? status(code_of(errno)) : 0;
    if (!(rights[fd].access & DELETE)) return status(5);
    if (S_ISDIR(st.st_mode) && in_use(from)) return status(5);
    if (t->flags != 2 && t->flags != 3) abort();
    struct stat old;
    if (!lstat(to, &old)) {
        // A directory is never replaced, nor a file against its sharing.
        if (t->flags == 3 && S_ISDIR(old.st_mode)) return status(5);
        if (t->flags == 3 && !shares(&old, DELETE, 7)) return status(last);
    }
    return renamex_np(from, to, t->flags == 2 ? RENAME_EXCL : 0) ? status(code_of(errno)) : 0;
}

typedef struct { DWORD size, major, minor, build, platform; wchar_t pack[128]; } version;
NTSTATUS RtlGetVersion(version *v) { v->major = 10; v->minor = 0; v->build = 26100; return 0; }

NTSTATUS BCryptGenRandom(void *a, UCHAR *out, ULONG n, ULONG flags) {
    if (a || flags != 2 || n > 256) abort();
    return getentropy(out, n) ? -1 : 0;
}

// Text and the environment. PATH has the form of Windows.
int CompareStringOrdinal(const wchar_t *a, int n, const wchar_t *b, int m, BOOL same_case) {
    for (int i = 0; i < n && i < m; i++) {
        int x = a[i], y = b[i];
        if (same_case && x >= 'a' && x <= 'z') x -= 32;
        if (same_case && y >= 'a' && y <= 'z') y -= 32;
        if (x != y) return x < y ? 1 : 3;
    }
    return n < m ? 1 : n > m ? 3 : 2;
}

// NAME=/a:/b as NAME=C:\a;C:\b, as the shell of Git for Windows gives it.
static wchar_t *variable(const char *entry) {
    if (strncmp(entry, "PATH=", 5)) return widen(entry);
    char *out = calloc(1, strlen(entry) * 4 + 8), *at = out + 5;
    strcpy(out, "PATH=");
    for (const char *p = entry + 5; *p; p++) {
        if (*p == '/' && (p == entry + 5 || p[-1] == ':')) { *at++ = 'C'; *at++ = ':'; }
        *at++ = *p == ':' ? ';' : *p == '/' ? '\\' : *p;
    }
    wchar_t *wide = widen(out);
    free(out);
    return wide;
}

wchar_t *GetEnvironmentStringsW(void) {
    char **env = *_NSGetEnviron();
    size_t n = 64, at = 0;
    for (char **p = env; *p; p++) n += strlen(*p) * 4 + 8;
    wchar_t *out = calloc(n, 2);
    // Windows keeps such an entry for each drive.
    wchar_t *drive = widen("=C:=C:\\");
    memcpy(out, drive, 7 * 2);
    free(drive);
    at = 8;
    for (char **p = env; *p; p++) {
        wchar_t *one = variable(*p);
        size_t size = stand_in_length(one) + 1;
        memcpy(out + at, one, size * 2);
        at += size;
        free(one);
    }
    return out;
}
BOOL FreeEnvironmentStringsW(wchar_t *p) { free(p); return 1; }

DWORD GetEnvironmentVariableW(const wchar_t *name, wchar_t *out, DWORD cap) {
    char **env = *_NSGetEnviron();
    int n = (int)stand_in_length(name);
    for (char **p = env; *p; p++) {
        wchar_t *one = variable(*p);
        DWORD size = (DWORD)stand_in_length(one);
        if ((int)size > n && one[n] == '=' && CompareStringOrdinal(one, n, name, n, 1) == 2) {
            size -= (DWORD)n + 1;
            if (size < cap) memcpy(out, one + n + 1, ((size_t)size + 1) * 2);
            free(one);
            last = 0;
            return size < cap ? size : size + 1;
        }
        free(one);
    }
    return (DWORD)fail(203);
}

// Programs.
HANDLE GetStdHandle(DWORD which) { return handle((int)(-10 - (int)which)); }
BOOL GetConsoleMode(HANDLE h, DWORD *mode) { *mode = 0; return is_file(h) && isatty(number(h)); }
UINT GetConsoleOutputCP(void) { return 65001; }
BOOL SetConsoleOutputCP(UINT page) { return page == 65001; }
HANDLE GetCurrentProcess(void) { return INVALID_HANDLE_VALUE; }
DWORD GetCurrentProcessId(void) { return (DWORD)getpid(); }

BOOL DuplicateHandle(HANDLE a, HANDLE from, HANDLE b, HANDLE *to, DWORD access, int inherit, DWORD options) {
    if (a != b || access || !inherit || options != 2) abort();
    int fd = dup(number(from));
    if (fd < 0) return failed();
    if (fd >= FILES) abort();
    rights[fd] = rights[number(from)];
    *to = handle(fd);
    return 1;
}

typedef struct { HANDLE handles[3]; } inherited;
BOOL InitializeProcThreadAttributeList(void *out, DWORD count, DWORD zero, size_t *size) {
    if (count != 1 || zero) abort();
    *size = sizeof(inherited);
    return out ? 1 : fail(122);
}
BOOL UpdateProcThreadAttribute(void *out, DWORD zero, uintptr_t what, void *value, size_t size, void *old, size_t *old_size) {
    if (zero || what != 0x20002 || size != sizeof(inherited) || old || old_size) abort();
    memcpy(out, value, size);
    return 1;
}
void DeleteProcThreadAttributeList(void *p) { (void)p; }

wchar_t **CommandLineToArgvW(const wchar_t *line, int *count) {
    size_t n = stand_in_length(line);
    wchar_t **out = calloc(n + 2, sizeof *out), *text = calloc(n * 2 + 2, 2);
    int found = 0;
    const wchar_t *p = line;
    // The name of the program has no escapes.
    out[found++] = text;
    if (*p == '"') { p++; while (*p && *p != '"') *text++ = *p++; if (*p) p++; }
    else while (*p && *p != ' ' && *p != '\t') *text++ = *p++;
    text++;
    for (;;) {
        while (*p == ' ' || *p == '\t') p++;
        if (!*p) break;
        out[found++] = text;
        int quoted = 0;
        while (*p && (quoted || (*p != ' ' && *p != '\t'))) {
            size_t slashes = 0;
            while (*p == '\\') { slashes++; p++; }
            if (*p == '"') {
                for (size_t i = 0; i < slashes / 2; i++) *text++ = '\\';
                if (slashes % 2) *text++ = '"'; else quoted = !quoted;
                p++;
            } else {
                for (size_t i = 0; i < slashes; i++) *text++ = '\\';
                if (*p && (quoted || (*p != ' ' && *p != '\t'))) *text++ = *p++;
            }
        }
        text++;
    }
    *count = found;
    return out;
}
HANDLE LocalFree(HANDLE h) { (void)h; return NULL; }

// The arguments as the shell of Git for Windows gives them: a path from the
// root, also behind the first '=', gets its drive.
wchar_t *GetCommandLineW(void) {
    char **argv = *_NSGetArgv(), *out = calloc(1, 4), *at;
    size_t n = 0;
    for (; *argv; argv++) {
        const char *word = *argv, *equals = strchr(word, '=');
        out = realloc(out, n + strlen(word) * 3 + 16);
        at = out + n;
        if (n) *at++ = ' ';
        *at++ = '"';
        if (word[0] == '/' && !getenv("STAND_IN_PLAIN")) { *at++ = 'C'; *at++ = ':'; }
        size_t slashes = 0;
        for (const char *p = word; *p; p++) {
            if (*p == '\\') slashes++;
            else { if (*p == '"') for (size_t i = 0; i <= slashes; i++) *at++ = '\\'; slashes = 0; }
            if (equals && word[0] == '-' && p == equals + 1 && *p == '/') { *at++ = 'C'; *at++ = ':'; }
            *at++ = *p;
        }
        while (slashes--) *at++ = '\\';
        *at++ = '"';
        *at = 0;
        n = (size_t)(at - out);
    }
    wchar_t *wide = widen(out);
    free(out);
    return wide;
}

BOOL CreateProcessW(const wchar_t *program, wchar_t *line, void *p, void *t, int inherit, DWORD flags, void *block, const wchar_t *cwd,
                    startup *s, process_made *made) {
    char name[1024], folder[1024];
    if (p || t || !inherit || flags != 0x80400 || s->size != sizeof *s || s->flags != 0x100 || !program) abort();
    if (!place(program, name, NULL) || (cwd && !place(cwd, folder, NULL))) return 0;
    const inherited *only = s->attributes;
    HANDLE three[3] = {s->input, s->output, s->errors};
    if (memcmp(only->handles, three, sizeof three)) abort();
    int count;
    wchar_t **words = CommandLineToArgvW(line, &count);
    char **argv = calloc((size_t)count + 1, sizeof *argv);
    for (int i = 0; i < count; i++) argv[i] = narrow(words[i]);
    size_t rows = 0;
    for (wchar_t *e = block; *e; e += stand_in_length(e) + 1) rows++;
    char **env = calloc(rows + 1, sizeof *env);
    rows = 0;
    for (wchar_t *e = block; *e; e += stand_in_length(e) + 1) {
        char *one = narrow(e);
        if (*one == '=') continue;
        if (!strncmp(one, "PATH=", 5)) {
            char *to = one + 5;
            for (char *q = one + 5; *q; q++) {
                if (q[1] == ':' && q[2] == '\\') { q++; continue; }
                *to++ = *q == ';' ? ':' : *q == '\\' ? '/' : *q;
            }
            *to = 0;
        }
        env[rows++] = one;
    }
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    for (int i = 0; i < 3; i++) posix_spawn_file_actions_adddup2(&actions, number(three[i]), i);
    // Nothing but the three streams reaches the program.
    for (int i = 3; i < 256; i++) if (fcntl(i, F_GETFD) == 0) posix_spawn_file_actions_addclose(&actions, i);
    if (cwd) posix_spawn_file_actions_addchdir_np(&actions, folder);
    pid_t pid;
    int rc = posix_spawn(&pid, name, &actions, NULL, argv, env);
    posix_spawn_file_actions_destroy(&actions);
    if (rc) return fail(rc == ENOEXEC || rc == EACCES ? 193 : code_of(rc));
    int k = 0;
    while (k < child_count && children[k].pid) k++;
    if (k == 256) abort();
    if (k == child_count) child_count++;
    children[k].pid = pid;
    children[k].done = 0;
    made->process = (HANDLE)(intptr_t)(PROCESSES + k);
    made->thread = (HANDLE)(intptr_t)THREAD;
    made->pid = (DWORD)pid;
    return 1;
}

static pthread_t started;
static unsigned (*body)(void *);
static unsigned ended;
static void *enter(void *data) { ended = body(data); return NULL; }
uintptr_t _beginthreadex(void *a, unsigned stack, unsigned (*f)(void *), void *data, unsigned flags, unsigned *id) {
    if (a || id || flags != 0x10000) abort();
    pthread_attr_t set;
    pthread_attr_init(&set);
    pthread_attr_setstacksize(&set, stack);
    body = f;
    return pthread_create(&started, &set, enter, data) ? 0 : THREAD;
}
BOOL GetExitCodeThread(HANDLE h, DWORD *code) { (void)h; *code = ended; return 1; }

DWORD WaitForSingleObject(HANDLE h, DWORD ms) {
    if ((intptr_t)h == THREAD) return (DWORD)pthread_join(started, NULL);
    int k = (int)((intptr_t)h - PROCESSES);
    if (k < 0 || k >= child_count) abort();
    struct timespec nap = {0, 1000000};
    for (uint64_t waited = 0;; waited++) {
        if (children[k].done) return 0;
        pid_t got = waitpid(children[k].pid, &children[k].status, ms == UINT32_MAX ? 0 : WNOHANG);
        if (got == children[k].pid) { children[k].done = 1; return 0; }
        if (got < 0 && errno != EINTR) abort();
        if (waited >= ms && ms != UINT32_MAX) return 258;
        nanosleep(&nap, NULL);
    }
}
BOOL GetExitCodeProcess(HANDLE h, DWORD *code) {
    int k = (int)((intptr_t)h - PROCESSES), s = children[k].status;
    *code = WIFEXITED(s) ? (DWORD)WEXITSTATUS(s) : 0xc0000000 | (DWORD)WTERMSIG(s);
    children[k].pid = 0;
    return 1;
}
BOOL TerminateProcess(HANDLE h, unsigned code) {
    (void)code;
    return !kill(children[(intptr_t)h - PROCESSES].pid, SIGKILL);
}

typedef struct { uint16_t a, b; DWORD page; void *low, *high; uintptr_t mask; DWORD processors, type, granularity; uint16_t level, revision; } machine;
void GetSystemInfo(machine *m) { memset(m, 0, sizeof *m); m->processors = (DWORD)sysconf(_SC_NPROCESSORS_ONLN); }

DWORD FormatMessageW(DWORD flags, const void *from, DWORD code, DWORD language, wchar_t *out, DWORD cap, void *args) {
    char text[80] = "The system cannot find the file specified.\r\n";
    if (flags != 0x1200 || from || language || args) abort();
    if (code != 2) snprintf(text, sizeof text, "Windows error %u.\r\n", code);
    return give(text, out, cap);
}

// Time.
void Sleep(DWORD ms) { struct timespec t = {ms / 1000, (long)(ms % 1000) * 1000000}; nanosleep(&t, NULL); }
void GetSystemTimePreciseAsFileTime(FILETIME *t) {
    struct timespec now;
    clock_gettime(CLOCK_REALTIME, &now);
    int64_t n = ticks(now);
    t->dwLowDateTime = (DWORD)n;
    t->dwHighDateTime = (DWORD)((uint64_t)n >> 32);
}
BOOL QueryPerformanceFrequency(LARGE_INTEGER *n) { n->QuadPart = 1000000000; return 1; }
BOOL QueryPerformanceCounter(LARGE_INTEGER *n) { n->QuadPart = (int64_t)clock_gettime_nsec_np(CLOCK_MONOTONIC); return 1; }

// The C runtime.
int _open_osfhandle(intptr_t h, int flags) { (void)flags; return (int)h - 1; }
intptr_t _get_osfhandle(int fd) { return fd + 1; }
int _close(int fd) { if (fd >= 0 && fd < FILES) rights[fd].open = 0; return close(fd); }
int _setmode(int fd, int mode) { (void)fd; return mode; }
int _fileno(FILE *f) { return fileno(f); }
FILE *_fdopen(int fd, const char *mode) { return fdopen(fd, mode); }
