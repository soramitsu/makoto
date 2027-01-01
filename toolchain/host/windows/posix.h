// The calls of the runtime that the compiler writes into every program, for
// Windows. The other headers in this directory take the place of those that
// Windows does not have, and include this one. posix.c has the functions.
// The script `cc` here builds a program with both.
//
// Paths are UTF-8 with either separator. A device, a named stream and a name
// that Windows would change are refused. An absolute path starts with a
// drive, a separator or a share. errno gets the numbers of Linux, which the
// sources compare and which <errno.h> has different here.
//
// Windows has no permission bits. A file is 0644, or 0755 with the stream
// that marks an executable source, and a directory is 0755. Every reparse
// point counts as a link.
#ifndef MAKOTO_WINDOWS_POSIX_H
#define MAKOTO_WINDOWS_POSIX_H
#ifndef _WIN32
#error "these headers are for Windows"
#endif
#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

// The numbers below 35 are the same.
#undef EDEADLK
#undef ENAMETOOLONG
#undef ENOSYS
#undef ENOTEMPTY
#undef ELOOP
#undef EOVERFLOW
#undef ENOTSUP
#undef ENOBUFS
#undef ECANCELED
#undef EWOULDBLOCK
#define EDEADLK 35
#define ENAMETOOLONG 36
#define ENOSYS 38
#define ENOTEMPTY 39
#define ELOOP 40
#define EOVERFLOW 75
#define ENOTSUP 95
#define ENOBUFS 105
#define ECANCELED 125
#define EWOULDBLOCK EAGAIN

// <fcntl.h> and <sys/file.h>.
#undef O_RDONLY
#undef O_WRONLY
#undef O_RDWR
#undef O_CREAT
#undef O_EXCL
#undef O_NONBLOCK
#undef O_NOFOLLOW
#undef O_CLOEXEC
#undef O_DIRECTORY
#undef AT_SYMLINK_NOFOLLOW
#undef LOCK_SH
#undef LOCK_EX
#undef LOCK_NB
#define O_RDONLY 0
#define O_WRONLY 1
#define O_RDWR 2
#define O_CREAT 0x100
#define O_EXCL 0x400
#define O_DIRECTORY 0x10000
// Always so here.
#define O_NONBLOCK 0
#define O_NOFOLLOW 0
#define O_CLOEXEC 0
#define AT_SYMLINK_NOFOLLOW 0
#define LOCK_SH 1
#define LOCK_EX 2
#define LOCK_NB 4
int posix_open(const char *name, int flags, int mode);
int posix_open_root(const char *name, int flags);
int posix_openat(int dir, const char *name, int flags);
int posix_flock(int fd, int how);
// A path with three arguments, or the root of a walk with two.
#define POSIX_FOURTH(a, b, c, d, ...) d
#define open(...) POSIX_FOURTH(__VA_ARGS__, posix_open, posix_open_root, 0)(__VA_ARGS__)
#define openat(dir, name, flags) posix_openat(dir, name, flags)
#define flock(fd, how) posix_flock(fd, how)

// The walk of the runtime takes one component after the other from "/". An
// absolute path here gets the drive as its first component: /C:/a. These
// macros put that in front of the runtime's own check of the path, which
// tells its definition from its one call by the first word in parentheses.
bool posix_from_root(char *name);
#define path_valid(a) POSIX_WALK_##a)
#define POSIX_WALK_const path_is_plain(const
#define POSIX_WALK_name (posix_from_root(name) && path_is_plain(name)

// <sys/stat.h>.
#undef S_ISREG
#undef S_ISLNK
#undef S_ISDIR
#define S_ISREG(mode) (((mode) & 0170000) == 0100000)
#define S_ISLNK(mode) (((mode) & 0170000) == 0120000)
#define S_ISDIR(mode) (((mode) & 0170000) == 0040000)
struct stat {
    uint32_t st_mode, st_uid, st_gid, st_nlink;
    uint64_t st_dev, st_ino, st_size;
    struct timespec st_mtim, st_ctim;
};
int posix_fstat(int fd, struct stat *st);
int posix_fstatat(int dir, const char *name, struct stat *st);
int posix_mkdir(const char *name);
#define fstat(fd, st) posix_fstat(fd, st)
#define fstatat(dir, name, st, flags) posix_fstatat(dir, name, st)
#define mkdir(name, mode) posix_mkdir(name)

// <dirent.h>.
struct dirent { char d_name[1024]; };
typedef struct posix_dir DIR;
DIR *posix_fdopendir(int fd);
struct dirent *posix_readdir(DIR *dir);
int posix_closedir(DIR *dir);
int posix_dirfd(DIR *dir);
#define fdopendir(fd) posix_fdopendir(fd)
#define readdir(dir) posix_readdir(dir)
#define closedir(dir) posix_closedir(dir)
#define dirfd(dir) posix_dirfd(dir)

// <unistd.h>, and the parts of <stdio.h> and <stdlib.h> that differ.
int64_t posix_read(int fd, void *out, size_t n);
int64_t posix_write(int fd, const void *data, size_t n);
int64_t posix_pread(int fd, void *out, size_t n, int64_t at);
int posix_fsync(int fd);
int posix_close(int fd);
int posix_fclose(FILE *file);
int posix_unlink(const char *name);
int posix_link(const char *from, const char *to);
int posix_fileno(FILE *file);
FILE *posix_fdopen(int fd, const char *mode);
FILE *posix_tmpfile(void);
char ***posix_environ(void);
#undef ssize_t
#undef off_t
#undef environ
#define ssize_t int64_t
#define off_t int64_t
#define read(fd, out, n) posix_read(fd, out, n)
#define write(fd, data, n) posix_write(fd, data, n)
#define pread(fd, out, n, at) posix_pread(fd, out, n, at)
#define fsync(fd) posix_fsync(fd)
#define close(fd) posix_close(fd)
#define fclose(file) posix_fclose(file)
#define unlink(name) posix_unlink(name)
#define link(from, to) posix_link(from, to)
#define fileno(file) posix_fileno(file)
#define fdopen(fd, mode) posix_fdopen(fd, mode)
#define tmpfile() posix_tmpfile()
#define environ (*posix_environ())
#define geteuid() 0u
#define getegid() 0u

// <sys/random.h> and <time.h>.
int posix_getentropy(void *out, size_t n);
int posix_clock_gettime(int id, struct timespec *t);
int posix_nanosleep(const struct timespec *wait, struct timespec *left);
#undef CLOCK_REALTIME
#undef CLOCK_MONOTONIC
#undef clockid_t
#define CLOCK_REALTIME 0
#define CLOCK_MONOTONIC 1
#define clockid_t int
#define getentropy(out, n) posix_getentropy(out, n)
#define clock_gettime(id, t) posix_clock_gettime(id, t)
#define nanosleep(wait, left) posix_nanosleep(wait, left)

// posix.c has the entry point. It passes the arguments on as UTF-8.
int posix_main(int argc, char **argv);
#define main(...) posix_main(__VA_ARGS__)

// What host_windows.h shares with posix.c. An error is a negative number.
#ifdef MAKOTO_WINDOWS_STAND_IN  // where long has 64 bits
typedef uint32_t win_dword;
typedef int32_t win_long;
#else
typedef unsigned long win_dword;
typedef long win_long;
#endif
typedef struct { win_dword attributes, times[6], volume, size_hi, size_lo, links, index_hi, index_lo; } win_info;
// `text` is a whole path that Windows takes as it stands.
typedef struct { wchar_t *text; bool share; } win_path;
enum { WIN_FILE, WIN_DIRECTORY, WIN_LINK };
int win_number(win_dword code);
win_dword win_code(int number);
int win_error(void);
int win_status(win_long status);
wchar_t *win_wide(const uint8_t *text, uint64_t n, size_t room, int *error);
int win_whole(const uint8_t *path, uint64_t n, win_path *out);
wchar_t *win_below(const win_path *path);
bool win_component(const wchar_t *name, size_t n);
void *win_open(const wchar_t *path, win_dword access, win_dword share, win_dword how, win_dword flags);
int win_at(void *dir, const wchar_t *text, size_t n, win_dword access, win_dword share, win_dword how,
           win_dword options, void **out);
int win_kind(void *h, win_info *info);
int win_facts(void *h, struct stat *st);
int win_mkdir(const wchar_t *path);
int win_delete(void *h);
int win_lock(void *h, bool alone, bool wait);
void win_unlock(void *h);
// The stream that marks an executable source file.
wchar_t *win_mark(void *h);
bool win_unmarked(win_dword code);
int win_descriptor(void *h, bool writes);
#endif
