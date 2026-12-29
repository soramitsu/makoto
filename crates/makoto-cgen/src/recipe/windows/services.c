/* Freestanding Windows services for the /2 recipes. The program object can
 * call only rt_abi functions. The linker and the PE reader share the same
 * per-DLL import lists. No system SDK, CRT or ambient include path is used. */
#include <stdbool.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <rt_abi.h>
#ifdef MAKOTO_WINDOWS_CRYPTO
#include "tls.h"
#endif

#define WIN __declspec(dllimport)
typedef unsigned long DWORD;
typedef unsigned short WCHAR;
typedef void *HANDLE;
_Static_assert(sizeof(DWORD) == 4 && sizeof(WCHAR) == 2 && sizeof(HANDLE) == 8,
               "Windows services require the 64-bit Windows ABI");

WIN int CloseHandle(HANDLE);
WIN DWORD GetLastError(void);
WIN WCHAR *GetCommandLineW(void);
WIN WCHAR **CommandLineToArgvW(const WCHAR *, int *);
WIN WCHAR *GetEnvironmentStringsW(void);
WIN int FreeEnvironmentStringsW(WCHAR *);
WIN int MultiByteToWideChar(unsigned, DWORD, const char *, int, WCHAR *, int);
WIN int WideCharToMultiByte(unsigned, DWORD, const WCHAR *, int, char *, int, const char *, int *);
WIN uint64_t GetTickCount64(void);
WIN int QueryPerformanceCounter(int64_t *);
WIN int QueryPerformanceFrequency(int64_t *);
WIN void GetSystemTimeAsFileTime(uint64_t *);
WIN long BCryptGenRandom(void *, uint8_t *, DWORD, DWORD);
WIN HANDLE LocalFree(HANDLE);

static size_t wide_len(const WCHAR *s) {
    size_t n = 0;
    while (s[n]) ++n;
    return n;
}
static char *utf8(const WCHAR *s, int n) {
    if (!n) return calloc(1, 1);
    int len = WideCharToMultiByte(65001, 0x80, s, n, NULL, 0, NULL, NULL);
    if (len <= 0) return NULL;
    char *bytes = calloc((size_t)len + 1, 1);
    if (bytes && WideCharToMultiByte(65001, 0x80, s, n, bytes, len, NULL, NULL) != len) {
        free(bytes);
        return NULL;
    }
    return bytes;
}
static size_t length(const char *s) {
    size_t n = 0;
    while (s[n]) ++n;
    return n;
}
static int arg_count;
static char **args;
static char *environment;
static size_t env_bytes;
static uint32_t max_handles = 65536;
static bool started;

void mk_rt_set_max_handles(uint32_t n) {
    if (started || n < 128 || n > 16777216) exit(1);
    max_handles = n;
}
void mk_os_init(int argc, char **argv) {
    if (started || argc < 0) exit(1);
    started = true;
    args = argv;
    arg_count = argc;
    // Keep one immutable UTF-8 snapshot, excluding Windows drive pseudo-variables.
    WCHAR *block = GetEnvironmentStringsW();
    if (!block) exit(1);
    size_t chars = 0;
    for (WCHAR *p = block; *p; p += wide_len(p) + 1) chars += wide_len(p) + 1;
    environment = calloc(chars + 1, 3);
    if (!environment) exit(1);
    for (WCHAR *p = block; *p; p += wide_len(p) + 1) {
        if (*p == '=') continue;
        char *entry = utf8(p, (int)wide_len(p));
        if (!entry) exit(1);
        size_t n = length(entry) + 1;
        memcpy(environment + env_bytes, entry, n);
        env_bytes += n;
        free(entry);
    }
    FreeEnvironmentStringsW(block);
}
int64_t mk_os_arg(uint64_t i, uint8_t *out, uint64_t cap) {
    if (i >= (uint64_t)arg_count) return -2;
    size_t n = length(args[i]);
    if (n > cap) return -105;
    if (n) memcpy(out, args[i], n);
    return (int64_t)n;
}
int64_t mk_os_env_get(const uint8_t *name, uint64_t n, uint8_t *out, uint64_t cap) {
    if (!n) return -22;
    for (size_t i = 0; i < n; i++) if (!name[i] || name[i] == '=') return -22;
    for (const char *p = environment; *p; p += length(p) + 1) {
        size_t len = length(p);
        if (len > n && p[n] == '=' && !memcmp(name, p, n)) {
            len -= n + 1;
            if (cap && len) memcpy(out, p + n + 1, len < cap ? len : cap);
            return (int64_t)len;
        }
    }
    return -2;
}
// Core-dump limits and dumpability are Linux process attributes (D-206).
int64_t mk_os_harden_process(void) { return -95; } // ENOTSUP
// Stop signals are POSIX; a Windows service stops through its control handler (D-215).
int64_t mk_os_signal_wait(uint32_t ms) { (void)ms; return -95; } // ENOTSUP
int64_t mk_vec_env_copy(uint8_t *out, uint64_t cap, uint64_t *len) {
    if (cap >= env_bytes) {
        if (env_bytes) memcpy(out, environment, env_bytes);
        *len = env_bytes;
    }
    return (int64_t)env_bytes;
}

int64_t mk_os_steady_ms(void) { return (int64_t)(GetTickCount64() & INT64_MAX); }
int64_t mk_os_steady_ns(void) {
    int64_t ticks, hz;
    if (!QueryPerformanceFrequency(&hz) || hz <= 0 || !QueryPerformanceCounter(&ticks)) return -5;
    if (ticks < 0 || hz > INT64_MAX / 1000000000) return -34;
    int64_t fraction = (ticks % hz) * 1000000000 / hz;
    if (ticks / hz > (INT64_MAX - fraction) / 1000000000) return -34;
    return (ticks / hz) * 1000000000 + fraction;
}
#define UNIX_EPOCH_TICKS UINT64_C(116444736000000000)
int64_t mk_os_unix_ms(void) {
    uint64_t ticks;
    GetSystemTimeAsFileTime(&ticks);
    return (int64_t)(ticks / 10000) - (int64_t)(UNIX_EPOCH_TICKS / 10000);
}
int64_t mk_os_unix_seconds(void) {
    uint64_t ticks;
    GetSystemTimeAsFileTime(&ticks);
    return (int64_t)(ticks / 10000000) - (int64_t)(UNIX_EPOCH_TICKS / 10000000);
}
int64_t mk_os_random(uint8_t *out, uint64_t cap, uint64_t n) {
    if (n > cap) return -22;
    while (n) {
        DWORD part = n > 1048576 ? 1048576 : (DWORD)n;
        if (BCryptGenRandom(NULL, out, part, 2) < 0) return -5;
        n -= part;
        out += part;
    }
    return 0;
}
int64_t mk_print_bytes(const uint8_t *p, uint64_t n) { return fwrite(p, 1, n, stdout) == n ? 0 : -5; }
int64_t mk_eprint_bytes(const uint8_t *p, uint64_t n) { return fwrite(p, 1, n, stderr) == n ? 0 : -5; }

void *mk_heap_alloc(uint64_t size, uint64_t align) {
    if (!align || align > 4096 || (align & (align - 1))) exit(1);
    if (align < sizeof(void *)) align = sizeof(void *);
    if (!size) size = 1;
    if (size > SIZE_MAX - align - sizeof(void *)) return NULL;
    void *base = calloc(1, size + align - 1 + sizeof(void *));
    if (!base) return NULL;
    uintptr_t address = ((uintptr_t)base + sizeof(void *) + align - 1) & ~(align - 1);
    ((void **)address)[-1] = base;
    return (void *)address;
}
void mk_heap_free(void *p, uint64_t size, uint64_t align) {
    (void)size;
    (void)align;
    if (p) free(((void **)p)[-1]);
}
void *mk_heap_realloc(void *p, uint64_t old, uint64_t size, uint64_t align) {
    void *q = mk_heap_alloc(size, align);
    if (p && q) {
        memcpy(q, p, old < size ? old : size);
        mk_heap_free(p, old, align);
    }
    return q;
}

#include <scheduler.h>

// Never reuse a public handle. Close removes it from lookup immediately,
// delaying OS teardown until the last in-flight call has released its slot.
enum { REGULAR = 1, DIRECTORY = 2, LOCKFILE = 4, STREAM = 8, LISTENER = 16 };
typedef struct slot slot;
struct slot {
    int64_t id;
    uintptr_t raw;
    unsigned kind, users, net_waiting;
    bool closed;
    mk_lock io_lock;
    uint64_t cursor; // regular files only, serialized by io_lock
    void *directory;
#ifdef MAKOTO_WINDOWS_CRYPTO
    mk_tls *tls;
    uint32_t timeout_ms;
#endif
    slot *next;
};
static mk_lock table_lock;
static slot *handles;
static uint32_t open_count;
static int64_t last_id;
static void close_socket(uintptr_t raw);
static int64_t discard(uintptr_t raw, unsigned kind) {
    if (kind & (LISTENER | STREAM)) close_socket(raw);
    else if (!CloseHandle((HANDLE)raw)) return -5;
    return 0;
}
#ifdef MAKOTO_WINDOWS_CRYPTO
static int64_t save_handle_timed(uintptr_t raw, unsigned kind, uint32_t timeout_ms) {
#else
static int64_t save_handle(uintptr_t raw, unsigned kind) {
#endif
    slot *s = calloc(1, sizeof *s);
    if (!s) { discard(raw, kind); return -12; }
    internal_lock(&table_lock);
    if (open_count >= max_handles || last_id == INT64_MAX) {
        mk_rt_unlock(&table_lock);
        free(s);
        discard(raw, kind);
        return -24;
    }
    int64_t id = ++last_id;
    s->id = id;
    s->kind = kind;
    s->raw = raw;
#ifdef MAKOTO_WINDOWS_CRYPTO
    s->timeout_ms = timeout_ms;
#endif
    s->next = handles;
    handles = s;
    open_count++;
    mk_rt_unlock(&table_lock);
    return id;
}
#ifdef MAKOTO_WINDOWS_CRYPTO
static int64_t save_handle(uintptr_t raw, unsigned kind) {
    return save_handle_timed(raw, kind, 0);
}
#endif
static slot *acquire(int64_t id, unsigned mask) {
    internal_lock(&table_lock);
    slot *s = handles;
    while (s && s->id != id) s = s->next;
    if (s && (s->kind & mask)) ++s->users;
    else s = NULL;
    mk_rt_unlock(&table_lock);
    return s;
}
static bool closing(slot *s) { return __atomic_load_n(&s->closed, __ATOMIC_ACQUIRE); }
static int64_t reclaim(slot *s) {
#ifdef MAKOTO_WINDOWS_CRYPTO
    // No user can still be inside SSL or a readiness wait.
    mk_tls_free(s->tls);
#endif
    int64_t result = discard(s->raw, s->kind);
    free(s->directory);
    free(s);
    return result;
}
static void release(slot *s) {
    internal_lock(&table_lock);
    bool done = !--s->users && closing(s);
    if (done) --open_count;
    mk_rt_unlock(&table_lock);
    if (done) (void)reclaim(s);
}
static int64_t close_handle(int64_t id, unsigned mask) {
    internal_lock(&table_lock);
    slot **link = &handles;
    while (*link && (*link)->id != id) link = &(*link)->next;
    slot *s = *link;
    if (!s || !(s->kind & mask)) { mk_rt_unlock(&table_lock); return -9; }
    *link = s->next;
    __atomic_store_n(&s->closed, true, __ATOMIC_RELEASE);
    bool done = !s->users;
    if (done) --open_count;
    mk_rt_unlock(&table_lock);
    return done ? reclaim(s) : 0;
}
int64_t mk_os_close(int64_t id) { return close_handle(id, ~0u); }

#include <fs.h>
#include <net.h>

extern int makoto_main(int, char **);
_Noreturn void makoto_service_entry(void) {
    int argc = 0;
    WCHAR **wide = CommandLineToArgvW(GetCommandLineW(), &argc);
    if (!wide || argc < 1) exit(1);
    char **argv = calloc((size_t)argc + 1, sizeof *argv);
    if (!argv) exit(1);
    for (int i = 0; i < argc; ++i) {
        argv[i] = utf8(wide[i], (int)wide_len(wide[i]));
        if (!argv[i]) exit(1);
    }
    LocalFree(wide);
    exit(makoto_main(argc, argv));
}
