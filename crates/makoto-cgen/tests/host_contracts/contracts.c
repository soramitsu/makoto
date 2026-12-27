/* The host-contract conformance suite (Kotowari 04 §9.12, plan lane L10b): every mk_os_*
 * entry point is called with random arguments, windows outside the buffer, forged, closed,
 * wrong-kind and busy handles, and canary bytes around and inside each lent buffer. After
 * every call it checks H2 (the result lies in [-4095, -1] or the row's success range) and
 * H3 (bytes outside the row's window are unchanged), and for invalid arguments H1 (nothing
 * at all is written). Crypto rows also get known-answer vectors and the H4 double call.
 * This is evidence for trusted code, not proof.
 *
 * usage: contracts thread|tasks [GROUP...]
 *   thread: no task runtime (mk_rt_main with task_stack_kib 0), max_handles 128
 *   tasks:  4 workers; adds busy handles, close/accept/recv races and cancellation
 *   GROUP:  run only the named groups (see root), to rerun one in isolation
 * MK_CONTRACT_STACK_KIB overrides the task stack size of tasks mode.
 * Built with MK_OPENSSL, MK_TLS and MK_RT_TESTING (allocation failure injection).
 *
 * The suite stays on this machine: sockets are loopback, and every host name it resolves
 * is a numeric address, `localhost`, or a name no DNS query can carry. */
#include "../runtime/check.h"

#include <arpa/inet.h>
#include <fcntl.h>
#include <ftw.h>
#include <limits.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#if defined(__linux__)
#include <sys/prctl.h>
#endif
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>

uint64_t mk_rt_test_fail_alloc(uint64_t index, bool persistent, unsigned classes);
enum { ALLOC_HEAP = 1, ALLOC_SPAWN = 2, ALLOC_INTERNAL = 4, ALLOC_ALL = 7 };

static bool tasks_mode;
static uint64_t seed = 0x5EED;
static char dir_path[512];
static const uint64_t SLACK_MS = 120000;
static uint64_t now_ms(void) { return (uint64_t)mk_os_steady_ms(); }

/* --- canaried buffers ----------------------------------------------------------------- */

enum { GUARD = 64 };
typedef struct { uint8_t *mem, *copy, *buf; uint64_t len; } lent;

static lent lent_new(uint64_t len) {
    lent b = {malloc(len + 2 * GUARD), malloc(len + 2 * GUARD), NULL, len};
    CHECK(b.mem && b.copy);
    for (uint64_t i = 0; i < len + 2 * GUARD; ++i) b.mem[i] = (uint8_t)rng_next(&seed);
    memcpy(b.copy, b.mem, len + 2 * GUARD);
    b.buf = b.mem + GUARD;
    return b;
}

/* H3: only [a, b) of the slice may differ; a = b means nothing may. */
static void lent_check(const lent *b, uint64_t a, uint64_t e, const char *row) {
    for (uint64_t i = 0; i < b->len + 2 * GUARD; ++i) {
        bool inside = i >= GUARD + a && i < GUARD + e;
        if (!inside && b->mem[i] != b->copy[i]) {
            fprintf(stderr, "%s: byte %lld outside the window [%llu, %llu) changed\n", row,
                    (long long)i - GUARD, (unsigned long long)a, (unsigned long long)e);
            abort();
        }
    }
}

static void lent_free(lent *b) {
    free(b->mem);
    free(b->copy);
}

/* H2 */
static void range(int64_t rc, int64_t lo, int64_t hi, const char *row) {
    if (!((rc >= -4095 && rc <= -1) || (rc >= lo && rc <= hi))) {
        fprintf(stderr, "%s: result %lld outside [-4095, -1] and [%lld, %lld]\n", row,
                (long long)rc, (long long)lo, (long long)hi);
        abort();
    }
}

static uint64_t pick_len(void) {
    static const uint64_t lens[] = {0, 1, 2, 7, 16, 63, 64, 65, 255, 256, 1000, 4096};
    return lens[rng_next(&seed) % (sizeof lens / sizeof lens[0])];
}

/* A count or offset: usually inside [0, limit], sometimes far outside. */
static uint64_t pick_count(uint64_t limit) {
    switch (rng_next(&seed) % 8) {
        case 0: return limit + 1 + rng_next(&seed) % 4;
        case 1: return UINT64_MAX - rng_next(&seed) % 4;
        case 2: return (uint64_t)INT64_MAX + rng_next(&seed) % 4;
        case 3: return 0;
        default: return limit ? rng_next(&seed) % (limit + 1) : 0;
    }
}

/* A used-prefix count that is never valid for a slice of length `cap`, nor for a name. */
static uint64_t pick_bad_count(uint64_t cap) {
    switch (rng_next(&seed) % 3) {
        case 0: return 0;
        case 1: return cap + 1 + rng_next(&seed) % 4;
        default: return UINT64_MAX - rng_next(&seed) % 4;
    }
}

/* Handles that must be refused with -EBADF. */
static int64_t forged(int64_t valid) {
    switch (rng_next(&seed) % 7) {
        case 0: return 0;
        case 1: return -1 - (int64_t)(rng_next(&seed) % 1000);
        case 2: return INT64_MIN;
        case 3: return INT64_MAX;
        case 4: return valid + ((int64_t)1 << 24); /* a later generation of the same slot */
        case 5: return valid ^ 1;                  /* another slot */
        default: return (int64_t)(rng_next(&seed) >> 1) | 1;
    }
}

static void make_path(char *out, size_t cap, const char *name) {
    CHECK((size_t)snprintf(out, cap, "%s/%s", dir_path, name) < cap);
}

static int64_t open_path(const char *path, uint8_t mode) {
    return mk_os_open((const uint8_t *)path, strlen(path), strlen(path), mode);
}

/* --- env ------------------------------------------------------------------------------ */

static int saved_argc;
static char **saved_argv;

static void rows_env(void) {
    for (int k = 0; k < 400; ++k) {
        uint64_t len = pick_len();
        lent out = lent_new(len);
        uint64_t i = rng_next(&seed) % 2 ? rng_next(&seed) % ((uint64_t)saved_argc + 2) : rng_next(&seed);
        int64_t rc = mk_os_arg(i, out.buf, len);
        range(rc, 0, (int64_t)len, "os_arg");
        if (i >= (uint64_t)saved_argc) CHECK_EQ(rc, -ENOENT);
        if (rc >= 0) CHECK(!memcmp(out.buf, saved_argv[i], (size_t)rc) && strlen(saved_argv[i]) == (size_t)rc);
        lent_check(&out, 0, rc >= 0 ? len : 0, "os_arg");
        lent_free(&out);
    }
    static const char *names[] = {"MK_CONTRACT_VALUE", "MK_CONTRACT_EMPTY", "MK_CONTRACT_UNSET",
                                  "", "MK_CONTRACT_VALUE=", "A=B", "PATH"};
    for (int k = 0; k < 400; ++k) {
        const char *name = names[rng_next(&seed) % 7];
        uint8_t raw[64];
        size_t nlen = strlen(name);
        memcpy(raw, name, nlen);
        if (k % 13 == 0 && nlen) raw[nlen / 2] = 0; /* an interior NUL */
        uint64_t len = pick_len();
        lent out = lent_new(len);
        int64_t rc = mk_os_env_get(raw, nlen, out.buf, len);
        range(rc, 0, INT64_MAX, "os_env_get");
        const char *want = memchr(raw, 0, nlen) || !nlen || memchr(raw, '=', nlen) ? NULL : getenv(name);
        if (!nlen || memchr(raw, 0, nlen) || memchr(raw, '=', nlen)) CHECK_EQ(rc, -EINVAL);
        else if (!want) CHECK_EQ(rc, -ENOENT);
        else {
            CHECK_EQ(rc, (int64_t)strlen(want));
            uint64_t n = (uint64_t)rc < len ? (uint64_t)rc : len;
            CHECK(!memcmp(out.buf, want, n));
        }
        lent_check(&out, 0, rc >= 0 ? len : 0, "os_env_get");
        lent_free(&out);
    }
    note("env rows: os_arg, os_env_get");
}

/* --- fs ------------------------------------------------------------------------------- */

static int64_t make_file(const char *name, const char *content) {
    char path[600];
    make_path(path, sizeof path, name);
    unlink(path);
    int64_t h = open_path(path, 5);
    CHECK(h >= 1);
    if (content) CHECK_EQ(mk_os_write(h, (const uint8_t *)content, strlen(content), 0, strlen(content)), (int64_t)strlen(content));
    return h;
}

static void rows_open_paths(void) {
    char path[600];
    make_path(path, sizeof path, "row-open");
    unlink(path);
    for (int k = 0; k < 300; ++k) {
        uint64_t cap = strlen(path) + 8;
        lent in = lent_new(cap);
        memcpy(in.buf, path, strlen(path));
        memcpy(in.copy + GUARD, path, strlen(path));
        uint64_t n = rng_next(&seed) % 3 ? strlen(path) : pick_count(cap);
        uint8_t mode = (uint8_t)(rng_next(&seed) % 4 ? rng_next(&seed) % 6 : rng_next(&seed));
        if (k % 17 == 0 && n > 2 && n <= cap) in.buf[1] = in.copy[GUARD + 1] = 0;
        int64_t rc = mk_os_open(in.buf, cap, n, mode);
        range(rc, 1, INT64_MAX, "os_open");
        if (n == 0 || n > cap || mode > 7) CHECK_EQ(rc, -EINVAL);
        lent_check(&in, 0, 0, "os_open (input)");
        if (rc >= 1) CHECK_EQ(mk_os_close(rc), 0);
        if (n == strlen(path)) unlink(path);
        lent_free(&in);
    }
    int64_t h;
    CHECK_EQ(open_path("/nonexistent-dir-mk/x", 0), -ENOENT);
    char big[PATH_MAX + 10];
    memset(big, 'a', sizeof big);
    CHECK_EQ(mk_os_open((const uint8_t *)big, sizeof big, sizeof big, 0), -ENAMETOOLONG);
    make_path(path, sizeof path, "row-sym");
    unlink(path);
    CHECK(symlink("/etc/hosts", path) == 0);
    CHECK(open_path(path, 0) < 0); /* O_NOFOLLOW */
    unlink(path);
    make_path(path, sizeof path, "row-lock");
    unlink(path);
    h = open_path(path, 3);
    CHECK(h >= 1);
    CHECK(open_path(path, 3) < 0); /* exclusively locked */
    CHECK_EQ(mk_os_close(h), 0);
    h = open_path(path, 3);
    CHECK(h >= 1);
    CHECK_EQ(mk_os_close(h), 0);
    chmod(path, 0644);
    CHECK_EQ(open_path(path, 4), -EACCES); /* not owner-only */
    chmod(path, 0600);
    h = open_path(path, 4);
    CHECK(h >= 1);
    CHECK_EQ(mk_os_close(h), 0);
    CHECK_EQ(open_path(dir_path, 0), -EINVAL); /* a directory is not a file */
    unlink(path);

    for (int k = 0; k < 200; ++k) {
        char a[600], b[600];
        make_path(a, sizeof a, "row-dir");
        make_path(b, sizeof b, "row-dir-link");
        rmdir(a);
        unlink(b);
        uint64_t n = k % 4 ? strlen(a) : pick_count(strlen(a));
        int64_t rc = mk_os_mkdir((const uint8_t *)a, strlen(a), n);
        range(rc, 0, 0, "os_mkdir");
        if (n == 0 || n > strlen(a)) CHECK_EQ(rc, -EINVAL);
        if (n == strlen(a)) {
            CHECK_EQ(rc, 0);
            CHECK_EQ(mk_os_mkdir((const uint8_t *)a, strlen(a), n), -EEXIST);
            rmdir(a);
        }
        int64_t f = make_file("row-link-src", "x");
        CHECK_EQ(mk_os_close(f), 0);
        make_path(a, sizeof a, "row-link-src");
        uint64_t m = k % 4 ? strlen(b) : pick_count(strlen(b));
        rc = mk_os_link((const uint8_t *)a, strlen(a), strlen(a), (const uint8_t *)b, strlen(b), m);
        range(rc, 0, 0, "os_link");
        if (m == 0 || m > strlen(b)) CHECK_EQ(rc, -EINVAL);
        rc = mk_os_unlink((const uint8_t *)b, strlen(b), m);
        range(rc, 0, 0, "os_unlink");
        if (m == strlen(b)) CHECK_EQ(rc, 0);
        CHECK_EQ(mk_os_unlink((const uint8_t *)a, strlen(a), strlen(a)), 0);
        CHECK_EQ(mk_os_unlink((const uint8_t *)a, strlen(a), strlen(a)), -ENOENT);
    }
    note("fs rows: os_open modes and paths, os_mkdir, os_link, os_unlink");
}

static int64_t wrong_kinds[8];
static int wrong_count;

static void rows_file_io(void) {
    static const char text[] = "the quick brown fox jumps over the lazy dog";
    int64_t f = make_file("row-io", text), fw = make_file("row-io-writes", NULL);
    int64_t stale = make_file("row-stale", NULL);
    CHECK_EQ(mk_os_close(stale), 0);
    uint64_t size = sizeof text - 1;
    for (int k = 0; k < 1500; ++k) {
        uint64_t len = pick_len();
        lent out = lent_new(len);
        uint64_t start = pick_count(len), n = pick_count(len - (start <= len ? start : len));
        int choice = (int)(rng_next(&seed) % 10);
        int64_t h = choice == 0 ? forged(f) : choice == 1 ? stale : choice == 2 && wrong_count ? wrong_kinds[rng_next(&seed) % (uint64_t)wrong_count] : f;
        bool bad_handle = h != f;
        bool bad_span = !(start <= len && n <= len - start);
        uint64_t pos = rng_next(&seed) % 3 ? rng_next(&seed) % (size + 4) : pick_count(INT64_MAX);
        int64_t rc;
        if (k % 2) {
            rc = mk_os_read_at(h, out.buf, len, start, n, pos);
            range(rc, 0, (int64_t)n, "os_read_at");
            bool bad_pos = pos > INT64_MAX || n > (uint64_t)INT64_MAX - pos;
            if (bad_handle) CHECK_EQ(rc, -EBADF);
            else if (bad_span || bad_pos) CHECK_EQ(rc, -EINVAL);
            else {
                uint64_t want = pos >= size ? 0 : size - pos < n ? size - pos : n;
                CHECK_EQ(rc, (int64_t)want);
                if (want) CHECK(!memcmp(out.buf + start, text + pos, (size_t)want)); /* pos < size */
            }
        } else {
            rc = mk_os_read(h, out.buf, len, start, n);
            range(rc, 0, (int64_t)n, "os_read");
            if (bad_handle) CHECK_EQ(rc, -EBADF);
            else if (bad_span) CHECK_EQ(rc, -EINVAL);
        }
        lent_check(&out, rc >= 0 ? start : 0, rc >= 0 ? start + n : 0, k % 2 ? "os_read_at" : "os_read");
        lent_free(&out);

        lent in = lent_new(len);
        int64_t w = mk_os_write(h == f ? fw : h, in.buf, len, start, n);
        range(w, 0, (int64_t)n, "os_write");
        if (bad_handle) CHECK_EQ(w, -EBADF);
        else if (bad_span) CHECK_EQ(w, -EINVAL);
        else CHECK_EQ(w, (int64_t)n);
        lent_check(&in, 0, 0, "os_write (input)");
        lent_free(&in);

        int64_t s = mk_os_sync(h);
        range(s, 0, 0, "os_sync");
        if (h == f || h == wrong_kinds[2]) CHECK_EQ(s, 0); /* files and directories */
        else CHECK_EQ(s, -EBADF);
    }
    for (int i = 0; i < wrong_count; ++i) {
        uint8_t b[8];
        CHECK_EQ(mk_os_read(wrong_kinds[i], b, 8, 0, 8), -EBADF); /* sockets, listeners, directories, locks */
        CHECK_EQ(mk_os_write(wrong_kinds[i], b, 8, 0, 8), -EBADF);
    }
    CHECK_EQ(mk_os_close(f), 0);
    CHECK_EQ(mk_os_close(fw), 0);
    CHECK_EQ(mk_os_close(f), -EBADF);
    CHECK_EQ(mk_os_read(f, (uint8_t[1]){0}, 1, 0, 1), -EBADF);
    note("fs rows: os_read, os_read_at, os_write, os_sync with canaries and bad handles");
}

static void rows_dir_snapshot_temp(void) {
    char sub[600], path[700];
    make_path(sub, sizeof sub, "row-listing");
    mkdir(sub, 0700);
    static const char *names[] = {"a", "bb", "ccccccccccccccccccccccccccccccccccccccc"};
    for (int i = 0; i < 3; ++i) {
        CHECK((size_t)snprintf(path, sizeof path, "%s/%s", sub, names[i]) < sizeof path);
        int fd = open(path, O_CREAT | O_WRONLY, 0600);
        CHECK(fd >= 0);
        close(fd);
    }
    for (int k = 0; k < 60; ++k) {
        int64_t d = open_path(sub, 2);
        CHECK(d >= 1);
        CHECK_EQ(mk_os_sync(d), 0);
        int seen = 0;
        for (;;) {
            uint64_t len = pick_len();
            lent out = lent_new(len);
            int64_t rc = mk_os_dir_next(k % 9 == 0 ? forged(d) : d, out.buf, len);
            range(rc, 0, (int64_t)len, "os_dir_next");
            lent_check(&out, 0, rc >= 0 ? len : 0, "os_dir_next");
            lent_free(&out);
            if (k % 9 == 0) {
                CHECK_EQ(rc, -EBADF);
                break;
            }
            if (rc == 0) break;
            CHECK(rc > 0 || rc == -ENOBUFS);
            if (++seen > 10) break;
        }
        CHECK(k % 9 == 0 || seen == 3);
        uint8_t b[64];
        CHECK_EQ(mk_os_file_snapshot(d, b, 64), -EBADF); /* a directory is not a file */
        CHECK_EQ(mk_os_close(d), 0);
    }
    int64_t f = make_file("row-snap", "12345");
    for (int k = 0; k < 300; ++k) {
        uint64_t len = pick_len();
        lent out = lent_new(len);
        int64_t h = k % 5 == 0 ? forged(f) : f;
        int64_t rc = mk_os_file_snapshot(h, out.buf, len);
        range(rc, 64, 64, "os_file_snapshot");
        if (len < 64) CHECK(rc < 0);
        else if (h != f) CHECK_EQ(rc, -EBADF);
        else {
            CHECK_EQ(rc, 64);
            uint64_t sz = 0;
            for (int j = 0; j < 8; ++j) sz |= (uint64_t)out.buf[24 + j] << (8 * j);
            CHECK_EQ(sz, 5);
        }
        lent_check(&out, 0, rc >= 0 ? len : 0, "os_file_snapshot");
        lent_free(&out);
    }
    CHECK_EQ(mk_os_close(f), 0);
    for (int k = 0; k < 50; ++k) {
        int64_t t = mk_os_tempfile();
        range(t, 1, INT64_MAX, "os_tempfile");
        CHECK(t >= 1);
        CHECK_EQ(mk_os_write(t, (const uint8_t *)"zz", 2, 0, 2), 2);
        uint8_t b[2];
        CHECK_EQ(mk_os_read_at(t, b, 2, 0, 2, 0), 2);
        CHECK_EQ(mk_os_close(t), 0);
    }
    note("fs rows: os_dir_next, os_file_snapshot, os_tempfile, directory os_sync");
}

/* --- D-206: os_open modes 6 and 7, os_file_stat, os_harden_process --------------------- */

static uint64_t word_at(const uint8_t *b, int i) {
    uint64_t w = 0;
    for (int j = 0; j < 8; ++j) w |= (uint64_t)b[8 * i + j] << (8 * j);
    return w;
}

/* os_file_stat of `h` against lstat(path): all eight words, the window and the result. */
static void stat_matches(int64_t h, const char *path, mode_t type, mode_t bits) {
    lent out = lent_new(80);
    int64_t rc = mk_os_file_stat(h, out.buf, 80);
    range(rc, 64, 64, "os_file_stat");
    CHECK_EQ(rc, 64);
    lent_check(&out, 0, 64, "os_file_stat");
    struct stat st;
    CHECK(lstat(path, &st) == 0);
    CHECK_EQ(word_at(out.buf, 0), (uint64_t)st.st_mode);
    CHECK_EQ(word_at(out.buf, 0) & S_IFMT, (uint64_t)type);
    CHECK_EQ(word_at(out.buf, 0) & 07777, (uint64_t)bits);
    CHECK_EQ(word_at(out.buf, 1), (uint64_t)st.st_uid);
    CHECK_EQ(word_at(out.buf, 2), (uint64_t)st.st_gid);
    CHECK_EQ(word_at(out.buf, 3), (uint64_t)geteuid());
    CHECK_EQ(word_at(out.buf, 4), (uint64_t)getegid());
    CHECK_EQ(word_at(out.buf, 5), (uint64_t)st.st_dev);
    CHECK_EQ(word_at(out.buf, 6), (uint64_t)st.st_ino);
    CHECK_EQ(word_at(out.buf, 7), (uint64_t)st.st_nlink);
    lent_free(&out);
}

/* Modes 6 and 7 against the system's own whole-path refusal where it has one (macOS
 * O_NOFOLLOW_ANY): both open, or both refuse. */
static void same_as_system(const char *path, uint8_t mode, int64_t rc) {
#ifdef O_NOFOLLOW_ANY
    int fd = open(path, O_RDONLY | O_NOFOLLOW_ANY | O_NONBLOCK | O_CLOEXEC | (mode == 7 ? O_DIRECTORY : 0));
    struct stat st;
    bool opens = fd >= 0 && fstat(fd, &st) == 0 && (mode == 7 || S_ISREG(st.st_mode));
    if (fd >= 0) close(fd);
    if (opens != (rc >= 1)) {
        fprintf(stderr, "os_open mode %u of %s: %lld, O_NOFOLLOW_ANY %s\n", mode, path, (long long)rc,
                opens ? "opens" : "refuses");
        abort();
    }
#else
    (void)path;
    (void)mode;
    (void)rc;
#endif
}

static int64_t open_checked(const char *path, uint8_t mode) {
    int64_t rc = open_path(path, mode);
    range(rc, 1, INT64_MAX, "os_open");
    if (mode >= 6 && path[0] == '/') same_as_system(path, mode, rc);
    return rc;
}

static void rows_additions(void) {
    char real[PATH_MAX], path[PATH_MAX + 64], sub[PATH_MAX + 64], other[PATH_MAX + 64];
    CHECK(realpath(dir_path, real) != NULL);
    /* Files with exactly the modes a service checks. */
    static const mode_t bits[] = {0600, 0400, 0640};
    for (int i = 0; i < 3; ++i) {
        CHECK((size_t)snprintf(path, sizeof path, "%s/add-%o", real, (unsigned)bits[i]) < sizeof path);
        unlink(path);
        int fd = open(path, O_CREAT | O_EXCL | O_WRONLY, 0600);
        CHECK(fd >= 0);
        CHECK(write(fd, "abc", 3) == 3);
        CHECK(fchmod(fd, bits[i]) == 0);
        close(fd);
        int64_t h = open_checked(path, 6);
        CHECK(h >= 1);
        stat_matches(h, path, S_IFREG, bits[i]);
        uint8_t b[4] = {0};
        CHECK_EQ(mk_os_read(h, b, 4, 0, 4), 3);
        CHECK(!memcmp(b, "abc", 3));
        uint8_t snap[64], st[64];
        CHECK_EQ(mk_os_file_snapshot(h, snap, 64), 64);
        CHECK_EQ(mk_os_file_stat(h, st, 64), 64);
        for (int w = 0; w < 3; ++w) CHECK_EQ(word_at(snap, w), word_at(st, 5 + w)); /* dev, ino, links */
        CHECK_EQ(mk_os_close(h), 0);
        int64_t owner_only = open_path(path, 4);
        if (bits[i] & 0077) CHECK_EQ(owner_only, -EACCES);
        else {
            CHECK(owner_only >= 1);
            CHECK_EQ(mk_os_close(owner_only), 0);
        }
    }
    CHECK((size_t)snprintf(path, sizeof path, "%s/add-600", real) < sizeof path);
    /* A 0700 directory, by mode 7; mode 6 refuses it and mode 7 refuses a file. */
    CHECK((size_t)snprintf(sub, sizeof sub, "%s/add-dir", real) < sizeof sub);
    rmdir(sub);
    CHECK(mkdir(sub, 0700) == 0 && chmod(sub, 0700) == 0);
    int64_t d = open_checked(sub, 7);
    CHECK(d >= 1);
    stat_matches(d, sub, S_IFDIR, 0700);
    uint8_t name[256];
    CHECK_EQ(mk_os_dir_next(d, name, sizeof name), 0); /* empty: a real directory handle */
    CHECK_EQ(mk_os_sync(d), 0);
    CHECK_EQ(mk_os_close(d), 0);
    CHECK_EQ(open_checked(sub, 6), -EINVAL);
    CHECK_EQ(open_checked(path, 7), -ENOTDIR);
    d = open_checked("/", 7);
    CHECK(d >= 1);
    CHECK_EQ(mk_os_close(d), 0);
    CHECK_EQ(open_checked("/", 6), -EINVAL);
    /* A link as the last component, to a file and to a directory. */
    CHECK((size_t)snprintf(other, sizeof other, "%s/add-final-link", real) < sizeof other);
    unlink(other);
    CHECK(symlink(path, other) == 0);
    CHECK_EQ(open_checked(other, 6), -ELOOP);
    CHECK_EQ(open_checked(other, 7), -ELOOP);
    unlink(other);
    CHECK(symlink(sub, other) == 0);
    CHECK_EQ(open_checked(other, 7), -ELOOP);
    CHECK_EQ(open_checked(other, 6), -ELOOP);
    /* A link as a middle component: modes 0 and 2 follow it, 6 and 7 refuse. */
    char inner[PATH_MAX + 128];
    CHECK((size_t)snprintf(inner, sizeof inner, "%s/inner", sub) < sizeof inner);
    int fd = open(inner, O_CREAT | O_EXCL | O_WRONLY, 0600);
    CHECK(fd >= 0);
    close(fd);
    CHECK((size_t)snprintf(inner, sizeof inner, "%s/inner", other) < sizeof inner);
    int64_t followed = open_path(inner, 0);
    CHECK(followed >= 1);
    CHECK_EQ(mk_os_close(followed), 0);
    CHECK_EQ(open_checked(inner, 6), -ELOOP);
    unlink(other);
    CHECK((size_t)snprintf(other, sizeof other, "%s/add-mid-link", real) < sizeof other);
    unlink(other);
    CHECK(symlink(real, other) == 0);
    CHECK((size_t)snprintf(inner, sizeof inner, "%s/add-dir", other) < sizeof inner);
    followed = open_path(inner, 2);
    CHECK(followed >= 1);
    CHECK_EQ(mk_os_close(followed), 0);
    CHECK_EQ(open_checked(inner, 7), -ELOOP);
    unlink(other);
    /* The scratch directory as the system names it, when that path holds a link
     * (macOS: /var and /tmp are links into /private). */
    char lexical[sizeof dir_path];
    size_t m = 0;
    for (const char *c = dir_path; *c; ++c)
        if (!(*c == '/' && m && lexical[m - 1] == '/')) lexical[m++] = *c; /* TMPDIR may end in '/' */
    lexical[m] = 0;
    CHECK((size_t)snprintf(inner, sizeof inner, "%s/add-600", lexical) < sizeof inner);
    if (strcmp(real, lexical)) {
        CHECK_EQ(open_checked(inner, 6), -ELOOP);
        note("additions: the scratch path holds a link; modes 6 and 7 refuse it");
    } else {
        int64_t direct = open_checked(inner, 6);
        CHECK(direct >= 1);
        CHECK_EQ(mk_os_close(direct), 0);
    }
    if (strcmp(lexical, dir_path)) CHECK_EQ(open_path(dir_path, 7), -EINVAL); /* "//" */
    /* A FIFO: refused at once, never waited on. */
    CHECK((size_t)snprintf(other, sizeof other, "%s/add-fifo", real) < sizeof other);
    unlink(other);
    CHECK(mkfifo(other, 0600) == 0);
    CHECK_EQ(open_checked(other, 6), -EINVAL);
    CHECK_EQ(open_checked(other, 7), -ENOTDIR);
    CHECK_EQ(open_path(other, 0), -EINVAL); /* unchanged: mode 0 refuses it too */
    unlink(other);
    /* Missing components and a file as a middle component. */
    CHECK((size_t)snprintf(other, sizeof other, "%s/add-missing", real) < sizeof other);
    CHECK_EQ(open_checked(other, 6), -ENOENT);
    CHECK((size_t)snprintf(other, sizeof other, "%s/add-missing/x", real) < sizeof other);
    CHECK_EQ(open_checked(other, 6), -ENOENT);
    CHECK((size_t)snprintf(other, sizeof other, "%s/x", path) < sizeof other);
    CHECK_EQ(open_checked(other, 6), -ENOTDIR);
    /* Only canonical absolute paths. */
    static const char *const shapes[] = {"%s/./add-600", "%s/../%s/add-600", "%s//add-600", "%s/add-dir/", "%s/add-600/."};
    const char *base = strrchr(real, '/') + 1;
    for (size_t i = 0; i < sizeof shapes / sizeof shapes[0]; ++i) {
        CHECK((size_t)snprintf(other, sizeof other, shapes[i], real, base) < sizeof other);
        CHECK_EQ(open_path(other, 6), -EINVAL);
        CHECK_EQ(open_path(other, 7), -EINVAL);
    }
    CHECK_EQ(open_path("add-600", 6), -EINVAL);
    CHECK_EQ(open_path("", 7), -EINVAL);
    CHECK_EQ(open_path("//", 7), -EINVAL);
    /* os_file_stat: kinds, windows, forged handles. */
    int64_t f = open_path(path, 6);
    CHECK(f >= 1);
    for (int k = 0; k < 300; ++k) {
        uint64_t len = pick_len();
        lent out = lent_new(len);
        int choice = (int)(rng_next(&seed) % 6);
        int64_t h = choice == 0 ? forged(f) : choice == 1 ? wrong_kinds[rng_next(&seed) % (uint64_t)wrong_count] : f;
        int64_t rc = mk_os_file_stat(h, out.buf, len);
        range(rc, 64, 64, "os_file_stat");
        bool file_kind = h == f || h == wrong_kinds[2] || h == wrong_kinds[3]; /* file, directory, lock */
        if (len < 64) CHECK_EQ(rc, -ENOBUFS);
        else if (!file_kind) CHECK_EQ(rc, -EBADF);
        else CHECK_EQ(rc, 64);
        lent_check(&out, 0, rc >= 0 ? 64 : 0, "os_file_stat");
        lent_free(&out);
    }
    CHECK_EQ(mk_os_close(f), 0);
    CHECK_EQ(mk_os_file_stat(f, name, 64), -EBADF); /* closed */
    /* Random modes and paths stay within the contract. */
    for (int k = 0; k < 200; ++k) {
        const char *p = k % 3 == 0 ? path : k % 3 == 1 ? sub : dir_path;
        uint8_t mode = (uint8_t)(6 + rng_next(&seed) % 2);
        int64_t rc = open_checked(p, mode);
        if (rc >= 1) CHECK_EQ(mk_os_close(rc), 0);
    }
    /* Process hardening: the harness process itself. */
    struct rlimit before, after;
    CHECK(getrlimit(RLIMIT_CORE, &before) == 0);
    int64_t hardened = mk_os_harden_process();
    range(hardened, 0, 0, "os_harden_process");
    CHECK(getrlimit(RLIMIT_CORE, &after) == 0);
#if defined(__linux__)
    CHECK_EQ(hardened, 0);
    CHECK(after.rlim_cur == 0 && after.rlim_max == 0);
    CHECK_EQ(prctl(PR_GET_DUMPABLE, 0, 0, 0, 0), 0);
    CHECK_EQ(mk_os_harden_process(), 0); /* a second call is harmless */
    note("additions: os_harden_process 0, RLIMIT_CORE 0/0, not dumpable");
#else
    CHECK_EQ(hardened, -ENOTSUP);
    CHECK(after.rlim_cur == before.rlim_cur && after.rlim_max == before.rlim_max); /* nothing changed */
    note("additions: os_harden_process is -ENOTSUP on this host, nothing changed");
#endif
    CHECK((size_t)snprintf(inner, sizeof inner, "%s/inner", sub) < sizeof inner);
    unlink(inner);
    rmdir(sub);
    for (int i = 0; i < 3; ++i) {
        CHECK((size_t)snprintf(other, sizeof other, "%s/add-%o", real, (unsigned)bits[i]) < sizeof other);
        unlink(other);
    }
    note("fs rows: os_open modes 6 and 7, os_file_stat (D-206)");
}

/* --- time, rand, console -------------------------------------------------------------- */

static void rows_time_rand_console(void) {
    for (int k = 0; k < 200; ++k) {
        range(mk_os_steady_ms(), 0, INT64_MAX, "os_steady_ms");
        range(mk_os_steady_ns(), 0, INT64_MAX, "os_steady_ns");
        int64_t s = mk_os_unix_seconds(), ms = mk_os_unix_ms();
        CHECK(s > 1700000000 && ms / 1000 >= s - 2 && ms / 1000 <= s + 2);
    }
    for (int k = 0; k < 20; ++k) {
        uint64_t start = now_ms();
        CHECK_EQ(mk_os_sleep_ms((uint32_t)(k % 5)), 0);
        CHECK(now_ms() >= start + (uint64_t)(k % 5));
        CHECK_EQ(mk_os_sleep_until(k % 2 ? 0 : now_ms() + 3), 0);
    }
    for (int k = 0; k < 1000; ++k) {
        uint64_t len = pick_len(), n = pick_count(len);
        lent out = lent_new(len);
        int64_t rc = mk_os_random(out.buf, len, n);
        range(rc, 0, 0, "os_random");
        if (n > len) CHECK_EQ(rc, -EINVAL);
        else CHECK_EQ(rc, 0);
        lent_check(&out, 0, rc == 0 ? n : 0, "os_random");
        if (rc == 0 && n >= 32) CHECK(memcmp(out.buf, out.copy + GUARD, (size_t)n) != 0);
        lent_free(&out);
    }
    CHECK_EQ(mk_print_bytes((const uint8_t *)"print_bytes row\n", 16), 0);
    CHECK_EQ(mk_eprint_bytes((const uint8_t *)"eprint_bytes row\n", 17), 0);
    CHECK_EQ(mk_print_bytes(NULL, 0), 0);
    note("time, rand and console rows");
}

/* --- net ------------------------------------------------------------------------------ */

static int64_t listen_loopback(void) {
    int64_t l = mk_os_listen((const uint8_t *)"127.0.0.1", 9, 9, 0, 16);
    CHECK(l >= 1);
    return l;
}

static int64_t port_of(int64_t h) {
    int64_t p = mk_os_local_port(h);
    range(p, 1, 65535, "os_local_port");
    CHECK(p >= 1);
    return p;
}

static int64_t connect_port(int64_t port) {
    return mk_os_connect((const uint8_t *)"127.0.0.1", 9, 9, (uint16_t)port, 60000);
}

/* A connected pair: client handle and accepted handle. */
static void tcp_pair(int64_t listener, int64_t *client, int64_t *server) {
    *client = connect_port(port_of(listener));
    CHECK(*client >= 1);
    *server = mk_os_accept(listener, now_ms() + SLACK_MS);
    CHECK(*server >= 1);
}

static void rows_net(void) {
    for (int k = 0; k < 100; ++k) {
        static const char *hosts[] = {"127.0.0.1", "localhost", "::1", "0.0.0.0"};
        const char *host = hosts[k % 4];
        /* The name is the used prefix of a longer slice; the bytes after it are not read. */
        char slice[32];
        uint64_t len = strlen(host), cap = len + 6;
        memcpy(slice, host, len);
        memcpy(slice + len, "#tail!", 6);
        uint64_t n = k % 5 ? len : pick_bad_count(cap);
        int64_t l = mk_os_listen((const uint8_t *)slice, cap, n, 0, (uint32_t)rng_next(&seed));
        range(l, 1, INT64_MAX, "os_listen");
        if (n != len) CHECK_EQ(l, -EINVAL);
        else CHECK(l >= 1);
        if (l >= 1) {
            port_of(l);
            CHECK_EQ(mk_os_net_close(l), 0);
        }
    }
    int64_t l = listen_loopback(), port = port_of(l);
    for (int k = 0; k < 60; ++k) {
        uint16_t p = (uint16_t)(k % 6 == 0 ? 0 : port);
        uint32_t ms = k % 7 == 0 ? 0 : k % 11 == 0 ? (uint32_t)INT_MAX + 1u : 60000;
        uint64_t n = k % 5 == 0 ? pick_bad_count(15) : 9;
        int64_t c = mk_os_connect((const uint8_t *)"127.0.0.1#tail!", 15, n, p, ms);
        range(c, 1, INT64_MAX, "os_connect");
        if (!p || !ms || ms > INT_MAX || n != 9) {
            CHECK_EQ(c, -EINVAL);
            continue;
        }
        CHECK(c >= 1);
        int64_t s = mk_os_accept(l, now_ms() + SLACK_MS);
        range(s, 1, INT64_MAX, "os_accept");
        CHECK(s >= 1);
        CHECK(port_of(c) != port);
        CHECK_EQ(mk_os_net_close(c), 0);
        CHECK_EQ(mk_os_net_close(s), 0);
    }
    CHECK_EQ(mk_os_accept(l, now_ms() + 30) , -ETIMEDOUT);
    CHECK_EQ(mk_os_accept(l, 0), -ETIMEDOUT);
    /* A name that does not resolve. Its label is longer than the 63 bytes a DNS query can
     * carry, so the resolver refuses it without asking any server. */
    char unresolvable[81];
    memset(unresolvable, 'x', 80);
    unresolvable[80] = 0;
    CHECK_EQ(mk_os_connect((const uint8_t *)unresolvable, 80, 80, 80, 1000), -EHOSTUNREACH);
    CHECK_EQ(mk_os_listen((const uint8_t *)unresolvable, 80, 80, 0, 1), -EHOSTUNREACH);

    int64_t c, s;
    tcp_pair(l, &c, &s);
    uint8_t pattern[4096];
    for (size_t i = 0; i < sizeof pattern; ++i) pattern[i] = (uint8_t)i;
    for (int k = 0; k < 2000; ++k) {
        uint64_t len = pick_len();
        lent in = lent_new(len);
        uint64_t start = pick_count(len), n = pick_count(len - (start <= len ? start : len));
        int choice = (int)(rng_next(&seed) % 8);
        int64_t h = choice == 0 ? forged(c) : choice == 1 ? l : c;
        bool bad_span = !(start <= len && n <= len - start) || n == 0;
        int64_t rc = mk_os_send(h, in.buf, len, start, n, now_ms() + SLACK_MS);
        range(rc, 0, (int64_t)n, "os_send");
        if (bad_span) CHECK_EQ(rc, -EINVAL);
        else if (h != c) CHECK_EQ(rc, -EBADF);
        else CHECK(rc >= 1);
        lent_check(&in, 0, 0, "os_send (input)");
        lent_free(&in);
        uint64_t sent = rc > 0 ? (uint64_t)rc : 0;
        while (sent) {
            uint64_t olen = pick_len();
            lent out = lent_new(olen);
            uint64_t ostart = pick_count(olen), on = pick_count(olen - (ostart <= olen ? ostart : olen));
            int64_t oh = rng_next(&seed) % 9 == 0 ? forged(s) : s;
            bool obad = !(ostart <= olen && on <= olen - ostart);
            int64_t r = mk_os_recv(oh, out.buf, olen, ostart, on, now_ms() + SLACK_MS);
            range(r, 0, (int64_t)on, "os_recv");
            if (obad) CHECK_EQ(r, -EINVAL);
            else if (oh != s) CHECK_EQ(r, -EBADF);
            else if (on == 0) CHECK_EQ(r, 0);
            else CHECK(r >= 1);
            lent_check(&out, r >= 0 ? ostart : 0, r >= 0 ? ostart + on : 0, "os_recv");
            lent_free(&out);
            if (r > 0) sent -= (uint64_t)r < sent ? (uint64_t)r : sent;
        }
    }
    uint8_t b[16];
    uint64_t t0 = now_ms();
    CHECK_EQ(mk_os_recv(s, b, 16, 0, 16, t0 + 40), -ETIMEDOUT);
    CHECK(now_ms() >= t0 + 40);
    CHECK_EQ(mk_os_send(c, pattern, 10, 0, 10, MK_NO_DEADLINE_FOR_TESTS), 10);
    int64_t ready; /* a past deadline still takes bytes that are ready */
    uint64_t until = now_ms() + SLACK_MS;
    while ((ready = mk_os_recv(s, b, 16, 0, 16, 0)) == -ETIMEDOUT && now_ms() < until) mk_os_sleep_ms(1);
    CHECK_EQ(ready, 10);
    CHECK(!memcmp(b, pattern, 10));
    for (int how = 0; how < 260; how += 37) {
        int64_t rc = mk_os_shutdown(c, (uint8_t)how);
        range(rc, 0, 0, "os_shutdown");
        if (how > 2) CHECK_EQ(rc, -EINVAL);
    }
    CHECK_EQ(mk_os_shutdown(l, 1), -EBADF);
    int64_t f = make_file("row-netkind", NULL);
    CHECK_EQ(mk_os_local_port(f), -EBADF);
    CHECK_EQ(mk_os_net_close(f), -EBADF);   /* files are closed with os_close */
    CHECK_EQ(mk_os_recv(f, b, 16, 0, 1, 0), -EBADF);
    CHECK_EQ(mk_os_accept(c, 0), -EBADF);
    CHECK_EQ(mk_os_close(f), 0);
    CHECK_EQ(mk_os_shutdown(s, 1), 0);
    CHECK_EQ(mk_os_recv(c, b, 16, 0, 16, now_ms() + SLACK_MS), 0); /* end of stream */
    CHECK_EQ(mk_os_net_close(c), 0);
    CHECK_EQ(mk_os_net_close(c), -EBADF);
    CHECK_EQ(mk_os_send(c, b, 1, 0, 1, 0), -EBADF);
    CHECK_EQ(mk_os_close(s), 0); /* os_close accepts every kind, as in 0.1 */
    CHECK_EQ(mk_os_net_close(l), 0);
    CHECK_EQ(mk_os_local_port(l), -EBADF);
    note("net rows: listen, connect, accept, local_port, send, recv, shutdown, close");
}

/* The descriptor of a TCP socket with this local and peer port (the test cannot see the
 * handle table, and each end of a loopback pair has a distinct port pair). */
static int fd_with_ports(int64_t local, int64_t peer) {
    for (int fd = 0; fd < 4096; ++fd) {
        struct sockaddr_storage a, b;
        socklen_t al = sizeof a, bl = sizeof b;
        if (getsockname(fd, (struct sockaddr *)&a, &al) != 0 || getpeername(fd, (struct sockaddr *)&b, &bl) != 0) continue;
        if (a.ss_family != AF_INET || b.ss_family != AF_INET) continue;
        if (ntohs(((struct sockaddr_in *)&a)->sin_port) == local && ntohs(((struct sockaddr_in *)&b)->sin_port) == peer) return fd;
    }
    CHECK(!"no descriptor with these ports");
    return -1;
}

static int nodelay_of(int fd) {
    int value = -1;
    socklen_t size = sizeof value;
    CHECK(getsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &value, &size) == 0);
    return value != 0;
}

/* D-213: os_tcp_nodelay sets and clears TCP_NODELAY on either end of a stream and nothing
 * else; the default stays off; listeners, files and closed handles are -EBADF. */
static void rows_nodelay(void) {
    int64_t l = listen_loopback(), c, s;
    tcp_pair(l, &c, &s);
    int64_t lp = port_of(l), cp = port_of(c);
    int cfd = fd_with_ports(cp, lp), sfd = fd_with_ports(lp, cp);
    CHECK(!nodelay_of(cfd) && !nodelay_of(sfd)); /* streams start with Nagle on */
    for (int k = 0; k < 64; ++k) {
        uint8_t on = (uint8_t)(k < 8 ? k % 2 : rng_next(&seed) % 4);
        bool client = rng_next(&seed) % 2;
        int fd = client ? cfd : sfd, other = client ? sfd : cfd;
        int before = nodelay_of(fd), other_before = nodelay_of(other);
        int64_t rc = mk_os_tcp_nodelay(client ? c : s, on);
        range(rc, 0, 0, "os_tcp_nodelay");
        CHECK_EQ(rc, on > 1 ? -EINVAL : 0);
        CHECK_EQ(nodelay_of(fd), on > 1 ? before : on);
        CHECK_EQ(nodelay_of(other), other_before);
    }
    CHECK_EQ(mk_os_tcp_nodelay(c, 1), 0);
    static const uint8_t pattern[3] = {1, 2, 3};
    uint8_t b[3];
    CHECK_EQ(mk_os_send(c, pattern, 3, 0, 3, now_ms() + SLACK_MS), 3);
    uint64_t got = 0;
    while (got < 3) {
        int64_t n = mk_os_recv(s, b, 3, got, 3 - got, now_ms() + SLACK_MS);
        CHECK(n >= 1);
        got += (uint64_t)n;
    }
    CHECK(!memcmp(b, pattern, 3));
    CHECK_EQ(mk_os_tcp_nodelay(l, 1), -EBADF);
    int64_t f = make_file("row-nodelay", NULL);
    CHECK_EQ(mk_os_tcp_nodelay(f, 1), -EBADF);
    CHECK_EQ(mk_os_close(f), 0);
    CHECK_EQ(mk_os_net_close(c), 0);
    CHECK_EQ(mk_os_tcp_nodelay(c, 0), -EBADF);
    CHECK_EQ(mk_os_tcp_nodelay(0, 1), -EBADF);
    CHECK_EQ(mk_os_net_close(s), 0);
    CHECK_EQ(mk_os_net_close(l), 0);
    note("nodelay rows: set, clear, default off, bad flag, wrong kinds");
}

/* D-214: os_unix_connect and os_path_stat. */
static int64_t unix_connect(const char *path) {
    int64_t rc = mk_os_unix_connect((const uint8_t *)path, strlen(path), strlen(path), 60000);
    range(rc, 1, INT64_MAX, "os_unix_connect");
    return rc;
}

/* os_path_stat through a canaried slice of 80 bytes: [0, 64) written on success, nothing
 * on an error. */
static int64_t path_stat(const char *path, uint8_t out[64]) {
    lent b = lent_new(80);
    int64_t rc = mk_os_path_stat((const uint8_t *)path, strlen(path), strlen(path), b.buf, 80);
    range(rc, 64, 64, "os_path_stat");
    lent_check(&b, 0, rc == 64 ? 64 : 0, "os_path_stat");
    if (rc == 64) memcpy(out, b.buf, 64);
    lent_free(&b);
    return rc;
}

/* The eight words against lstat(path). */
static void path_words_match(const uint8_t w[64], const char *path, mode_t type) {
    struct stat st;
    CHECK(lstat(path, &st) == 0);
    CHECK_EQ(word_at(w, 0), (uint64_t)st.st_mode);
    CHECK_EQ(word_at(w, 0) & S_IFMT, (uint64_t)type);
    CHECK_EQ(word_at(w, 1), (uint64_t)st.st_uid);
    CHECK_EQ(word_at(w, 2), (uint64_t)st.st_gid);
    CHECK_EQ(word_at(w, 3), (uint64_t)geteuid());
    CHECK_EQ(word_at(w, 4), (uint64_t)getegid());
    CHECK_EQ(word_at(w, 5), (uint64_t)st.st_dev);
    CHECK_EQ(word_at(w, 6), (uint64_t)st.st_ino);
    CHECK_EQ(word_at(w, 7), (uint64_t)st.st_nlink);
}

/* A listening Unix socket at an absolute path, made owner-only before listen. */
static int unix_listener(const char *path) {
    struct sockaddr_un a;
    memset(&a, 0, sizeof a);
    a.sun_family = AF_UNIX;
    CHECK(strlen(path) < sizeof a.sun_path);
    memcpy(a.sun_path, path, strlen(path));
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(fd >= 0);
    unlink(path);
    CHECK(bind(fd, (struct sockaddr *)&a, sizeof a) == 0);
    CHECK(chmod(path, 0600) == 0);
    CHECK(listen(fd, 4) == 0);
    return fd;
}

/* A connection with bytes both ways and the custody check of the Kagemusha exchange (the
 * same eight words before and after); links as the last and a middle component, a file, a
 * directory, a file as a middle component, a missing name, a stale socket file, paths that
 * are not canonical, bad arguments, and the window of os_path_stat. */
static void rows_unix(void) {
    char real[PATH_MAX], base[PATH_MAX], dir[PATH_MAX + 64], sock[PATH_MAX + 64], p[PATH_MAX + 200];
    CHECK(realpath(dir_path, real) != NULL);
    /* sun_path holds 104 bytes on macOS and the listener binds the absolute path. */
    if (strlen(real) < 80) {
        CHECK((size_t)snprintf(base, sizeof base, "%s", real) < sizeof base);
    } else {
        char tmp[PATH_MAX];
        CHECK(realpath("/tmp", tmp) != NULL);
        CHECK((size_t)snprintf(base, sizeof base, "%s/mk-unix-XXXXXX", tmp) < sizeof base);
        CHECK(mkdtemp(base) != NULL);
    }
    CHECK((size_t)snprintf(dir, sizeof dir, "%s/unix", base) < sizeof dir);
    CHECK(mkdir(dir, 0700) == 0);
    CHECK((size_t)snprintf(sock, sizeof sock, "%s/s", dir) < sizeof sock);
    int lfd = unix_listener(sock);
    uint8_t before[64], after[64], w[64];
    CHECK_EQ(path_stat(sock, before), 64);
    path_words_match(before, sock, S_IFSOCK);
    CHECK_EQ(word_at(before, 0) & 07777, (uint64_t)0600);
    CHECK_EQ(word_at(before, 1), (uint64_t)geteuid());
    int64_t c = unix_connect(sock);
    CHECK(c >= 1);
    int sfd = accept(lfd, NULL, NULL);
    CHECK(sfd >= 0);
    static const uint8_t ping[4] = {'p', 'i', 'n', 'g'};
    CHECK_EQ(mk_os_send(c, ping, 4, 0, 4, now_ms() + SLACK_MS), 4);
    uint8_t got[4];
    size_t have = 0;
    while (have < 4) {
        ssize_t r = read(sfd, got + have, 4 - have);
        CHECK(r > 0);
        have += (size_t)r;
    }
    CHECK(!memcmp(got, ping, 4));
    CHECK(write(sfd, "pong", 4) == 4);
    uint8_t reply[4];
    uint64_t n = 0;
    while (n < 4) {
        int64_t r = mk_os_recv(c, reply, 4, n, 4 - n, now_ms() + SLACK_MS);
        CHECK(r >= 1);
        n += (uint64_t)r;
    }
    CHECK(!memcmp(reply, "pong", 4));
    CHECK_EQ(mk_os_local_port(c), -ENOTCONN); /* no port: not TCP */
    int64_t nodelay = mk_os_tcp_nodelay(c, 1);
    range(nodelay, 0, 0, "os_tcp_nodelay");
    CHECK(nodelay < 0); /* no TCP option on a Unix stream */
    CHECK_EQ(mk_os_shutdown(c, 1), 0);
    uint8_t end;
    CHECK_EQ(read(sfd, &end, 1), 0);
    CHECK_EQ(path_stat(sock, after), 64);
    CHECK(!memcmp(before, after, 64));
    CHECK_EQ(mk_os_net_close(c), 0);
    CHECK_EQ(mk_os_net_close(c), -EBADF);
    close(sfd);
    /* A link as the last component, and as a middle one. */
    CHECK((size_t)snprintf(p, sizeof p, "%s/link", dir) < sizeof p);
    unlink(p);
    CHECK(symlink(sock, p) == 0);
    CHECK_EQ(unix_connect(p), -ELOOP);
    CHECK_EQ(path_stat(p, w), -ELOOP);
    CHECK(unlink(p) == 0);
    CHECK((size_t)snprintf(p, sizeof p, "%s/unix-link", base) < sizeof p);
    unlink(p);
    CHECK(symlink(dir, p) == 0);
    CHECK((size_t)snprintf(p, sizeof p, "%s/unix-link/s", base) < sizeof p);
    CHECK_EQ(unix_connect(p), -ELOOP);
    CHECK_EQ(path_stat(p, w), -ELOOP);
    CHECK((size_t)snprintf(p, sizeof p, "%s/unix-link", base) < sizeof p);
    CHECK(unlink(p) == 0);
    /* A file and a directory: described, never connected; a file as a middle component. */
    CHECK((size_t)snprintf(p, sizeof p, "%s/f", dir) < sizeof p);
    int ffd = open(p, O_CREAT | O_EXCL | O_WRONLY, 0600);
    CHECK(ffd >= 0);
    close(ffd);
    CHECK_EQ(unix_connect(p), -ENOTSOCK);
    CHECK_EQ(path_stat(p, w), 64);
    path_words_match(w, p, S_IFREG);
    CHECK_EQ(unix_connect(dir), -ENOTSOCK);
    CHECK_EQ(path_stat(dir, w), 64);
    path_words_match(w, dir, S_IFDIR);
    CHECK((size_t)snprintf(p, sizeof p, "%s/f/s", dir) < sizeof p);
    CHECK_EQ(unix_connect(p), -ENOTDIR);
    CHECK_EQ(path_stat(p, w), -ENOTDIR);
    CHECK((size_t)snprintf(p, sizeof p, "%s/missing", dir) < sizeof p);
    CHECK_EQ(unix_connect(p), -ENOENT);
    CHECK_EQ(path_stat(p, w), -ENOENT);
    /* A socket file nobody listens on. */
    close(lfd);
    CHECK_EQ(unix_connect(sock), -ECONNREFUSED);
    CHECK_EQ(path_stat(sock, w), 64);
    path_words_match(w, sock, S_IFSOCK);
    /* Paths that are not canonical and absolute. */
    const char *suffixes[] = {"/./s", "/../unix/s", "//s", "/s/"};
    for (int i = 0; i < 4; ++i) {
        CHECK((size_t)snprintf(p, sizeof p, "%s%s", dir, suffixes[i]) < sizeof p);
        CHECK_EQ(unix_connect(p), -EINVAL);
        CHECK_EQ(path_stat(p, w), -EINVAL);
    }
    const char *plain[] = {"unix/s", "s", "/"};
    for (int i = 0; i < 3; ++i) {
        CHECK_EQ(unix_connect(plain[i]), -EINVAL);
        CHECK_EQ(path_stat(plain[i], w), -EINVAL);
    }
    /* Bad arguments: an empty or overlong used prefix, an interior NUL, a zero timeout, a
     * path longer than PATH_MAX, and an output shorter than 64 bytes. */
    size_t len = strlen(sock);
    for (int k = 0; k < 32; ++k) {
        uint64_t bad = pick_bad_count(len);
        CHECK_EQ(mk_os_unix_connect((const uint8_t *)sock, len, bad, 60000), -EINVAL);
        lent b = lent_new(64);
        CHECK_EQ(mk_os_path_stat((const uint8_t *)sock, len, bad, b.buf, 64), -EINVAL);
        lent_check(&b, 0, 0, "os_path_stat");
        lent_free(&b);
    }
    char nul[PATH_MAX + 64];
    memcpy(nul, sock, len);
    nul[len - 2] = 0;
    CHECK_EQ(mk_os_unix_connect((const uint8_t *)nul, len, len, 60000), -EINVAL);
    CHECK_EQ(mk_os_unix_connect((const uint8_t *)sock, len, len, 0), -EINVAL);
    /* A path that cannot fit sun_path (104 bytes on macOS, 108 on Linux) is refused before
     * any lookup; os_path_stat has no such limit. */
    char longer[200];
    memset(longer, 'a', sizeof longer);
    longer[0] = '/';
    CHECK_EQ(mk_os_unix_connect((const uint8_t *)longer, 120, 120, 60000), -ENAMETOOLONG);
    CHECK_EQ(mk_os_path_stat((const uint8_t *)longer, 120, 120, w, 64), -ENOENT);
    char *huge = malloc(PATH_MAX + 2);
    CHECK(huge != NULL);
    memset(huge, 'a', PATH_MAX + 1);
    huge[0] = '/';
    CHECK_EQ(mk_os_unix_connect((const uint8_t *)huge, PATH_MAX + 1, PATH_MAX + 1, 60000), -ENAMETOOLONG);
    CHECK_EQ(mk_os_path_stat((const uint8_t *)huge, PATH_MAX + 1, PATH_MAX + 1, w, 64), -ENAMETOOLONG);
    free(huge);
    for (uint64_t cap = 0; cap < 64; cap += 9) {
        lent b = lent_new(cap);
        CHECK_EQ(mk_os_path_stat((const uint8_t *)sock, len, len, b.buf, cap), -ENOBUFS);
        lent_check(&b, 0, 0, "os_path_stat");
        lent_free(&b);
    }
    CHECK((size_t)snprintf(p, sizeof p, "%s/f", dir) < sizeof p);
    CHECK(unlink(p) == 0 && unlink(sock) == 0 && rmdir(dir) == 0);
    if (strcmp(base, real)) CHECK(rmdir(base) == 0);
    note("unix rows: connect, custody words, links, kinds, stale socket, canonical paths, arguments");
}

/* --- D-215: os_signal_wait --------------------------------------------------------------
 * Run last among the rows that need no task runtime: from the first call on, SIGINT,
 * SIGQUIT and SIGTERM no longer end this process. */
struct killer { int sig; unsigned delay_ms; };

static void *killer_main(void *arg) {
    struct killer *k = arg;
    struct timespec ts = {.tv_sec = k->delay_ms / 1000, .tv_nsec = (long)(k->delay_ms % 1000) * 1000000L};
    (void)nanosleep(&ts, NULL);
    CHECK(kill(getpid(), k->sig) == 0); /* to the whole process, by its PID */
    return NULL;
}

/* Send `sig` to this process by PID from another thread after `delay_ms`, while the caller
 * waits; the wait reports it. */
static void wait_for_kill(int sig, unsigned delay_ms) {
    struct killer k = {sig, delay_ms};
    pthread_t t;
    CHECK(pthread_create(&t, NULL, killer_main, &k) == 0);
    uint64_t t0 = now_ms();
    int64_t rc = mk_os_signal_wait(60000);
    CHECK(pthread_join(t, NULL) == 0);
    CHECK_EQ(rc, sig);
    CHECK(now_ms() - t0 < 60000);
}

static int lowest_free_fd(void) {
    int fd = dup(0);
    CHECK(fd >= 0);
    close(fd);
    return fd;
}

static void handler_of(int sig, struct sigaction *out) { CHECK(sigaction(sig, NULL, out) == 0); }

struct sigwaiter { uint32_t ms; int64_t rc; };

static void sigwaiter_entry(void *block, void *ret) {
    (void)ret;
    struct sigwaiter *w = block;
    w->rc = mk_os_signal_wait(w->ms);
}

static void rows_signal(void) {
    const int sigs[3] = {SIGINT, SIGQUIT, SIGTERM};
    struct sigaction before[3], now;
    for (int i = 0; i < 3; ++i) handler_of(sigs[i], &before[i]);
    /* H1: an invalid timeout is refused before anything is installed. */
    CHECK_EQ(mk_os_signal_wait((uint32_t)INT_MAX + 1), -EINVAL);
    CHECK_EQ(mk_os_signal_wait(UINT32_MAX), -EINVAL);
    for (int i = 0; i < 3; ++i) {
        handler_of(sigs[i], &now);
        CHECK(now.sa_handler == before[i].sa_handler);
    }
    /* The first call installs the handler; nothing has arrived. */
    CHECK_EQ(mk_os_signal_wait(0), -ETIMEDOUT);
    for (int i = 0; i < 3; ++i) {
        handler_of(sigs[i], &now);
        CHECK(now.sa_handler != SIG_DFL && now.sa_handler != SIG_IGN);
        CHECK(now.sa_flags & SA_RESTART);
    }
    uint64_t t0 = now_ms();
    CHECK_EQ(mk_os_signal_wait(30), -ETIMEDOUT);
    CHECK(now_ms() >= t0 + 30);
    /* Each signal, sent to the process by PID while a wait is blocked. */
    wait_for_kill(SIGTERM, 20);
    wait_for_kill(SIGINT, 20);
    wait_for_kill(SIGQUIT, 20);
    /* Signals received before the wait are kept, in arrival order, each reported once. */
    CHECK(raise(SIGTERM) == 0);
    CHECK(raise(SIGINT) == 0);
    CHECK_EQ(mk_os_signal_wait(60000), SIGTERM);
    CHECK_EQ(mk_os_signal_wait(60000), SIGINT);
    CHECK_EQ(mk_os_signal_wait(0), -ETIMEDOUT);
    /* A timeout of 0 reports a signal already received without waiting. */
    CHECK(raise(SIGQUIT) == 0);
    int64_t rc;
    uint64_t deadline = now_ms() + SLACK_MS;
    while ((rc = mk_os_signal_wait(0)) == -ETIMEDOUT && now_ms() < deadline) mk_os_sleep_ms(1);
    CHECK_EQ(rc, SIGQUIT);
    /* Every wait closes its own descriptor. */
    int fd = lowest_free_fd();
    for (int i = 0; i < 100; ++i) CHECK_EQ(mk_os_signal_wait(i % 2), -ETIMEDOUT);
    CHECK_EQ(lowest_free_fd(), fd);
    if (tasks_mode) {
        /* Two waiting tasks, one signal: exactly one of them gets it. */
        struct sigwaiter a = {1500, 1}, b = {1500, 1};
        uint64_t ta = mk_rt_spawn(sigwaiter_entry, &a, 0), tb = mk_rt_spawn(sigwaiter_entry, &b, 0);
        CHECK(ta && tb);
        mk_os_sleep_ms(50);
        CHECK(kill(getpid(), SIGTERM) == 0);
        mk_rt_join(ta, NULL);
        mk_rt_join(tb, NULL);
        CHECK((a.rc == SIGTERM && b.rc == -ETIMEDOUT) || (a.rc == -ETIMEDOUT && b.rc == SIGTERM));
        /* A cancelled waiter returns -ECANCELED. */
        struct sigwaiter c = {60000, 1};
        uint64_t tc = mk_rt_spawn(sigwaiter_entry, &c, 0);
        CHECK(tc);
        mk_os_sleep_ms(20);
        mk_rt_cancel(tc);
        mk_rt_join(tc, NULL);
        CHECK_EQ(c.rc, -ECANCELED);
        CHECK_EQ(mk_os_signal_wait(0), -ETIMEDOUT);
    }
    note(tasks_mode ? "signal rows: install, refusal, kill by PID, order, poll, descriptors, two waiters, cancellation"
                    : "signal rows: install, refusal, kill by PID, order, poll, descriptors");
}

/* --- TLS: an OpenSSL server on a plain thread, certificates made here ----------------- */

/* host_net.c, test builds only (D-211). */
extern const char *mk_rt_test_system_roots;

typedef struct { EVP_PKEY *key; X509 *cert; char *pem, *key_pem; } identity;
static identity root_ca, inter_ca, server_id, client_id, other_ca;

static char *to_pem(void *obj, bool is_key) {
    BIO *bio = BIO_new(BIO_s_mem());
    CHECK(bio);
    CHECK(is_key ? PEM_write_bio_PrivateKey(bio, obj, NULL, NULL, 0, NULL, NULL)
                 : PEM_write_bio_X509(bio, obj));
    char *data;
    long len = BIO_get_mem_data(bio, &data);
    char *copy = malloc((size_t)len + 1);
    memcpy(copy, data, (size_t)len);
    copy[len] = 0;
    BIO_free(bio);
    return copy;
}

static void add_ext(X509 *cert, X509 *issuer, int nid, const char *value) {
    X509V3_CTX ctx;
    X509V3_set_ctx_nodb(&ctx);
    X509V3_set_ctx(&ctx, issuer, cert, NULL, NULL, 0);
    X509_EXTENSION *ext = X509V3_EXT_conf_nid(NULL, &ctx, nid, value);
    CHECK(ext && X509_add_ext(cert, ext, -1));
    X509_EXTENSION_free(ext);
}

static identity make_identity(const char *cn, const identity *issuer, bool ca, const char *san) {
    static long serial = 1;
    identity id = {EVP_EC_gen("P-256"), X509_new(), NULL, NULL};
    CHECK(id.key && id.cert);
    X509_set_version(id.cert, 2);
    ASN1_INTEGER_set(X509_get_serialNumber(id.cert), serial++);
    X509_gmtime_adj(X509_getm_notBefore(id.cert), -3600);
    X509_gmtime_adj(X509_getm_notAfter(id.cert), 86400);
    X509_set_pubkey(id.cert, id.key);
    X509_NAME_add_entry_by_txt(X509_get_subject_name(id.cert), "CN", MBSTRING_ASC, (const unsigned char *)cn, -1, -1, 0);
    X509 *issuer_cert = issuer ? issuer->cert : id.cert;
    X509_set_issuer_name(id.cert, X509_get_subject_name(issuer_cert));
    add_ext(id.cert, issuer_cert, NID_basic_constraints, ca ? "critical,CA:TRUE" : "critical,CA:FALSE");
    add_ext(id.cert, issuer_cert, NID_key_usage, ca ? "critical,keyCertSign,cRLSign" : "critical,digitalSignature");
    if (san) add_ext(id.cert, issuer_cert, NID_subject_alt_name, san);
    CHECK(X509_sign(id.cert, issuer ? issuer->key : id.key, EVP_sha256()));
    id.pem = to_pem(id.cert, false);
    id.key_pem = to_pem(id.key, true);
    return id;
}

static char *concat(const char *a, const char *b) {
    char *r = malloc(strlen(a) + strlen(b) + 1);
    strcpy(r, a);
    strcat(r, b);
    return r;
}

enum { SRV_ECHO, SRV_SILENT, SRV_REQUIRE_CLIENT, SRV_NO_ALPN };
typedef struct {
    int fd, behaviour, port;
    _Atomic int handshakes, client_certs;
    pthread_t thread;
    const identity *leaf; /* server_id when NULL */
} tls_server;

static int select_alpn(SSL *ssl, const unsigned char **out, unsigned char *outlen,
                       const unsigned char *in, unsigned inlen, void *arg) {
    (void)ssl;
    (void)arg;
    static const unsigned char mine[] = "\x02h2\x08http/1.1";
    unsigned char *o;
    if (SSL_select_next_proto(&o, outlen, mine, sizeof mine - 1, in, inlen) != OPENSSL_NPN_NEGOTIATED)
        return SSL_TLSEXT_ERR_NOACK;
    *out = o;
    return SSL_TLSEXT_ERR_OK;
}

static void *server_main(void *arg) {
    tls_server *srv = arg;
    SSL_CTX *ctx = SSL_CTX_new(TLS_server_method());
    CHECK(ctx);
    SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION);
    const identity *leaf = srv->leaf ? srv->leaf : &server_id;
    CHECK(SSL_CTX_use_certificate(ctx, leaf->cert) == 1);
    CHECK(SSL_CTX_add1_chain_cert(ctx, inter_ca.cert) == 1);
    CHECK(SSL_CTX_use_PrivateKey(ctx, leaf->key) == 1);
    if (srv->behaviour != SRV_NO_ALPN) SSL_CTX_set_alpn_select_cb(ctx, select_alpn, NULL);
    if (srv->behaviour == SRV_REQUIRE_CLIENT) {
        X509_STORE_add_cert(SSL_CTX_get_cert_store(ctx), root_ca.cert);
        SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, NULL);
    }
    for (;;) {
        int c = accept(srv->fd, NULL, NULL);
        if (c < 0) break; /* the listening socket was shut down */
        if (srv->behaviour == SRV_SILENT) {
            char b[4096];
            while (recv(c, b, sizeof b, 0) > 0) {}
            close(c);
            continue;
        }
        SSL *ssl = SSL_new(ctx);
        SSL_set_fd(ssl, c);
        if (SSL_accept(ssl) == 1) {
            atomic_fetch_add(&srv->handshakes, 1);
            if (SSL_get0_peer_certificate(ssl)) atomic_fetch_add(&srv->client_certs, 1);
            char b[4096];
            int n;
            while ((n = SSL_read(ssl, b, sizeof b)) > 0)
                if (SSL_write(ssl, b, n) != n) break;
            SSL_shutdown(ssl);
        }
        SSL_free(ssl);
        close(c);
    }
    SSL_CTX_free(ctx);
    return NULL;
}

static void server_start_leaf(tls_server *srv, int behaviour, const identity *leaf) {
    memset(srv, 0, sizeof *srv);
    srv->behaviour = behaviour;
    srv->leaf = leaf;
    srv->fd = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t size = sizeof a;
    CHECK(bind(srv->fd, (struct sockaddr *)&a, sizeof a) == 0 && listen(srv->fd, 64) == 0);
    CHECK(getsockname(srv->fd, (struct sockaddr *)&a, &size) == 0);
    srv->port = ntohs(a.sin_port);
    CHECK(pthread_create(&srv->thread, NULL, server_main, srv) == 0);
}

static void server_start(tls_server *srv, int behaviour) {
    server_start_leaf(srv, behaviour, NULL);
}

static void identity_free(identity *id) {
    X509_free(id->cert);
    EVP_PKEY_free(id->key);
    free(id->pem);
    free(id->key_pem);
}

static void server_stop(tls_server *srv) {
    shutdown(srv->fd, SHUT_RDWR);
    close(srv->fd);
    pthread_join(srv->thread, NULL);
}

static int64_t tls_open(tls_server *srv, const char *host, const char *ca, const char *cert,
                        const char *key, const char *alpn, uint64_t deadline, int64_t *handle) {
    *handle = connect_port(srv->port);
    CHECK(*handle >= 1);
    return mk_os_tls_client(*handle, (const uint8_t *)host, strlen(host), strlen(host),
                            (const uint8_t *)ca, ca ? strlen(ca) : 0, (const uint8_t *)cert,
                            cert ? strlen(cert) : 0, (const uint8_t *)key, key ? strlen(key) : 0,
                            (const uint8_t *)alpn, alpn ? strlen(alpn) : 0, deadline);
}

static void echo_round(int64_t h) {
    uint8_t msg[300], back[300];
    for (size_t i = 0; i < sizeof msg; ++i) msg[i] = (uint8_t)(i * 7);
    uint64_t sent = 0, got = 0;
    while (sent < sizeof msg) {
        int64_t rc = mk_os_send(h, msg, sizeof msg, sent, sizeof msg - sent, now_ms() + SLACK_MS);
        CHECK(rc >= 1);
        sent += (uint64_t)rc;
    }
    while (got < sizeof back) {
        int64_t rc = mk_os_recv(h, back, sizeof back, got, sizeof back - got, now_ms() + SLACK_MS);
        CHECK(rc >= 1);
        got += (uint64_t)rc;
    }
    CHECK(!memcmp(msg, back, sizeof msg));
}

/* A raw OpenSSL client for the server rows: trusts root_ca, checks "localhost", presents
 * `cert` (chained through inter_ca) or no certificate, writes "ping" and expects it back. */
typedef struct { int port; const identity *cert; int outcome; pthread_t thread; } raw_client;

static void *raw_client_main(void *arg) {
    raw_client *c = arg;
    c->outcome = -1;
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    CHECK(ctx);
    SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION);
    CHECK(X509_STORE_add_cert(SSL_CTX_get_cert_store(ctx), root_ca.cert) == 1);
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    if (c->cert) {
        CHECK(SSL_CTX_use_certificate(ctx, c->cert->cert) == 1);
        CHECK(SSL_CTX_add1_chain_cert(ctx, inter_ca.cert) == 1);
        CHECK(SSL_CTX_use_PrivateKey(ctx, c->cert->key) == 1);
    }
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons((uint16_t)c->port),
                            .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    if (fd >= 0 && connect(fd, (struct sockaddr *)&a, sizeof a) == 0) {
        SSL *ssl = SSL_new(ctx);
        CHECK(ssl && SSL_set_fd(ssl, fd) == 1 && SSL_set1_host(ssl, "localhost") == 1);
        char b[4];
        /* In TLS 1.3 a refused client certificate surfaces at the client's first read. */
        if (SSL_connect(ssl) == 1 && SSL_write(ssl, "ping", 4) == 4 && SSL_read(ssl, b, 4) == 4 &&
            !memcmp(b, "ping", 4))
            c->outcome = 0;
        SSL_free(ssl);
    }
    if (fd >= 0) close(fd);
    SSL_CTX_free(ctx);
    ERR_clear_error();
    return NULL;
}

/* One server upgrade on loopback against raw_client. Returns the upgrade's status; on
 * success the server echoes four bytes, on failure the socket must already be closed. The
 * client completes its round exactly when the upgrade succeeded. */
static int64_t server_round(const char *ca, const char *chain, const identity *cert, bool client_auth) {
    int64_t l = listen_loopback();
    raw_client c = {.port = (int)port_of(l), .cert = cert, .outcome = -1};
    CHECK(pthread_create(&c.thread, NULL, raw_client_main, &c) == 0);
    int64_t s = mk_os_accept(l, now_ms() + SLACK_MS);
    CHECK(s >= 1);
    CHECK_EQ(mk_os_net_close(l), 0);
    const uint8_t *key = (const uint8_t *)server_id.key_pem;
    uint64_t key_len = strlen(server_id.key_pem);
    int64_t rc = client_auth
        ? mk_os_tls_server(s, (const uint8_t *)ca, strlen(ca), (const uint8_t *)chain, strlen(chain),
                           key, key_len, NULL, 0, now_ms() + SLACK_MS)
        : mk_os_tls_server_no_client_auth(s, (const uint8_t *)chain, strlen(chain), key, key_len,
                                          NULL, 0, now_ms() + SLACK_MS);
    if (rc == 0) {
        CHECK_EQ(mk_os_tcp_nodelay(s, 1), 0); /* D-213: a TLS stream is the same socket */
        uint8_t b[4];
        uint64_t got = 0;
        while (got < 4) {
            int64_t n = mk_os_recv(s, b, 4, got, 4 - got, now_ms() + SLACK_MS);
            CHECK(n >= 1);
            got += (uint64_t)n;
        }
        CHECK_EQ(mk_os_send(s, b, 4, 0, 4, now_ms() + SLACK_MS), 4);
        CHECK_EQ(mk_os_net_close(s), 0);
    } else {
        CHECK_EQ(mk_os_net_close(s), -EBADF);
    }
    CHECK(pthread_join(c.thread, NULL) == 0);
    CHECK_EQ(c.outcome == 0, rc == 0);
    return rc;
}

static void tls_tests(void) {
    tls_server srv, mtls, silent, noalpn;
    server_start(&srv, SRV_ECHO);
    server_start(&mtls, SRV_REQUIRE_CLIENT);
    server_start(&silent, SRV_SILENT);
    server_start(&noalpn, SRV_NO_ALPN);
    const char *alpn = "\x08http/1.1\x02h2";
    char *client_chain = concat(client_id.pem, inter_ca.pem);
    int64_t h;

    /* Verified against ca_pem by IP and by DNS name, ALPN selected, data echoed. */
    CHECK_EQ(tls_open(&srv, "127.0.0.1", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), 0);
    for (int k = 0; k < 200; ++k) {
        uint64_t len = pick_len();
        lent out = lent_new(len);
        int64_t rc = mk_os_tls_alpn(k % 7 == 0 ? forged(h) : h, out.buf, len);
        range(rc, 0, len < 255 ? (int64_t)len : 255, "os_tls_alpn");
        if (k % 7 == 0) CHECK_EQ(rc, -EBADF);
        else if (len >= 2) CHECK(rc == 2 && !memcmp(out.buf, "h2", 2));
        else CHECK_EQ(rc, -ENOBUFS);
        lent_check(&out, 0, rc >= 0 ? len : 0, "os_tls_alpn");
        lent_free(&out);
        len = k % 3 ? 4096 : pick_len();
        out = lent_new(len);
        rc = mk_os_tls_peer_der(k % 7 == 0 ? forged(h) : h, out.buf, len);
        range(rc, 1, (int64_t)len, "os_tls_peer_der");
        if (rc > 0) {
            unsigned char *der = NULL;
            int dlen = i2d_X509(server_id.cert, &der);
            CHECK(rc == dlen && !memcmp(out.buf, der, (size_t)dlen));
            OPENSSL_free(der);
        }
        lent_check(&out, 0, rc >= 0 ? len : 0, "os_tls_peer_der");
        lent_free(&out);
    }
    echo_round(h);
    CHECK_EQ(mk_os_tls_client(h, (const uint8_t *)"x", 1, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, 0), -EBADF); /* already TLS */
    CHECK_EQ(mk_os_shutdown(h, 1), 0);
    uint8_t b[8];
    CHECK_EQ(mk_os_recv(h, b, 8, 0, 8, now_ms() + SLACK_MS), 0);
    CHECK_EQ(mk_os_net_close(h), 0);
    CHECK_EQ(tls_open(&srv, "localhost", root_ca.pem, NULL, NULL, "\x02h2", now_ms() + SLACK_MS, &h), 0);
    echo_round(h);
    CHECK_EQ(mk_os_net_close(h), 0);

    /* No ALPN offered, and a server that selects none. */
    CHECK_EQ(tls_open(&srv, "127.0.0.1", root_ca.pem, NULL, NULL, NULL, now_ms() + SLACK_MS, &h), 0);
    CHECK_EQ(mk_os_tls_alpn(h, b, 8), 0);
    CHECK_EQ(mk_os_close(h), 0);
    CHECK_EQ(tls_open(&noalpn, "127.0.0.1", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), 0);
    CHECK_EQ(mk_os_tls_alpn(h, b, 8), 0);
    CHECK_EQ(mk_os_close(h), 0);

    /* Verification failures close the socket. */
    CHECK_EQ(tls_open(&srv, "wrong.invalid", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EPROTO);
    CHECK_EQ(mk_os_recv(h, b, 8, 0, 8, 0), -EBADF);
    CHECK_EQ(tls_open(&srv, "127.0.0.2", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EPROTO);
    CHECK_EQ(tls_open(&srv, "127.0.0.1", other_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EPROTO);
    CHECK_EQ(mk_os_net_close(h), -EBADF);

    /* A DNS name matches only a subjectAltName dNSName, and a wildcard only as the whole
     * left-most label (D-209): a leaf whose subject CN is the name but which has no SAN,
     * and a partial wildcard, are refused; a whole-label wildcard is accepted. */
    identity cn_only = make_identity("cn.example.test", &inter_ca, false, NULL);
    identity partial = make_identity("partial", &inter_ca, false, "DNS:f*.example.test");
    identity whole = make_identity("whole", &inter_ca, false, "DNS:*.example.test");
    tls_server cn_srv, partial_srv, whole_srv;
    server_start_leaf(&cn_srv, SRV_ECHO, &cn_only);
    server_start_leaf(&partial_srv, SRV_ECHO, &partial);
    server_start_leaf(&whole_srv, SRV_ECHO, &whole);
    CHECK_EQ(tls_open(&cn_srv, "cn.example.test", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EPROTO);
    CHECK_EQ(mk_os_net_close(h), -EBADF);
    CHECK_EQ(tls_open(&partial_srv, "foo.example.test", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EPROTO);
    CHECK_EQ(mk_os_net_close(h), -EBADF);
    CHECK_EQ(tls_open(&whole_srv, "foo.example.test", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), 0);
    echo_round(h);
    CHECK_EQ(mk_os_net_close(h), 0);

    /* Invalid arguments: refused, and the socket is closed. */
    const char *bad_alpn[] = {"\x00", "\x05h2", ("\x02h2\x03" "ab")};
    for (int i = 0; i < 3; ++i) {
        h = connect_port(srv.port);
        CHECK_EQ(mk_os_tls_client(h, (const uint8_t *)"127.0.0.1", 9, 9, (const uint8_t *)root_ca.pem,
                                  strlen(root_ca.pem), NULL, 0, NULL, 0, (const uint8_t *)bad_alpn[i],
                                  i == 0 ? 1 : strlen(bad_alpn[i]), now_ms() + SLACK_MS), -EINVAL);
        CHECK_EQ(mk_os_net_close(h), -EBADF);
    }
    CHECK_EQ(tls_open(&srv, "127.0.0.1", "not a certificate", NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
    CHECK_EQ(tls_open(&srv, "127.0.0.1", root_ca.pem, client_id.pem, NULL, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
    CHECK_EQ(tls_open(&srv, "127.0.0.1", root_ca.pem, client_id.pem, server_id.key_pem, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
    CHECK_EQ(tls_open(&srv, "127.0.0.1", root_ca.pem, "garbage", client_id.key_pem, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
    {
        BIO *bio = BIO_new(BIO_s_mem());
        PEM_write_bio_PrivateKey(bio, client_id.key, EVP_aes_128_cbc(), (unsigned char *)"pw", 2, NULL, NULL);
        char *data;
        long len = BIO_get_mem_data(bio, &data);
        char *enc = malloc((size_t)len + 1);
        memcpy(enc, data, (size_t)len);
        enc[len] = 0;
        BIO_free(bio);
        CHECK_EQ(tls_open(&srv, "127.0.0.1", root_ca.pem, client_chain, enc, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
        free(enc);
    }

    /* mTLS: a client chain through the intermediate; without it the server refuses at the
     * first receive (TLS 1.3 client authentication follows the client's Finished). */
    int before = atomic_load(&mtls.client_certs);
    CHECK_EQ(tls_open(&mtls, "localhost", root_ca.pem, client_chain, client_id.key_pem, alpn, now_ms() + SLACK_MS, &h), 0);
    echo_round(h);
    CHECK_EQ(atomic_load(&mtls.client_certs), before + 1);
    CHECK_EQ(mk_os_net_close(h), 0);
    CHECK_EQ(tls_open(&mtls, "localhost", root_ca.pem, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), 0);
    int64_t rc = mk_os_recv(h, b, 8, 0, 8, now_ms() + SLACK_MS);
    CHECK(rc < 0 && rc >= -4095);
    CHECK_EQ(mk_os_recv(h, b, 8, 0, 8, now_ms() + SLACK_MS), -EPIPE); /* the stream is broken */
    CHECK_EQ(mk_os_net_close(h), 0);

    /* Deadlines: a peer that never answers. */
    uint64_t t0 = now_ms();
    CHECK_EQ(tls_open(&silent, "127.0.0.1", root_ca.pem, NULL, NULL, alpn, t0 + 60, &h), -ETIMEDOUT);
    CHECK(now_ms() >= t0 + 60);
    CHECK_EQ(mk_os_close(h), -EBADF);

    /* The default store, through SSL_CERT_FILE, and the 0.1 upgrades. os_tls_client never
     * uses it: an empty ca_pem is refused and closes the socket even when SSL_CERT_FILE names
     * the right root, so an empty roots file cannot widen trust (D-208). */
    char ca_file[600];
    make_path(ca_file, sizeof ca_file, "roots.pem");
    FILE *f = fopen(ca_file, "w");
    fputs(root_ca.pem, f);
    fclose(f);
    setenv("SSL_CERT_FILE", ca_file, 1);
    CHECK_EQ(tls_open(&srv, "127.0.0.1", NULL, NULL, NULL, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
    CHECK_EQ(mk_os_net_close(h), -EBADF);
    CHECK_EQ(tls_open(&srv, "localhost", "", client_chain, client_id.key_pem, alpn, now_ms() + SLACK_MS, &h), -EINVAL);
    CHECK_EQ(mk_os_recv(h, b, 8, 0, 8, 0), -EBADF);
    /* os_tls_verified reads one fixed file and never the environment (D-211): with
     * SSL_CERT_FILE, or SSL_CERT_DIR, naming the test root it still refuses the peer. The
     * test builds then point the fixed file at the root (mk_rt_test_system_roots, compiled
     * only under MK_RT_TESTING) for the rows that need a trusted peer. */
    h = connect_port(srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"localhost", 9, 9, (const uint8_t *)"h2", 2, 2), -EPROTO);
    CHECK_EQ(mk_os_close(h), -EBADF);
    unsetenv("SSL_CERT_FILE");
    char roots_dir[600], hashed[700];
    make_path(roots_dir, sizeof roots_dir, "hashed-roots");
    CHECK(mkdir(roots_dir, 0700) == 0);
    CHECK((size_t)snprintf(hashed, sizeof hashed, "%s/%08lx.0", roots_dir,
                           X509_subject_name_hash(root_ca.cert)) < sizeof hashed);
    f = fopen(hashed, "w");
    CHECK(f != NULL);
    fputs(root_ca.pem, f);
    fclose(f);
    setenv("SSL_CERT_DIR", roots_dir, 1);
    h = connect_port(srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"localhost", 9, 9, (const uint8_t *)"h2", 2, 2), -EPROTO);
    CHECK_EQ(mk_os_close(h), -EBADF);
    unsetenv("SSL_CERT_DIR");
    mk_rt_test_system_roots = ca_file;
    h = connect_port(srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"localhost", 9, 9, (const uint8_t *)"h2", 2, 2), 0);
    echo_round(h);
    CHECK_EQ(mk_os_close(h), 0);
    h = connect_port(srv.port);
    CHECK_EQ(mk_os_tls_connect(h, (const uint8_t *)"anything", 8, 8, (const uint8_t *)"h2", 2, 2), 0);
    uint8_t der[2048];
    CHECK(mk_os_tls_peer_der(h, der, sizeof der) > 0);
    CHECK_EQ(mk_os_tls_peer_der(h, der, 10), -ENOBUFS);
    CHECK_EQ(mk_os_close(h), 0);
    h = connect_port(srv.port);
    CHECK_EQ(mk_os_tls_connect(h, (const uint8_t *)"x", 1, 1, (const uint8_t *)"zz", 2, 2), -EPROTO); /* ALPN not selected */
    CHECK_EQ(mk_os_close(h), -EBADF);
    h = connect_port(srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"x", 1, 1, (const uint8_t *)"h2", 2, 0), -EINVAL);
    CHECK_EQ(mk_os_close(h), -EBADF);
    /* The same name rules for os_tls_verified (D-209). */
    h = connect_port(cn_srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"cn.example.test", 15, 15, (const uint8_t *)"h2", 2, 2), -EPROTO);
    CHECK_EQ(mk_os_close(h), -EBADF);
    h = connect_port(partial_srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"foo.example.test", 16, 16, (const uint8_t *)"h2", 2, 2), -EPROTO);
    CHECK_EQ(mk_os_close(h), -EBADF);
    h = connect_port(whole_srv.port);
    CHECK_EQ(mk_os_tls_verified(h, (const uint8_t *)"foo.example.test", 16, 16, (const uint8_t *)"h2", 2, 2), 0);
    CHECK_EQ(mk_os_close(h), 0);
    mk_rt_test_system_roots = NULL;

    /* Server rows (D-210): os_tls_server requires a client certificate that chains to a
     * nonempty ca_pem. An empty ca_pem is refused before any TLS state and closes the
     * socket, so an empty CA file cannot turn client authentication off;
     * os_tls_server_no_client_auth is the explicit form that asks for no certificate. */
    char *server_chain = concat(server_id.pem, inter_ca.pem);
    CHECK_EQ(server_round(root_ca.pem, server_chain, &client_id, true), 0);
    CHECK_EQ(server_round(root_ca.pem, server_chain, NULL, true), -EPROTO);
    CHECK_EQ(server_round(other_ca.pem, server_chain, &client_id, true), -EPROTO);
    CHECK_EQ(server_round("", server_chain, NULL, true), -EINVAL);
    CHECK_EQ(server_round("", server_chain, &client_id, true), -EINVAL);
    CHECK_EQ(server_round(NULL, server_chain, NULL, false), 0);
    CHECK_EQ(server_round(NULL, server_chain, &client_id, false), 0);
    free(server_chain);
    server_stop(&cn_srv);
    server_stop(&partial_srv);
    server_stop(&whole_srv);
    identity_free(&cn_only);
    identity_free(&partial);
    identity_free(&whole);

    server_stop(&srv);
    server_stop(&mtls);
    server_stop(&silent);
    server_stop(&noalpn);
    free(client_chain);
    note("TLS rows: tls_client (CA, chains, mTLS, ALPN, deadline), tls_alpn, tls_peer_der, 0.1 upgrades");
}

/* --- crypto rows ---------------------------------------------------------------------- */

static void hex(const char *s, uint8_t *out) {
    for (size_t i = 0; s[2 * i]; ++i) sscanf(s + 2 * i, "%2hhx", &out[i]);
}

#ifdef MK_BLS
static void bls_rows(void) {
    /* Scalars one and two give the hash point and its double. Reference vectors:
     * blst 0.3.17 hash_to_g2("augabc", dst, no augmentation), p2_double for the
     * second vector, then p2_compress. Neither uses the signing function. */
    static const uint8_t one[33] = {1}, two[32] = {2}, zero[32] = {0};
    static const uint8_t dst[] = "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_AUG_";
    static const uint8_t msg[] = "abc-unused", aug[] = "aug";
    uint8_t hash[96], doubled[96], invalid[32];
    memset(invalid, 0xff, sizeof invalid);
    hex("9693ed0b67848864f3b16159c3a29ce4e98601f7137c88aa241ee22483a53a8c"
        "b7b3f94450e0c822bfb2a7a75109c0790e501bd91bf0f9e7582b869bcb1bfb24"
        "025f2391e3dcb15690bcfaa56b657d249202809e4c836fdc445734adf739adac", hash);
    hex("971e7aa87b2416ea8ddd2cc0739974c703418b265f8fd1a9654cfdf4cfe2a4be"
        "fce5bae5c64c34e9c23d78b2b1cbc8b709404a72496cad69fa709fbcf9073d3e"
        "152c339ea187f70d6285976c92de4be453bda19ed23a839e311318af0ffebc06", doubled);
    const struct {
        const uint8_t *key;
        uint64_t keylen, used, outcap;
        const uint8_t *expected;
    } cases[] = {
        {one, 32, 3, 96, hash}, {one, 32, 3, 137, hash}, {two, 32, 3, 96, doubled},
        {one, 31, 3, 96, NULL}, {one, 33, 3, 96, NULL},
        {one, 32, sizeof msg + 1, 96, NULL}, {one, 32, UINT64_MAX, 96, NULL},
        {one, 32, 3, 95, NULL}, {one, 32, 3, 0, NULL},
        {zero, 32, 3, 96, NULL}, {invalid, 32, 3, 96, NULL},
    };
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        /* H4: both calls must produce the same answer despite different initial bytes. */
        for (int repeat = 0; repeat < 2; ++repeat) {
            lent out = lent_new(cases[i].outcap);
            int64_t rc = mk_os_bls_sign(cases[i].key, cases[i].keylen, msg, sizeof msg,
                                        cases[i].used, dst, sizeof dst - 1, aug, sizeof aug - 1,
                                        out.buf, out.len);
            CHECK_EQ(rc, cases[i].expected ? 96 : -EINVAL);
            if (cases[i].expected) CHECK(!memcmp(out.buf, cases[i].expected, 96));
            lent_check(&out, 0, rc == 96 ? 96 : 0, "os_bls_sign");
            lent_free(&out);
        }
    }
    note("BLS: two vectors, repeated calls, invalid keys, lengths and output windows");
}
#endif

static void crypto_rows(void) {
    /* RFC 7748 §6.1 */
    uint8_t ask[32], bpk[32], shared[32], want_pub[32];
    hex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", ask);
    hex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f", bpk);
    hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", shared);
    hex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a", want_pub);
    /* S2-32a, H3 and H4. Equal input bytes at different addresses must give
     * the same written prefix even with different capacities and old contents. */
    uint64_t keys = 0x32a;
    for (int k = 0; k < 32; ++k) {
        uint8_t first[32], copy[32], a[32], b[40];
        for (size_t i = 0; i < sizeof first; ++i) first[i] = (uint8_t)rng_next(&keys);
        memcpy(copy, first, sizeof copy);
        memset(a, 0, sizeof a);
        memset(b, 0xa5, sizeof b);
        CHECK_EQ(mk_os_x25519_public(first, sizeof first, a, sizeof a), 32);
        CHECK_EQ(mk_os_x25519_public(copy, sizeof copy, b, sizeof b), 32);
        CHECK(!memcmp(first, copy, sizeof first));
        CHECK(!memcmp(a, b, sizeof a));
        for (size_t i = sizeof a; i < sizeof b; ++i) CHECK_EQ(b[i], 0xa5);
    }
    /* Invalid input or a one-byte-short window must leave the buffer intact. */
    uint8_t untouched[32];
    memset(untouched, 0xa5, sizeof untouched);
    CHECK_EQ(mk_os_x25519_public(ask, 31, untouched, sizeof untouched), -EINVAL);
    for (size_t i = 0; i < sizeof untouched; ++i) CHECK_EQ(untouched[i], 0xa5);
    CHECK_EQ(mk_os_x25519_public(ask, 32, untouched, 31), -EINVAL);
    for (size_t i = 0; i < sizeof untouched; ++i) CHECK_EQ(untouched[i], 0xa5);
    for (int k = 0; k < 300; ++k) {
        uint64_t len = k % 3 ? 32 + rng_next(&seed) % 8 : pick_len();
        uint64_t sklen = k % 5 ? 32 : pick_len();
        lent out = lent_new(len);
        int64_t rc = mk_os_x25519_public(ask, sklen, out.buf, len);
        range(rc, 32, 32, "os_x25519_public");
        if (sklen != 32 || len < 32) CHECK_EQ(rc, -EINVAL);
        else CHECK(rc == 32 && !memcmp(out.buf, want_pub, 32));
        lent_check(&out, 0, rc >= 0 ? 32 : 0, "os_x25519_public");
        lent_free(&out);
        out = lent_new(len);
        rc = mk_os_x25519_shared(ask, sklen, bpk, 32, out.buf, len);
        range(rc, 32, 32, "os_x25519_shared");
        if (rc == 32) CHECK(!memcmp(out.buf, shared, 32));
        lent_check(&out, 0, sklen == 32 && len >= 32 ? 32 : 0, "os_x25519_shared");
        lent_free(&out);
    }
    /* RFC 8439 §2.8.2 */
    uint8_t key[32], nonce[12], aad[12], tag[16];
    const char *plain = "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    hex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f", key);
    hex("070000004041424344454647", nonce);
    hex("50515253c0c1c2c3c4c5c6c7", aad);
    hex("1ae10b594f09e26a7e902ecbd0600691", tag);
    size_t pn = strlen(plain);
    uint8_t sealed[200], opened[200], sealed2[200];
    CHECK_EQ(mk_os_chacha_seal(key, 32, nonce, 12, aad, 12, 12, (const uint8_t *)plain, pn, pn, sealed, sizeof sealed), (int64_t)pn + 16);
    CHECK(!memcmp(sealed + pn, tag, 16));
    CHECK_EQ(mk_os_chacha_seal(key, 32, nonce, 12, aad, 12, 12, (const uint8_t *)plain, pn, pn, sealed2, sizeof sealed2), (int64_t)pn + 16);
    CHECK(!memcmp(sealed, sealed2, pn + 16)); /* H4 */
    CHECK_EQ(mk_os_chacha_open(key, 32, nonce, 12, aad, 12, 12, sealed, pn + 16, pn + 16, opened, sizeof opened), (int64_t)pn);
    CHECK(!memcmp(opened, plain, pn));
    for (int k = 0; k < 400; ++k) {
        uint64_t used = rng_next(&seed) % 4 ? pn : pick_count(pn);
        uint64_t len = k % 2 && used <= pn ? used + 16 + rng_next(&seed) % 4 : pick_len();
        uint64_t aadlen = k % 6 ? 12 : pick_count(12);
        lent out = lent_new(len);
        int64_t rc = mk_os_chacha_seal(key, k % 9 ? 32 : 31, nonce, 12, aad, 12, aadlen, (const uint8_t *)plain, pn, used, out.buf, len);
        bool valid = k % 9 && used <= pn && aadlen <= 12 && used + 16 <= len;
        range(rc, (int64_t)used + 16, (int64_t)used + 16, "os_chacha_seal");
        CHECK(valid ? rc == (int64_t)used + 16 : rc == -EINVAL);
        lent_check(&out, 0, valid ? used + 16 : 0, "os_chacha_seal");
        lent_free(&out);
        uint64_t sused = rng_next(&seed) % 4 ? pn + 16 : pick_count(pn + 16);
        len = k % 2 ? pn + rng_next(&seed) % 4 : pick_len();
        out = lent_new(len);
        rc = mk_os_chacha_open(key, 32, nonce, 12, aad, 12, 12, sealed, pn + 16, sused, out.buf, len);
        bool ovalid = sused <= pn + 16 && sused >= 16 && sused - 16 <= len;
        range(rc, ovalid ? (int64_t)sused - 16 : 0, ovalid ? (int64_t)sused - 16 : 0, "os_chacha_open");
        if (!ovalid) CHECK_EQ(rc, -EINVAL);
        else if (sused == pn + 16) CHECK_EQ(rc, (int64_t)pn);
        else CHECK_EQ(rc, -EBADMSG);
        lent_check(&out, 0, ovalid ? sused - 16 : 0, "os_chacha_open");
        lent_free(&out);
    }
    /* RFC 9106 §5.3 */
    uint8_t pass[32], salt[16], want_tag[32], ktag[32];
    memset(pass, 1, 32);
    memset(salt, 2, 16);
    hex("0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659", want_tag);
    /* The RFC vector also uses a secret and associated data, which this record does not take,
     * so the known answer is checked against OpenSSL called directly; H4 by calling twice. */
    uint8_t t1[32], t2[32];
    CHECK_EQ(mk_os_argon2id(pass, 32, 32, salt, 16, 32, 3, 4, t1, 32), 32);
    CHECK_EQ(mk_os_argon2id(pass, 32, 32, salt, 16, 32, 3, 4, t2, 32), 32);
    CHECK(!memcmp(t1, t2, 32));
    {
        EVP_KDF *kdf = EVP_KDF_fetch(NULL, "ARGON2ID", NULL);
        EVP_KDF_CTX *kctx = EVP_KDF_CTX_new(kdf);
        uint32_t iter = 3, lanes = 4, mem = 32, ver = 0x13;
        OSSL_PARAM p[] = {OSSL_PARAM_octet_string("pass", pass, 32), OSSL_PARAM_octet_string("salt", salt, 16),
                          OSSL_PARAM_uint32("iter", &iter), OSSL_PARAM_uint32("lanes", &lanes),
                          OSSL_PARAM_uint32("memcost", &mem), OSSL_PARAM_uint32("version", &ver), OSSL_PARAM_END};
        CHECK(EVP_KDF_derive(kctx, ktag, 32, p) == 1);
        EVP_KDF_CTX_free(kctx);
        EVP_KDF_free(kdf);
        CHECK(!memcmp(ktag, t1, 32));
        (void)want_tag;
    }
    for (int k = 0; k < 60; ++k) {
        uint64_t len = k % 2 ? 32 : pick_len(), used = k % 3 ? 32 : pick_count(32);
        uint32_t lanes = k % 5 ? 1 : (uint32_t)rng_next(&seed);
        lent out = lent_new(len);
        int64_t rc = mk_os_argon2id(pass, 32, used, salt, k % 7 ? 16 : 4, 8, 1, lanes, out.buf, len);
        range(rc, 32, 32, "os_argon2id");
        bool valid = len >= 32 && used <= 32 && k % 7 && lanes >= 1 && lanes <= 1;
        if (!(len >= 32 && used <= 32 && k % 7 && lanes >= 1 && lanes <= 0xffffff && 8 >= 8u * lanes)) CHECK_EQ(rc, -EINVAL);
        lent_check(&out, 0, len >= 32 ? 32 : 0, "os_argon2id");
        if (valid) CHECK_EQ(rc, 32);
        lent_free(&out);
    }
    /* ML-KEM-768: H4, and decapsulation agrees with an encapsulation by OpenSSL. */
    uint8_t mseed[64], pub1[1184], pub2[1184], ct[1088], ss[32], ss2[32];
    for (int i = 0; i < 64; ++i) mseed[i] = (uint8_t)i;
    CHECK_EQ(mk_os_mlkem768_public(mseed, 64, pub1, sizeof pub1), 1184);
    CHECK_EQ(mk_os_mlkem768_public(mseed, 64, pub2, sizeof pub2), 1184);
    CHECK(!memcmp(pub1, pub2, 1184));
    {
        EVP_PKEY *pk = EVP_PKEY_new_raw_public_key_ex(NULL, "ML-KEM-768", NULL, pub1, 1184);
        CHECK(pk);
        EVP_PKEY_CTX *ectx = EVP_PKEY_CTX_new_from_pkey(NULL, pk, NULL);
        size_t ctlen = sizeof ct, sslen = sizeof ss;
        CHECK(EVP_PKEY_encapsulate_init(ectx, NULL) == 1 && EVP_PKEY_encapsulate(ectx, ct, &ctlen, ss, &sslen) == 1);
        EVP_PKEY_CTX_free(ectx);
        EVP_PKEY_free(pk);
    }
    CHECK_EQ(mk_os_mlkem768_decap(mseed, 64, ct, 1088, ss2, 32), 32);
    CHECK(!memcmp(ss, ss2, 32));
    for (int k = 0; k < 60; ++k) {
        uint64_t len = k % 2 ? 1184 + k % 3 : pick_len();
        lent out = lent_new(len);
        int64_t rc = mk_os_mlkem768_public(mseed, k % 5 ? 64 : 63, out.buf, len);
        range(rc, 1184, 1184, "os_mlkem768_public");
        bool valid = k % 5 && len >= 1184;
        CHECK(valid ? rc == 1184 && !memcmp(out.buf, pub1, 1184) : rc == -EINVAL);
        lent_check(&out, 0, valid ? 1184 : 0, "os_mlkem768_public");
        lent_free(&out);
        len = k % 2 ? 32 : pick_len();
        out = lent_new(len);
        rc = mk_os_mlkem768_decap(mseed, 64, ct, k % 4 ? 1088 : 1087, out.buf, len);
        range(rc, 32, 32, "os_mlkem768_decap");
        valid = k % 4 && len >= 32;
        CHECK(valid ? rc == 32 && !memcmp(out.buf, ss, 32) : rc == -EINVAL);
        lent_check(&out, 0, valid ? 32 : 0, "os_mlkem768_decap");
        lent_free(&out);
    }
    /* ML-DSA-65: range only; a signature by OpenSSL verifies, a corrupted one does not. */
    {
        EVP_PKEY *dsa = EVP_PKEY_Q_keygen(NULL, NULL, "ML-DSA-65");
        CHECK(dsa);
        uint8_t pk[1952], sig[3309];
        size_t pklen = sizeof pk, siglen = sizeof sig;
        CHECK(EVP_PKEY_get_raw_public_key(dsa, pk, &pklen) == 1 && pklen == 1952);
        const uint8_t domain[] = "ctx", msg[] = "message";
        OSSL_PARAM opts[] = {OSSL_PARAM_octet_string("context-string", (void *)domain, 3), OSSL_PARAM_END};
        EVP_MD_CTX *mctx = EVP_MD_CTX_new();
        CHECK(EVP_DigestSignInit_ex(mctx, NULL, NULL, NULL, NULL, dsa, opts) == 1);
        CHECK(EVP_DigestSign(mctx, sig, &siglen, msg, 7) == 1 && siglen == 3309);
        EVP_MD_CTX_free(mctx);
        EVP_PKEY_free(dsa);
        CHECK_EQ(mk_os_mldsa65_verify(pk, 1952, sig, 3309, domain, 3, msg, 7, 7), 1);
        CHECK_EQ(mk_os_mldsa65_verify(pk, 1952, sig, 3309, domain, 3, msg, 7, 6), 0);
        sig[100] ^= 1;
        CHECK_EQ(mk_os_mldsa65_verify(pk, 1952, sig, 3309, domain, 3, msg, 7, 7), 0);
        CHECK_EQ(mk_os_mldsa65_verify(pk, 1952, sig, 3309, domain, 3, msg, 7, 8), -EINVAL);
        CHECK_EQ(mk_os_mldsa65_verify(pk, 1951, sig, 3309, domain, 3, msg, 7, 7), -EINVAL);
        uint8_t long_domain[300] = {'c', 't', 'x'}; /* a slice's length is never more than its bytes */
        for (int k = 0; k < 40; ++k) {
            int64_t rc = mk_os_mldsa65_verify(pk, 1952, sig, 3309, long_domain, pick_count(300) % 300, msg, 7, pick_count(7));
            range(rc, 0, 1, "os_mldsa65_verify");
        }
    }
    note("crypto rows: X25519, ChaCha20-Poly1305 (RFC vectors), Argon2id, ML-KEM-768, ML-DSA-65; H4 by double calls");
#ifdef MK_BLS
    bls_rows();
#else
    fprintf(stderr, "  skip  BLS: set MAKOTO_BLST_PREFIX to enable blst checks\n");
#endif
}

/* --- handle table: reuse, generations, exhaustion ------------------------------------- */

static void handle_tests(void) {
    int64_t prev = 0;
    for (int k = 0; k < 20000; ++k) {
        int64_t t = mk_os_tempfile();
        CHECK(t > prev); /* generations only grow */
        CHECK_EQ(mk_os_close(t), 0);
        CHECK_EQ(mk_os_close(t), -EBADF);
        CHECK_EQ(mk_os_sync(t), -EBADF);
        prev = t;
    }
    int64_t a = mk_os_tempfile();
    CHECK_EQ(mk_os_close(a), 0);
    int64_t b = mk_os_tempfile(); /* very likely the same slot */
    CHECK_EQ(a & 0xFFFFFF, b & 0xFFFFFF);
    CHECK_EQ(mk_os_sync(a), -EBADF);
    CHECK_EQ(mk_os_sync(b), 0);
    CHECK_EQ(mk_os_close(b), 0);
    note("handles: 20,000 opens never repeat a handle; a stale handle never names a slot's new occupant");
}

static void exhaustion_tests(uint32_t max_handles) {
    int64_t *h = calloc(max_handles + 1, sizeof *h);
    uint32_t n = 0;
    for (; n <= max_handles; ++n) {
        h[n] = mk_os_tempfile();
        if (h[n] < 0) break;
    }
    CHECK(n <= max_handles);
    CHECK_EQ(h[n], -EMFILE);
    CHECK(n + (uint32_t)wrong_count + 4 >= max_handles); /* the open handles of the suite */
    CHECK_EQ(mk_os_close(h[0]), 0);
    h[0] = mk_os_tempfile();
    CHECK(h[0] >= 1);
    for (uint32_t i = 0; i < n; ++i) CHECK_EQ(mk_os_close(h[i]), 0);
    /* The kernel's descriptor limit: errors propagate and nothing leaks. */
    struct rlimit old, low;
    CHECK(getrlimit(RLIMIT_NOFILE, &old) == 0);
    int fds = 0;
    for (int fd = 0; fd < 4096; ++fd) fds += fcntl(fd, F_GETFD) >= 0;
    CHECK_EQ(mk_os_close(make_file("row-limit", "x")), 0);
    low = old;
    low.rlim_cur = (rlim_t)fds + 8;
    CHECK(setrlimit(RLIMIT_NOFILE, &low) == 0);
    int spare[64], m = 0; /* take every remaining descriptor */
    while (m < 64 && (spare[m] = dup(2)) >= 0) ++m;
    CHECK(m < 64 && (errno == EMFILE || errno == ENFILE));
    int64_t t = mk_os_tempfile();
    CHECK(t == -EMFILE || t == -ENFILE);
    int64_t l = mk_os_listen((const uint8_t *)"127.0.0.1", 9, 9, 0, 1);
    CHECK(l == -EMFILE || l == -ENFILE);
    char at_limit[600];
    make_path(at_limit, sizeof at_limit, "row-limit");
    int64_t o = mk_os_open((const uint8_t *)at_limit, sizeof at_limit, strlen(at_limit), 0);
    CHECK(o == -EMFILE || o == -ENFILE);
    int64_t c = mk_os_connect((const uint8_t *)"127.0.0.1", 9, 9, 9, 1000);
    CHECK(c < 0); /* -EMFILE, or the resolver failing for want of a descriptor */
    for (int i = 0; i < m; ++i) close(spare[i]);
    CHECK(setrlimit(RLIMIT_NOFILE, &old) == 0);
    int after = 0;
    for (int fd = 0; fd < 4096; ++fd) after += fcntl(fd, F_GETFD) >= 0;
    CHECK_EQ(after, fds);
    free(h);
    note("exhaustion: max_handles gives -EMFILE and recovers; RLIMIT_NOFILE errors propagate, no descriptor leaks");
}

/* --- allocation failure at every index ------------------------------------------------ */

static void alloc_tests(void) {
    /* Heap entry points. */
    mk_rt_test_fail_alloc(1, false, ALLOC_HEAP);
    CHECK(mk_heap_alloc(10, 8) == NULL);
    void *p = mk_heap_alloc(10, 8);
    CHECK(p);
    memset(p, 0xAB, 10);
    mk_rt_test_fail_alloc(1, false, ALLOC_HEAP);
    CHECK(mk_heap_realloc(p, 10, 100000, 8) == NULL);
    for (int i = 0; i < 10; ++i) CHECK_EQ(((uint8_t *)p)[i], 0xAB); /* still owned, unchanged */
    p = mk_heap_realloc(p, 10, 100000, 8);
    CHECK(p && ((uint8_t *)p)[9] == 0xAB);
    mk_heap_free(p, 100000, 8);
    p = mk_heap_alloc(0, 1);
    CHECK(p);
    mk_heap_free(p, 0, 1);
    p = mk_heap_alloc(100, 4096);
    CHECK(p && ((uintptr_t)p & 4095) == 0);
    memset(p, 1, 100);
    p = mk_heap_realloc(p, 100, 9000, 4096);
    CHECK(p && ((uintptr_t)p & 4095) == 0 && ((uint8_t *)p)[99] == 1);
    mk_heap_free(p, 9000, 4096);
    mk_heap_free(NULL, 0, 1);
    CHECK(mk_heap_alloc(UINT64_MAX, 8) == NULL);
    p = mk_heap_realloc(NULL, 0, 16, 16);
    CHECK(p);
    mk_heap_free(p, 16, 16);

    /* A scenario of host operations, failing at each allocation index in turn. */
    uint64_t clean = 0;
    for (uint64_t at = 0;; ++at) {
        mk_rt_test_fail_alloc(at, false, ALLOC_ALL);
        int64_t d = open_path(dir_path, 2);
        int64_t t = mk_os_tempfile();
        int64_t l = mk_os_listen((const uint8_t *)"127.0.0.1", 9, 9, 0, 4);
        int64_t c = l >= 1 ? connect_port(mk_os_local_port(l)) : -1;
        int64_t s = l >= 1 ? mk_os_accept(l, now_ms() + SLACK_MS) : -1;
        uint64_t used = mk_rt_test_fail_alloc(0, false, 0);
        if (at == 0) clean = used;
        int64_t all[] = {d, t, l, c, s};
        for (int i = 0; i < 5; ++i) {
            range(all[i], 1, INT64_MAX, "allocation scenario");
            if (all[i] >= 1) CHECK_EQ(mk_os_close(all[i]), 0);
            else CHECK(all[i] == -ENOMEM || i >= 3);
        }
        if (at == 0) CHECK(d >= 1 && t >= 1 && l >= 1 && c >= 1 && s >= 1);
        if (at > clean) break;
    }
    note("allocation failure: heap entry points, and host operations failing at every allocation index");
}

struct spawn_probe { _Atomic int ran; };

static void probe_entry(void *block, void *ret) {
    (void)ret;
    atomic_fetch_add(&((struct spawn_probe *)block)->ran, 1);
}

static void spawn_alloc_tests(void) {
    struct spawn_probe probe = {0};
    uint64_t at = 1, failures = 0;
    for (;; ++at) {
        mk_rt_test_fail_alloc(at, false, ALLOC_ALL);
        uint64_t t = mk_rt_spawn(probe_entry, &probe, 64);
        mk_rt_test_fail_alloc(0, false, 0);
        if (!t) {
            failures++;
            continue;
        }
        mk_rt_join(t, NULL);
        if (at > 8) break; /* index 9 lies past every allocation event of one spawn */
    }
    /* At least the spawn event, the task record and the stack mapping; each fails it. */
    CHECK(failures >= 3 && failures < 8);
    CHECK_EQ((uint64_t)atomic_load(&probe.ran), at - failures);
    note("allocation failure: mk_rt_spawn fails cleanly at every allocation index and recovers");
}

/* --- tasks: busy handles, races, cancellation ----------------------------------------- */

struct blocked { int64_t h; int op; int64_t rc; uint64_t deadline; };

static void blocked_entry(void *block, void *ret) {
    (void)ret;
    struct blocked *b = block;
    uint8_t buf[16];
    b->rc = b->op == 0 ? mk_os_recv(b->h, buf, 16, 0, 16, b->deadline)
          : b->op == 1 ? mk_os_accept(b->h, b->deadline)
          : mk_os_sleep_until(b->deadline);
}

/* The task blocked on `h` holds its entry: a second operation sees -EBUSY. */
static void wait_blocked_at(int64_t h, const struct blocked *b, int line) {
    uint64_t deadline = now_ms() + SLACK_MS;
    int64_t rc;
    while ((rc = mk_os_local_port(h)) != -EBUSY) {
        if (now_ms() >= deadline) {
            fprintf(stderr, "%s:%d: no task came to block on the handle: os_local_port is %lld, "
                    "the task's result slot is %lld\n", __FILE__, line, (long long)rc, (long long)b->rc);
            abort();
        }
        mk_os_sleep_ms(1);
    }
}
#define wait_blocked(h) wait_blocked_at(h, &b, __LINE__)

struct poker { int64_t h; _Atomic bool stop; _Atomic uint64_t polls; };

static void poker_entry(void *block, void *ret) {
    (void)ret;
    struct poker *p = block;
    while (!atomic_load(&p->stop)) {
        int64_t rc = mk_os_local_port(p->h);
        CHECK(rc == -EBUSY || (rc >= 1 && rc <= 65535)); /* -EBUSY while a task is blocked */
        atomic_fetch_add(&p->polls, 1);
        mk_rt_yield();
    }
}

/* Non-blocking operations on other workers hold the handle for a moment. A blocking call
 * waits that out: it sees -EBUSY only when another task is blocked on the handle. */
static void momentary_hold_tests(void) {
    int64_t l = listen_loopback(), c, s;
    tcp_pair(l, &c, &s);
    struct poker p = {s, false, 0};
    uint64_t pokers[3];
    for (int i = 0; i < 3; ++i) CHECK((pokers[i] = mk_rt_spawn(poker_entry, &p, 0)) != 0);
    uint8_t buf[1];
    for (int i = 0; i < 2000; ++i) {
        CHECK_EQ(mk_os_send(c, (const uint8_t *)"x", 1, 0, 1, now_ms() + SLACK_MS), 1);
        CHECK_EQ(mk_os_recv(s, buf, 1, 0, 1, now_ms() + SLACK_MS), 1);
        CHECK_EQ(mk_os_send(s, buf, 1, 0, 1, now_ms() + SLACK_MS), 1);
        CHECK_EQ(mk_os_recv(c, buf, 1, 0, 1, now_ms() + SLACK_MS), 1);
    }
    atomic_store(&p.stop, true);
    for (int i = 0; i < 3; ++i) mk_rt_join(pokers[i], NULL);
    CHECK(atomic_load(&p.polls) > 0);
    CHECK_EQ(mk_os_net_close(c), 0);
    CHECK_EQ(mk_os_net_close(s), 0);
    CHECK_EQ(mk_os_net_close(l), 0);
    note("tasks: a momentary hold by another worker's operation is waited out, never -EBUSY");
}

static void busy_and_race_tests(void) {
    int64_t l = listen_loopback(), c, s;
    tcp_pair(l, &c, &s);
    struct blocked b = {s, 0, 1, MK_NO_DEADLINE_FOR_TESTS};
    uint64_t t = mk_rt_spawn(blocked_entry, &b, 0);
    CHECK(t);
    wait_blocked(s);
    uint8_t buf[16];
    CHECK_EQ(mk_os_recv(s, buf, 16, 0, 16, 0), -EBUSY);
    CHECK_EQ(mk_os_send(s, buf, 16, 0, 16, 0), -EBUSY);
    CHECK_EQ(mk_os_shutdown(s, 2), -EBUSY);
    CHECK_EQ(mk_os_tls_alpn(s, buf, 16), -EBUSY);
    CHECK_EQ(mk_os_tls_client(s, (const uint8_t *)"x", 1, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, 0), -EBUSY);
    CHECK_EQ(mk_os_send(c, (const uint8_t *)"hi", 2, 0, 2, 0), 2);
    mk_rt_join(t, NULL);
    CHECK_EQ(b.rc, 2);

    /* Close while a task waits: the wait ends with -EBADF, the handle is dead at once, and
     * the descriptor is released when the waiter leaves (the peer sees end of stream). */
    for (int k = 0; k < 100; ++k) {
        b = (struct blocked){s, 0, 1, MK_NO_DEADLINE_FOR_TESTS};
        t = mk_rt_spawn(blocked_entry, &b, 0);
        CHECK(t);
        if (k % 2) wait_blocked(s);
        CHECK_EQ(mk_os_net_close(s), 0);
        CHECK_EQ(mk_os_net_close(s), -EBADF);
        mk_rt_join(t, NULL);
        CHECK(b.rc == -EBADF);
        CHECK_EQ(mk_os_recv(c, buf, 16, 0, 16, now_ms() + SLACK_MS), 0);
        CHECK_EQ(mk_os_net_close(c), 0);
        tcp_pair(l, &c, &s);
    }
    /* Accept racing close. */
    for (int k = 0; k < 100; ++k) {
        int64_t l2 = listen_loopback();
        b = (struct blocked){l2, 1, 1, MK_NO_DEADLINE_FOR_TESTS};
        t = mk_rt_spawn(blocked_entry, &b, 0);
        CHECK(t);
        if (k % 3 == 0) wait_blocked(l2);
        if (k % 3 == 1) mk_rt_yield();
        CHECK_EQ(mk_os_net_close(l2), 0);
        mk_rt_join(t, NULL);
        CHECK(b.rc == -EBADF || b.rc >= 1);
    }
    /* Cancellation of a waiting receive and accept; deadlines. */
    b = (struct blocked){s, 0, 1, MK_NO_DEADLINE_FOR_TESTS};
    t = mk_rt_spawn(blocked_entry, &b, 0);
    CHECK(t);
    wait_blocked(s);
    mk_rt_cancel(t);
    mk_rt_join(t, NULL);
    CHECK_EQ(b.rc, -ECANCELED);
    b = (struct blocked){l, 1, 1, MK_NO_DEADLINE_FOR_TESTS};
    t = mk_rt_spawn(blocked_entry, &b, 0);
    CHECK(t);
    wait_blocked(l);
    mk_rt_cancel(t);
    mk_rt_join(t, NULL);
    CHECK_EQ(b.rc, -ECANCELED);
    uint64_t t0 = now_ms();
    b = (struct blocked){s, 0, 1, t0 + 50};
    t = mk_rt_spawn(blocked_entry, &b, 0);
    CHECK(t);
    mk_rt_join(t, NULL);
    CHECK_EQ(b.rc, -ETIMEDOUT);
    CHECK(now_ms() >= t0 + 50);
    CHECK_EQ(mk_os_net_close(c), 0);
    CHECK_EQ(mk_os_net_close(s), 0);
    CHECK_EQ(mk_os_net_close(l), 0);
    note("tasks: -EBUSY on a handle another task waits on; close/recv and close/accept races; cancellation; deadlines");
}

struct echo_job { int64_t listener, port; int clients, rounds; _Atomic int served; };

static void echo_server_conn(void *block, void *ret) {
    (void)ret;
    int64_t h = (int64_t)(intptr_t)block;
    uint8_t buf[512];
    for (;;) {
        int64_t n = mk_os_recv(h, buf, sizeof buf, 0, sizeof buf, now_ms() + SLACK_MS);
        if (n <= 0) break;
        int64_t off = 0;
        while (off < n) {
            int64_t w = mk_os_send(h, buf, sizeof buf, (uint64_t)off, (uint64_t)(n - off), now_ms() + SLACK_MS);
            CHECK(w >= 1);
            off += w;
        }
    }
    CHECK_EQ(mk_os_net_close(h), 0);
}

static void echo_acceptor(void *block, void *ret) {
    (void)ret;
    struct echo_job *j = block;
    uint64_t *conns = calloc((size_t)j->clients, sizeof *conns);
    for (int i = 0; i < j->clients; ++i) {
        int64_t h = mk_os_accept(j->listener, now_ms() + SLACK_MS);
        CHECK(h >= 1);
        conns[i] = mk_rt_spawn(echo_server_conn, (void *)(intptr_t)h, 0);
        CHECK(conns[i]);
    }
    for (int i = 0; i < j->clients; ++i) mk_rt_join(conns[i], NULL);
    free(conns);
}

static void echo_client(void *block, void *ret) {
    (void)ret;
    struct echo_job *j = block;
    /* Not os_local_port here: the acceptor waits on the listener, so it answers -EBUSY. */
    int64_t h = connect_port(j->port);
    if (h < 1) fprintf(stderr, "echo client: os_connect %lld\n", (long long)h);
    CHECK(h >= 1);
    uint8_t out[100], in[100];
    for (int r = 0; r < j->rounds; ++r) {
        for (int i = 0; i < 100; ++i) out[i] = (uint8_t)(r + i);
        for (int64_t sent = 0; sent < 100;) {
            int64_t w = mk_os_send(h, out, 100, (uint64_t)sent, (uint64_t)(100 - sent), now_ms() + SLACK_MS);
            CHECK(w >= 1);
            sent += w;
        }
        int64_t got = 0;
        while (got < 100) {
            int64_t n = mk_os_recv(h, in, 100, (uint64_t)got, (uint64_t)(100 - got), now_ms() + SLACK_MS);
            CHECK(n >= 1);
            got += n;
        }
        CHECK(!memcmp(in, out, 100));
    }
    CHECK_EQ(mk_os_shutdown(h, 1), 0);
    CHECK_EQ(mk_os_recv(h, in, 100, 0, 100, now_ms() + SLACK_MS), 0);
    CHECK_EQ(mk_os_net_close(h), 0);
    atomic_fetch_add(&j->served, 1);
}

struct file_job { int index; };

static void file_task(void *block, void *ret) {
    (void)ret;
    int index = ((struct file_job *)block)->index;
    char name[64];
    snprintf(name, sizeof name, "task-file-%d", index);
    for (int r = 0; r < 20; ++r) {
        int64_t h = make_file(name, "contents");
        uint8_t b[8];
        CHECK_EQ(mk_os_read_at(h, b, 8, 0, 8, 0), 8);
        CHECK(!memcmp(b, "contents", 8));
        CHECK_EQ(mk_os_sync(h), 0);
        CHECK_EQ(mk_os_close(h), 0);
    }
}

static void concurrency_tests(void) {
    /* A backlog for all 64 clients at once: a full queue may refuse a connection. */
#ifndef ECHO_BACKLOG
#define ECHO_BACKLOG 128
#endif
    struct echo_job j = {mk_os_listen((const uint8_t *)"127.0.0.1", 9, 9, 0, ECHO_BACKLOG), 0, 64, 50, 0};
    CHECK(j.listener >= 1);
    j.port = port_of(j.listener);
    uint64_t acceptor = mk_rt_spawn(echo_acceptor, &j, 0);
    uint64_t clients[64];
    for (int i = 0; i < 64; ++i) clients[i] = mk_rt_spawn(echo_client, &j, 0);
    for (int i = 0; i < 64; ++i) mk_rt_join(clients[i], NULL);
    mk_rt_join(acceptor, NULL);
    CHECK_EQ(atomic_load(&j.served), 64);
    CHECK_EQ(mk_os_net_close(j.listener), 0);
    struct file_job jobs[32];
    uint64_t t[32];
    for (int i = 0; i < 32; ++i) {
        jobs[i].index = i;
        t[i] = mk_rt_spawn(file_task, &jobs[i], 0);
    }
    for (int i = 0; i < 32; ++i) mk_rt_join(t[i], NULL);
    note("tasks: 64 echo clients x 50 rounds across workers; 32 tasks doing file I/O on the blocking pool");
}

/* --- driver --------------------------------------------------------------------------- */

/* Removes the suite's own scratch directory, entry by entry. */
static int remove_entry(const char *path, const struct stat *st, int type, struct FTW *ftw) {
    (void)st;
    (void)ftw;
    return type == FTW_DP ? rmdir(path) : unlink(path);
}

static int group_count;
static char **group_names;

/* Whether to run `group`: every group, or the ones named on the command line. */
static bool want(const char *group) {
    for (int i = 0; i < group_count; ++i)
        if (!strcmp(group_names[i], group)) return true;
    return group_count == 0;
}

static void root(void *ret) {
    int code = 0;
    if (!tasks_mode && want("alloc")) alloc_tests(); /* first, so the first handle chunk is allocated here */
    /* Handles of each kind other than files, for the wrong-kind rows. */
    int64_t l = listen_loopback(), c, s;
    tcp_pair(l, &c, &s);
    char path[600];
    make_path(path, sizeof path, "row-kind-lock");
    unlink(path);
    wrong_kinds[wrong_count++] = l;
    wrong_kinds[wrong_count++] = c;
    wrong_kinds[wrong_count++] = open_path(dir_path, 2);
    wrong_kinds[wrong_count++] = open_path(path, 3);
    for (int i = 0; i < wrong_count; ++i) CHECK(wrong_kinds[i] >= 1);
    if (want("env")) rows_env();
    if (want("paths")) rows_open_paths();
    if (want("fileio")) rows_file_io();
    if (want("dir")) rows_dir_snapshot_temp();
    if (want("additions")) rows_additions();
    if (want("time")) rows_time_rand_console();
    if (want("net")) rows_net();
    if (want("net")) rows_nodelay();
    if (want("net") || want("unix")) rows_unix();
    if (want("tls")) tls_tests();
    if (want("crypto")) crypto_rows();
    if (want("handles")) handle_tests();
    if (want("signal")) rows_signal();
    if (tasks_mode) {
        if (want("spawnalloc")) spawn_alloc_tests();
        if (want("momentary")) momentary_hold_tests();
        if (want("busy")) busy_and_race_tests();
        if (want("concurrency")) concurrency_tests();
    } else if (want("exhaustion")) {
        exhaustion_tests(128);
    }
    CHECK_EQ(mk_os_close(s), 0);
    for (int i = 0; i < wrong_count; ++i) CHECK_EQ(mk_os_close(wrong_kinds[i]), 0);
    memcpy(ret, &code, sizeof code);
}

int main(int argc, char **argv) {
    if (argc < 2 || (strcmp(argv[1], "thread") && strcmp(argv[1], "tasks"))) {
        fprintf(stderr, "usage: contracts thread|tasks [GROUP...]\n");
        return 2;
    }
    group_count = argc - 2;
    group_names = argv + 2;
    tasks_mode = !strcmp(argv[1], "tasks");
    signal(SIGPIPE, SIG_IGN); /* for the test's own TLS server; the runtime sets SO_NOSIGPIPE */
    setvbuf(stderr, NULL, _IONBF, 0);
    saved_argc = argc;
    saved_argv = argv;
    setenv("MK_CONTRACT_VALUE", "contract-value-0123456789", 1);
    setenv("MK_CONTRACT_EMPTY", "", 1);
    unsetenv("MK_CONTRACT_UNSET");
    const char *tmp = getenv("TMPDIR");
    snprintf(dir_path, sizeof dir_path, "%s/mk-contracts-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    CHECK(mkdtemp(dir_path));
    root_ca = make_identity("Test Root", NULL, true, NULL);
    other_ca = make_identity("Other Root", NULL, true, NULL);
    inter_ca = make_identity("Test Intermediate", &root_ca, true, NULL);
    server_id = make_identity("server", &inter_ca, false, "DNS:localhost,IP:127.0.0.1");
    client_id = make_identity("client", &inter_ca, false, "DNS:client.test");
    fprintf(stderr, "contracts: %s mode in %s\n", argv[1], dir_path);
    int code = -1;
    uint32_t stack = 256;
#if defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer)
    stack = 1024;
#endif
#endif
    const char *stack_env = getenv("MK_CONTRACT_STACK_KIB");
    if (stack_env && *stack_env) stack = (uint32_t)strtoul(stack_env, NULL, 10);
    if (tasks_mode) {
        mk_rt_main(argc, argv, root, &code, 4, stack); /* the default bound, 65,536 */
    } else {
        mk_rt_set_max_handles(128);
        mk_rt_main(argc, argv, root, &code, 0, 0);
    }
    if (nftw(dir_path, remove_entry, 16, FTW_DEPTH | FTW_PHYS) != 0)
        fprintf(stderr, "contracts: could not remove %s\n", dir_path);
    if (code == 0) fprintf(stderr, "contracts: %s passed (%s)\n", group_count ? "the named groups" : "all", argv[1]);
    return code;
}
