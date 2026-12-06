/* Checked-native byte I/O for the arm64 macOS bootstrap. Each Makoto slice
 * crosses this boundary with its actual length, separate from requested spans. */
#define _DARWIN_C_SOURCE
#define __STDC_WANT_LIB_EXT1__ 1
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#ifdef MK_OPENSSL
#include <openssl/crypto.h>
#endif
#ifdef MK_TLS
#include <openssl/err.h>
#include <openssl/ssl.h>
#endif

typedef enum { UNUSED, FILE_IO, DIRECTORY_IO, LOCK_IO, SOCKET_IO } mk_os_kind;
typedef struct {
    mk_os_kind kind;
    int fd;
    int64_t token;
    DIR *dir;
#ifdef MK_TLS
    SSL *tls;
    uint32_t timeout_ms;
#endif
} mk_os_entry;

enum { MK_OS_LIMIT = 128 };
static mk_os_entry entries[MK_OS_LIMIT];
static int64_t next_token = 1;
static int program_argc;
static char **program_argv;

/* The generated main calls this before anything else.
 *
 * OpenSSL loads its configuration file the first time the default library context is
 * used: openssl.cnf in the directory compiled into the archive, or the file OPENSSL_CONF
 * names. That file can activate provider modules and engines, which are code, set
 * default algorithm properties, and apply a TLS policy to every SSL_CTX. Settling the
 * question here, as the first OpenSSL call of the process, means no later call loads
 * one: the library runs with its built-in default provider and its own TLS defaults. */
void mk_os_init(int argc, char **argv) {
    program_argc = argc;
    program_argv = argv;
#ifdef MK_OPENSSL
    if (OPENSSL_init_crypto(OPENSSL_INIT_NO_LOAD_CONFIG, NULL) != 1) {
        fputs("makoto: OpenSSL could not be initialized without its configuration file\n", stderr);
        exit(EXIT_FAILURE);
    }
#endif
}

static mk_os_entry *lookup(int64_t token) {
    if (token <= 0) return NULL;
    for (unsigned i = 0; i < MK_OS_LIMIT; ++i)
        if (entries[i].kind != UNUSED && entries[i].token == token) return &entries[i];
    return NULL;
}

/* Record ownership even for directory streams; every failure closes fd. */
static int64_t save(int fd, mk_os_kind kind) {
    if (next_token < INT64_MAX) {
        for (unsigned i = 0; i < MK_OS_LIMIT; ++i) {
            mk_os_entry *e = &entries[i];
            if (e->kind != UNUSED) continue;
            if (kind == DIRECTORY_IO) {
                e->dir = fdopendir(fd);
                if (!e->dir) { int err = errno; close(fd); return -err; }
            }
            e->kind = kind;
            e->fd = fd;
            e->token = next_token++;
            return e->token;
        }
    }
    close(fd);
    return -EMFILE;
}

static int string_arg(const uint8_t *buf, uint64_t capacity, uint64_t used, char *out, size_t max) {
    if (!used || used > capacity || !buf) return -EINVAL;
    if (used >= max) return -ENAMETOOLONG;
    if (memchr(buf, 0, (size_t)used)) return -EINVAL;
    memcpy(out, buf, (size_t)used);
    out[used] = 0;
    return 0;
}

int64_t mk_os_arg(uint64_t i, uint8_t *out, uint64_t cap) {
    if (i >= (uint64_t)program_argc) return -ENOENT;
    size_t len = strlen(program_argv[i]);
    if (len > cap) return -ENOBUFS;
    if (len) memcpy(out, program_argv[i], len);
    return (int64_t)len;
}

int64_t mk_os_open(const uint8_t *path, uint64_t cap, uint64_t n, uint8_t mode) {
    char p[PATH_MAX];
    int err = string_arg(path, cap, n, p, sizeof(p));
    if (err) return err;
    int flags = O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
    mk_os_kind kind;
    switch (mode) {
        case 0:
        case 4: flags |= O_RDONLY; kind = FILE_IO; break;
        case 1: flags |= O_WRONLY | O_CREAT | O_EXCL; kind = FILE_IO; break;
        case 5: flags |= O_RDWR | O_CREAT | O_EXCL; kind = FILE_IO; break;
        case 2: flags |= O_RDONLY | O_DIRECTORY; kind = DIRECTORY_IO; break;
        case 3: flags |= O_RDWR | O_CREAT; kind = LOCK_IO; break;
        default: return -EINVAL;
    }
    int fd = open(p, flags, 0600);
    if (fd < 0) return -errno;
    struct stat st;
    if (fstat(fd, &st) < 0) err = -errno;
    else if (kind != DIRECTORY_IO && !S_ISREG(st.st_mode)) err = -EINVAL;
    else if (mode == 4 && (st.st_uid != geteuid() || (st.st_mode & 0077))) err = -EACCES;
    else if (kind == LOCK_IO && flock(fd, LOCK_EX | LOCK_NB)) err = -errno;
    if (err) { close(fd); return err; }
    return save(fd, kind);
}

int64_t mk_os_mkdir(const uint8_t *path, uint64_t cap, uint64_t n) {
    char p[PATH_MAX]; int err = string_arg(path, cap, n, p, sizeof(p));
    if (err) return err;
    return mkdir(p, 0700) == 0 ? 0 : -errno;
}

int64_t mk_os_unlink(const uint8_t *path, uint64_t cap, uint64_t n) {
    char p[PATH_MAX]; int err = string_arg(path, cap, n, p, sizeof(p));
    if (err) return err;
    return unlink(p) == 0 ? 0 : -errno;
}

int64_t mk_os_link(const uint8_t *src, uint64_t sc, uint64_t sn,
                   const uint8_t *dst, uint64_t dc, uint64_t dn) {
    char a[PATH_MAX], b[PATH_MAX];
    int err = string_arg(src, sc, sn, a, sizeof(a));
    if (!err) err = string_arg(dst, dc, dn, b, sizeof(b));
    if (err) return err;
    return link(a, b) == 0 ? 0 : -errno;
}

int64_t mk_os_dir_next(int64_t h, uint8_t *out, uint64_t cap) {
    mk_os_entry *e = lookup(h);
    if (!e || e->kind != DIRECTORY_IO) return -EBADF;
    for (;;) {
        errno = 0;
        struct dirent *item = readdir(e->dir);
        if (!item) return -errno;
        if (!strcmp(item->d_name, ".") || !strcmp(item->d_name, "..")) continue;
        size_t n = strlen(item->d_name);
        if (n > cap) return -ENOBUFS;
        memcpy(out, item->d_name, n);
        return (int64_t)n;
    }
}

/* tmpfile creates a private, anonymous read/write file. Retain an independent
 * close-on-exec descriptor for the same open file description. */
int64_t mk_os_tempfile(void) {
    FILE *file = tmpfile();
    if (!file) return -errno;
    int fd = fcntl(fileno(file), F_DUPFD_CLOEXEC, 0);
    int err = errno;
    fclose(file);
    if (fd < 0) return -err;
    return save(fd, FILE_IO);
}

/* Stable file identity and modification metadata. The caller retains ownership
 * of the descriptor and checks equality across its own reads and pathname re-open. */
int64_t mk_os_file_snapshot(int64_t h, uint8_t *out, uint64_t cap) {
    mk_os_entry *entry = lookup(h);
    if (!entry) return -EBADF;
    if (entry->kind != FILE_IO) return -EINVAL;
    if (cap < 64) return -ENOBUFS;
    struct stat st;
    int rc;
    do { rc = fstat(entry->fd, &st); } while (rc < 0 && errno == EINTR);
    if (rc < 0) return -errno;
    if (!S_ISREG(st.st_mode)) return -EINVAL;
#ifdef __APPLE__
    const struct timespec modified = st.st_mtimespec, changed = st.st_ctimespec;
#else
    const struct timespec modified = st.st_mtim, changed = st.st_ctim;
#endif
    const uint64_t words[8] = {
        (uint64_t)st.st_dev, (uint64_t)st.st_ino, (uint64_t)st.st_nlink,
        (uint64_t)st.st_size, (uint64_t)modified.tv_sec, (uint64_t)modified.tv_nsec,
        (uint64_t)changed.tv_sec, (uint64_t)changed.tv_nsec
    };
    for (unsigned i = 0; i < 8; ++i)
        for (unsigned j = 0; j < 8; ++j)
            out[8 * i + j] = (uint8_t)(words[i] >> (8 * j));
    return 64;
}

int64_t mk_os_sync(int64_t h) {
    mk_os_entry *e = lookup(h);
    if (!e || (e->kind != FILE_IO && e->kind != DIRECTORY_IO)) return -EBADF;
    int rc;
    do { rc = fsync(e->fd); } while (rc < 0 && errno == EINTR);
    return rc == 0 ? 0 : -errno;
}

int64_t mk_os_close(int64_t h) {
    mk_os_entry *e = lookup(h);
    if (!e) return -EBADF;
#ifdef MK_TLS
    if (e->tls) {
        /* The first call transmits close_notify. Closing does not wait for peer shutdown. */
        (void)SSL_shutdown(e->tls);
        SSL_free(e->tls);
    }
#endif
    int rc = e->dir ? closedir(e->dir) : close(e->fd);
    int result = rc == 0 ? 0 : -errno;
    *e = (mk_os_entry){0};
    return result;
}

int64_t mk_os_wipe(uint8_t *buf, uint64_t cap) {
    /* C11 Annex K requires this store to survive dead-store elimination. */
    if (!cap) return 0;
    int err = memset_s(buf, (size_t)cap, 0, (size_t)cap);
    return -err;
}

int64_t mk_os_random(uint8_t *buf, uint64_t cap, uint64_t n) {
    if (n > cap) return -EINVAL;
    if (n) arc4random_buf(buf, (size_t)n);
    return 0;
}

int64_t mk_os_unix_seconds(void) {
    struct timespec ts;
    return clock_gettime(CLOCK_REALTIME, &ts) == 0 ? (int64_t)ts.tv_sec : -errno;
}

int64_t mk_os_sleep_ms(uint32_t ms) {
    struct timespec ts = {.tv_sec = ms / 1000, .tv_nsec = (long)(ms % 1000) * 1000000L};
    while (nanosleep(&ts, &ts) < 0) if (errno != EINTR) return -errno;
    return 0;
}

int64_t mk_os_steady_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) < 0) return -errno;
    return ((int64_t)ts.tv_sec * 1000) + ts.tv_nsec / 1000000;
}

int64_t mk_os_connect(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port, uint32_t ms) {
    char node[NI_MAXHOST], service[6];
    int err = string_arg(host, cap, n, node, sizeof(node));
    if (err || !port || !ms || ms > INT_MAX) return err ? err : -EINVAL;
    (void)snprintf(service, sizeof(service), "%u", (unsigned)port);
    struct addrinfo hints = {.ai_socktype = SOCK_STREAM, .ai_family = AF_UNSPEC}, *list;
    if (getaddrinfo(node, service, &hints, &list) != 0) return -EHOSTUNREACH;
    int64_t result = -ECONNREFUSED, deadline = mk_os_steady_ms() + ms;
    for (struct addrinfo *ai = list; ai; ai = ai->ai_next) {
        int fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) { result = -errno; continue; }
        int yes = 1;
        struct timeval timeout = {.tv_sec = ms / 1000, .tv_usec = (int)(ms % 1000) * 1000};
        if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0 || fcntl(fd, F_SETFL, O_NONBLOCK) < 0 ||
            setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &yes, sizeof(yes)) ||
            setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof(timeout)) ||
            setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof(timeout))) {
            result = -errno; close(fd); continue;
        }
        err = connect(fd, ai->ai_addr, ai->ai_addrlen) == 0 ? 0 : errno;
        if (err == EINPROGRESS) {
            struct pollfd p = {.fd = fd, .events = POLLOUT};
            for (;;) {
                int64_t remaining = deadline - mk_os_steady_ms();
                if (remaining <= 0) { err = ETIMEDOUT; break; }
                int rc = poll(&p, 1, (int)remaining);
                if (rc < 0 && errno == EINTR) continue;
                socklen_t sz = sizeof(err);
                if (rc == 0) err = ETIMEDOUT;
                else if (rc < 0 || getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &sz)) err = errno;
                break;
            }
        }
        if (!err && fcntl(fd, F_SETFL, 0) == -1) err = errno;
        if (!err) {
            result = save(fd, SOCKET_IO);
#ifdef MK_TLS
            if (result > 0) lookup(result)->timeout_ms = ms;
#endif
            break;
        }
        close(fd); result = -err;
        if (mk_os_steady_ms() >= deadline) break;
    }
    freeaddrinfo(list);
    return result;
}

#ifdef MK_TLS
/* A fragmented handshake shares one monotonic deadline across all TLS records. */
static int handshake(SSL *ssl, const mk_os_entry *entry) {
    if (fcntl(entry->fd, F_SETFL, O_NONBLOCK) < 0) return -errno;
    int64_t deadline = mk_os_steady_ms() + entry->timeout_ms;
    for (;;) {
        ERR_clear_error();
        int status = SSL_connect(ssl);
        if (status == 1) return fcntl(entry->fd, F_SETFL, 0) == 0 ? 0 : -errno;
        int code = SSL_get_error(ssl, status);
        if (code != SSL_ERROR_WANT_READ && code != SSL_ERROR_WANT_WRITE) return -EPROTO;
        struct pollfd p = {.fd = entry->fd, .events = code == SSL_ERROR_WANT_READ ? POLLIN : POLLOUT};
        int64_t remaining = deadline - mk_os_steady_ms();
        if (remaining <= 0) return -ETIMEDOUT;
        status = poll(&p, 1, (int)remaining);
        if (status == 0) return -ETIMEDOUT;
        if (status < 0 && errno != EINTR) return -errno;
    }
}

/* SoraNet authenticates the DER leaf through its signed peer-identity exchange.
 * HTTPS verifies the requested hostname or IP against OpenSSL's default trust store:
 * the file SSL_CERT_FILE names, else cert.pem in the directory compiled into the
 * archive, and the hashed directory SSL_CERT_DIR names, else certs in that directory
 * (Kotowari 01, native host I/O). The store is read here, when the operation runs. */
static int64_t tls_client(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                          const uint8_t *alpn, uint64_t ac, uint64_t an, int verified) {
    mk_os_entry *e = lookup(h);
    if (!e || e->kind != SOCKET_IO || e->tls) return -EBADF;
    char name[NI_MAXHOST];
    int err = string_arg(host, cap, n, name, sizeof(name));
    if (err || an == 0 || an > 255 || an > ac) {
        (void)mk_os_close(h);
        return err ? err : -EINVAL;
    }
    unsigned char proto[256]; proto[0] = (unsigned char)an; memcpy(proto + 1, alpn, an);
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    SSL *ssl = NULL;
    if (ctx && verified) SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    if (ctx && (!verified || SSL_CTX_set_default_verify_paths(ctx) == 1) && SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION) == 1 &&
        SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION) == 1) ssl = SSL_new(ctx);
    SSL_CTX_free(ctx);
    unsigned char ip[16];
    int ip_literal = inet_pton(AF_INET, name, ip) == 1 || inet_pton(AF_INET6, name, ip) == 1;
    int name_ok = !verified;
    if (ssl && verified) {
        if (ip_literal)
            name_ok = X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(ssl), name);
        else
            name_ok = SSL_set1_host(ssl, name);
    }
    if (ssl && name_ok && SSL_set_fd(ssl, e->fd) == 1 &&
        ((verified && ip_literal) || SSL_set_tlsext_host_name(ssl, name) == 1) &&
        SSL_set_alpn_protos(ssl, proto, (unsigned)an + 1) == 0 && (err = handshake(ssl, e)) == 0) {
        const unsigned char *selected = NULL; unsigned len = 0;
        SSL_get0_alpn_selected(ssl, &selected, &len);
        if (SSL_get0_peer_certificate(ssl) &&
            (!verified || SSL_get_verify_result(ssl) == X509_V_OK) &&
            ((len == an && !memcmp(selected, alpn, len)) || (verified && !len))) {
            e->tls = ssl; return 0;
        }
    }
    SSL_free(ssl);
    (void)mk_os_close(h); /* No plaintext downgrade on a failed upgrade. */
    return err ? err : -EPROTO;
}

int64_t mk_os_tls_connect(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                          const uint8_t *alpn, uint64_t ac, uint64_t an) {
    return tls_client(h, host, cap, n, alpn, ac, an, 0);
}

int64_t mk_os_tls_verified(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                           const uint8_t *alpn, uint64_t ac, uint64_t an) {
    return tls_client(h, host, cap, n, alpn, ac, an, 1);
}

int64_t mk_os_tls_peer_der(int64_t h, uint8_t *out, uint64_t cap) {
    mk_os_entry *e = lookup(h);
    if (!e || !e->tls) return -EBADF;
    X509 *cert = SSL_get0_peer_certificate(e->tls);
    int n = cert ? i2d_X509(cert, NULL) : -1;
    if (n <= 0) return -EPROTO;
    if ((uint64_t)n > cap) return -ENOBUFS;
    unsigned char *p = out;
    return i2d_X509(cert, &p) == n ? n : -EPROTO;
}
static int64_t tls_result(SSL *tls, int rc, size_t bytes) {
    if (rc == 1) return (int64_t)bytes;
    int code = SSL_get_error(tls, rc);
    if (code == SSL_ERROR_ZERO_RETURN) return 0;
    if (code == SSL_ERROR_SYSCALL && errno) return -errno;
    return -EPROTO;
}
#endif

int64_t mk_os_read(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n) {
    mk_os_entry *e = lookup(h);
    if (!e || (e->kind != SOCKET_IO && e->kind != FILE_IO)) return -EBADF;
    if (start > cap || n > cap - start || n > SSIZE_MAX) return -EINVAL;
    if (!n) return 0;
#ifdef MK_TLS
    if (e->tls) {
        size_t count = 0; ERR_clear_error(); errno = 0;
        int rc = SSL_read_ex(e->tls, out + start, n, &count);
        return tls_result(e->tls, rc, count);
    }
#endif
    ssize_t rc;
    do { rc = read(e->fd, out + start, (size_t)n); } while (rc == -1 && errno == EINTR);
    return rc < 0 ? -errno : rc;
}

int64_t mk_os_read_at(int64_t h, uint8_t *out, uint64_t cap, uint64_t start,
                      uint64_t n, uint64_t position) {
    mk_os_entry *e = lookup(h);
    if (!e || e->kind != FILE_IO) return -EBADF;
    if (start > cap || n > cap - start || n > SSIZE_MAX || position > INT64_MAX
        || n > (uint64_t)INT64_MAX - position) return -EINVAL;
    if (!n) return 0;
    ssize_t rc;
    do { rc = pread(e->fd, out + start, (size_t)n, (off_t)position); }
    while (rc == -1 && errno == EINTR);
    return rc < 0 ? -errno : rc;
}

int64_t mk_os_write(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start, uint64_t n) {
    mk_os_entry *e = lookup(h);
    if (!e || (e->kind != SOCKET_IO && e->kind != FILE_IO)) return -EBADF;
    if (start > cap || n > cap - start || n > SSIZE_MAX) return -EINVAL;
    if (!n) return 0;
#ifdef MK_TLS
    if (e->tls) {
        size_t count = 0; ERR_clear_error(); errno = 0;
        int rc = SSL_write_ex(e->tls, in + start, n, &count);
        return tls_result(e->tls, rc, count);
    }
#endif
    ssize_t rc;
    do { rc = write(e->fd, in + start, (size_t)n); } while (rc == -1 && errno == EINTR);
    return rc < 0 ? -errno : rc;
}
