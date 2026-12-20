/* Network host operations of checked-native Makoto programs (net): TCP connect, listen,
 * accept, receive, send, shutdown and close, and, in builds with MK_TLS, the TLS 1.3
 * client with server verification, client certificates and ALPN (Kotowari 01 §8.11).
 *
 * Every socket is non-blocking. An operation that would block waits in the reactor of the
 * calling task's worker (rt_sched.c), or in poll(2) outside the task runtime, until its
 * deadline. Every entry point keeps its row of the host contract table (04 §9.12): invalid
 * arguments return a negative code without writing (H1), errors lie in [-4095, -1] (H2),
 * and a lent buffer is written only inside its window (H3). */
#include "rt_internal.h"
#include "rt_abi.h"

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>
#ifdef MK_TLS
#include <openssl/err.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#endif

#ifdef MSG_NOSIGNAL
#define SEND_FLAGS MSG_NOSIGNAL
#else
#define SEND_FLAGS 0 /* macOS: SO_NOSIGPIPE on every socket */
#endif

/* OpenSSL writes to its socket with write(2), which raises SIGPIPE on Linux when the peer
 * has gone; on macOS SO_NOSIGPIPE prevents it per socket. */
void mk_net_init(void) {
#if defined(MK_TLS) && MK_EPOLL
    struct sigaction ignore;
    memset(&ignore, 0, sizeof ignore);
    ignore.sa_handler = SIG_IGN;
    if (sigaction(SIGPIPE, &ignore, NULL) != 0) mk_rt_fatal("SIGPIPE could not be ignored");
#endif
}

static int socket_setup(int fd) {
    int flags = fcntl(fd, F_GETFL);
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0 || flags < 0 || fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0)
        return errno;
#ifdef SO_NOSIGPIPE
    int yes = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &yes, sizeof yes) != 0) return errno;
#endif
    return 0;
}

/* Name resolution runs on the blocking pool; it is not bounded by a deadline. */
struct resolve_job { const char *node, *service; int flags; struct addrinfo *list; int rc; };

static void resolve_run(void *arg) {
    struct resolve_job *j = arg;
    struct addrinfo hints;
    memset(&hints, 0, sizeof hints);
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_family = AF_UNSPEC;
    hints.ai_flags = j->flags;
    j->rc = getaddrinfo(j->node, j->service, &hints, &j->list);
}

static int64_t resolve(struct resolve_job *j) {
    j->list = NULL;
    mk_rt_offload(resolve_run, j);
    if (j->rc == 0) return 0;
    return j->rc == EAI_MEMORY ? -ENOMEM : -EHOSTUNREACH;
}

/* Contract: result >= 1. `ms` bounds the connection attempts; resolution is not bounded. */
int64_t mk_os_connect(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port, uint32_t ms) {
    char node[NI_MAXHOST], service[8];
    int64_t err = mk_string_arg(host, cap, n, node, sizeof node);
    if (err) return err;
    if (!port || !ms || ms > INT_MAX) return -EINVAL;
    if ((err = mk_rt_check_cancel())) return err;
    (void)snprintf(service, sizeof service, "%u", (unsigned)port);
    uint64_t deadline = mk_rt_now_ms() + ms;
    struct resolve_job job = {node, service, AI_NUMERICSERV, NULL, 0};
    if ((err = resolve(&job))) return err;
    int64_t result = -ECONNREFUSED;
    for (struct addrinfo *ai = job.list; ai; ai = ai->ai_next) {
        int fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) {
            result = mk_err(errno);
            continue;
        }
        int e = socket_setup(fd);
        if (!e) {
            e = connect(fd, ai->ai_addr, ai->ai_addrlen) == 0 ? 0 : errno;
            if (e == EINPROGRESS || e == EINTR) {
                int w = mk_rt_wait_fd(NULL, fd, MK_WAIT_WRITE, deadline);
                socklen_t size = sizeof e;
                if (w) e = -w;
                else if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &size) != 0) e = errno;
            }
        }
        if (!e) {
            result = mk_handle_save(fd, MK_STREAM, ms);
            break;
        }
        close(fd);
        result = mk_err(e);
        if (e == ECANCELED || e == ETIMEDOUT || mk_rt_now_ms() >= deadline) break;
    }
    freeaddrinfo(job.list);
    return result;
}

/* A listener bound with SO_REUSEADDR; port 0 picks a free port. Contract: result >= 1. */
int64_t mk_os_listen(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port, uint32_t backlog) {
    char node[NI_MAXHOST], service[8];
    int64_t err = mk_string_arg(host, cap, n, node, sizeof node);
    if (err) return err;
    if ((err = mk_rt_check_cancel())) return err;
    (void)snprintf(service, sizeof service, "%u", (unsigned)port);
    struct resolve_job job = {node, service, AI_PASSIVE | AI_NUMERICSERV, NULL, 0};
    if ((err = resolve(&job))) return err;
    int64_t result = -EADDRNOTAVAIL;
    int queue = backlog > INT_MAX ? INT_MAX : (int)backlog;
    for (struct addrinfo *ai = job.list; ai; ai = ai->ai_next) {
        int fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) {
            result = mk_err(errno);
            continue;
        }
        int yes = 1, e = socket_setup(fd);
        if (!e && (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes) != 0 ||
                   bind(fd, ai->ai_addr, ai->ai_addrlen) != 0 || listen(fd, queue) != 0))
            e = errno;
        if (!e) {
            result = mk_handle_save(fd, MK_LISTENER, 0);
            break;
        }
        close(fd);
        result = mk_err(e);
    }
    freeaddrinfo(job.list);
    return result;
}

/* Contract: 1 <= result <= 65535. */
int64_t mk_os_local_port(int64_t h) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_SOCKET_KINDS, &err);
    if (!e) return err;
    struct sockaddr_storage address;
    socklen_t size = sizeof address;
    int rc = getsockname(e->fd, (struct sockaddr *)&address, &size);
    int saved = errno;
    mk_handle_release(e);
    if (rc != 0) return mk_err(saved);
    unsigned port = 0;
    if (address.ss_family == AF_INET) port = ntohs(((struct sockaddr_in *)&address)->sin_port);
    else if (address.ss_family == AF_INET6) port = ntohs(((struct sockaddr_in6 *)&address)->sin6_port);
    return port ? (int64_t)port : -ENOTCONN;
}

/* Contract: result >= 1. */
int64_t mk_os_accept(int64_t listener, uint64_t deadline_ms) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(listener, MK_KIND(MK_LISTENER), &err);
    if (!e) return err;
    int fd = -1;
    err = mk_rt_check_cancel();
    while (!err) {
        fd = accept(e->fd, NULL, NULL);
        if (fd >= 0) break;
        int x = errno;
        if (x == EINTR || x == ECONNABORTED) continue;
        if (x != EAGAIN && x != EWOULDBLOCK) err = mk_err(x);
        else err = mk_rt_wait_fd(e, e->fd, MK_WAIT_READ, deadline_ms);
    }
    mk_handle_release(e);
    if (err) return err;
    int x = socket_setup(fd);
    if (x) {
        close(fd);
        return mk_err(x);
    }
    return mk_handle_save(fd, MK_STREAM, 0);
}

/* Receive or send on a held stream until some bytes move, the deadline passes, or an
 * error. A TLS send that stops after OpenSSL has taken bytes into a record it could not
 * yet transmit leaves the stream broken: a later call with other bytes would send that
 * record in their place, so every later receive and send returns -EPIPE instead. */
static int64_t stream_io(mk_entry *e, uint8_t *buf, size_t n, bool sending, uint64_t deadline) {
    for (;;) {
        int dir;
#ifdef MK_TLS
        if (e->tls) {
            if (e->broken) return -EPIPE;
            size_t count = 0;
            ERR_clear_error();
            errno = 0;
            int rc = sending ? SSL_write_ex(e->tls, buf, n, &count) : SSL_read_ex(e->tls, buf, n, &count);
            if (rc == 1) return (int64_t)count;
            int code = SSL_get_error(e->tls, rc), x = errno;
            if (code == SSL_ERROR_ZERO_RETURN) return sending ? -EPIPE : 0;
            if (code != SSL_ERROR_WANT_READ && code != SSL_ERROR_WANT_WRITE) {
                e->broken = true;
                SSL_set_quiet_shutdown(e->tls, 1);
                return code == SSL_ERROR_SYSCALL && x ? mk_err(x) : -EPROTO;
            }
            dir = code == SSL_ERROR_WANT_READ ? MK_WAIT_READ : MK_WAIT_WRITE;
            int w = mk_rt_wait_fd(e, e->fd, dir, deadline);
            if (w && sending) {
                e->broken = true;
                SSL_set_quiet_shutdown(e->tls, 1);
            }
            if (w) return w;
            continue;
        }
#endif
        ssize_t rc = sending ? send(e->fd, buf, n, SEND_FLAGS) : recv(e->fd, buf, n, 0);
        if (rc >= 0) return rc;
        int x = errno;
        if (x == EINTR) continue;
        if (x != EAGAIN && x != EWOULDBLOCK) return mk_err(x);
        dir = sending ? MK_WAIT_WRITE : MK_WAIT_READ;
        int w = mk_rt_wait_fd(e, e->fd, dir, deadline);
        if (w) return w;
    }
}

/* TCP and TLS streams. Contract: 0 <= result <= n (0 at end of stream); window
 * [start, start + n). */
int64_t mk_os_recv(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n,
                   uint64_t deadline_ms) {
    if (!mk_span_ok(cap, start, n) || n > SSIZE_MAX) return -EINVAL;
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    int64_t rc = n == 0 ? 0 : (err = mk_rt_check_cancel()) ? err : stream_io(e, out + start, (size_t)n, false, deadline_ms);
    mk_handle_release(e);
    return rc;
}

/* Contract: 0 <= result <= n; a success is at least 1, so n = 0 is refused. */
int64_t mk_os_send(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start, uint64_t n,
                   uint64_t deadline_ms) {
    if (!mk_span_ok(cap, start, n) || n == 0 || n > SSIZE_MAX) return -EINVAL;
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    int64_t rc = (err = mk_rt_check_cancel()) ? err
               : stream_io(e, (uint8_t *)(uintptr_t)(in + start), (size_t)n, true, deadline_ms);
    mk_handle_release(e);
    return rc;
}

/* how: 0 read, 1 write (a TLS stream first sends close_notify, without waiting), 2 both.
 * Never cancelled. Contract: result = 0. */
int64_t mk_os_shutdown(int64_t h, uint8_t how) {
    if (how > 2) return -EINVAL;
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
#ifdef MK_TLS
    if (e->tls && how != 0 && !e->broken) {
        ERR_clear_error();
        (void)SSL_shutdown(e->tls);
        ERR_clear_error();
    }
#endif
    int rc = shutdown(e->fd, how == 0 ? SHUT_RD : how == 1 ? SHUT_WR : SHUT_RDWR);
    int saved = errno;
    mk_handle_release(e);
    return rc == 0 ? 0 : mk_err(saved);
}

/* Streams and listeners; never cancelled. Contract: result = 0. */
int64_t mk_os_net_close(int64_t h) { return mk_handle_close(h, MK_SOCKET_KINDS); }

/* TCP_NODELAY on a connected stream (D-213): on 1 sends small writes at once, on 0 restores
 * Nagle's coalescing, the default of every stream. A TLS stream is the same socket. A
 * listener or a file handle is -EBADF; on above 1 is -EINVAL. Never cancelled and never
 * blocks. Contract: result = 0. */
int64_t mk_os_tcp_nodelay(int64_t h, uint8_t on) {
    if (on > 1) return -EINVAL;
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    int value = on;
    int rc = setsockopt(e->fd, IPPROTO_TCP, TCP_NODELAY, &value, sizeof value);
    int saved = errno;
    mk_handle_release(e);
    return rc == 0 ? 0 : mk_err(saved);
}

struct unix_job { char *path; struct stat st; int64_t result; };

/* The walk of os_path_stat: the last component's lstat, no link in any component. */
static void unix_check_run(void *arg) {
    struct unix_job *j = arg;
    const char *name;
    int64_t dir = mk_path_parent(j->path, &name, &j->st);
    if (dir >= 0) close((int)dir);
    j->result = dir < 0 ? dir : 0;
}

static int64_t unix_check(char *path, struct stat *st) {
    struct unix_job j;
    memset(&j, 0, sizeof j);
    j.path = path;
    mk_rt_offload(unix_check_run, &j);
    *st = j.st;
    return j.result;
}

/* The Unix stream socket at a canonical absolute path with no link in any component, the
 * last included (D-214). macOS has no public connectat(2), so the path is checked, then
 * connected to by name, then checked again: both walks open every directory without
 * following a link (os_path_stat's walk), the last component must be a socket
 * (-ENOTSOCK), and the second walk must find the same device and inode as the first, else
 * the connection is closed (-ESTALE). Between the walks the kernel resolves the name as
 * usual, so a process that can write to a directory on the path could point the
 * connection elsewhere and restore the path in that window; the caller's custody rule (an
 * owner-only parent) leaves that to the owner and root. The whole path must fit sun_path
 * (-ENAMETOOLONG). `ms` bounds the connection: a listener whose queue is full (EAGAIN on
 * Linux) is tried again until the deadline (-ETIMEDOUT). The result is a stream handle
 * like os_connect's. Contract: result >= 1. */
int64_t mk_os_unix_connect(const uint8_t *path, uint64_t cap, uint64_t n, uint32_t ms) {
    char p[PATH_MAX];
    int64_t err = mk_string_arg(path, cap, n, p, sizeof p);
    if (err) return err;
    if (!ms || ms > INT_MAX) return -EINVAL;
    struct sockaddr_un address;
    memset(&address, 0, sizeof address);
    address.sun_family = AF_UNIX;
    if (strlen(p) >= sizeof address.sun_path) return -ENAMETOOLONG;
    memcpy(address.sun_path, p, strlen(p));
    if ((err = mk_rt_check_cancel())) return err;
    uint64_t deadline = mk_rt_now_ms() + ms;
    struct stat before, after;
    if ((err = unix_check(p, &before))) return err;
    if (!S_ISSOCK(before.st_mode)) return -ENOTSOCK;
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    int e = fd < 0 ? errno : socket_setup(fd);
    while (!e) {
        if (connect(fd, (const struct sockaddr *)&address, (socklen_t)sizeof address) == 0) break;
        e = errno;
        if (e == EINPROGRESS || e == EINTR) {
            int w = mk_rt_wait_fd(NULL, fd, MK_WAIT_WRITE, deadline);
            socklen_t size = sizeof e;
            if (w) e = -w;
            else if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &size) != 0) e = errno;
            break;
        }
        if (e != EAGAIN && e != EWOULDBLOCK) break;
        uint64_t now = mk_rt_now_ms();
        if (now >= deadline) {
            e = ETIMEDOUT;
            break;
        }
        int w = mk_rt_sleep_until(now + 10 < deadline ? now + 10 : deadline);
        e = w ? -w : 0;
    }
    if (!e) {
        int64_t again = unix_check(p, &after);
        if (again) e = (int)-again;
        else if (after.st_dev != before.st_dev || after.st_ino != before.st_ino) e = ESTALE;
    }
    if (!e) return mk_handle_save(fd, MK_STREAM, ms);
    if (fd >= 0) close(fd);
    return mk_err(e);
}

void mk_net_tls_free(void *tls, bool broken) {
#ifdef MK_TLS
    if (!tls) return;
    ERR_clear_error();
    if (!broken) (void)SSL_shutdown(tls); /* sends close_notify; does not wait for the peer */
    SSL_free(tls);
    ERR_clear_error();
#else
    (void)tls;
    (void)broken;
#endif
}

#ifdef MK_TLS
/* --- TLS client -------------------------------------------------------------------------
 *
 * Verification. os_tls_verified and os_tls_client check the peer's chain and its DNS name
 * (SSL_set1_host) or IP address (X509_VERIFY_PARAM_set1_ip_asc). The trust store of
 * os_tls_verified is one fixed file, read when the operation runs: cert.pem in the
 * directory compiled into the archive (X509_get_default_cert_file). SSL_CERT_FILE and
 * SSL_CERT_DIR are not consulted, so the environment cannot change what it trusts
 * (Kotowari 01 §6.4, D-211).
 * A DNS name matches only a dNSName of the leaf's subjectAltName, never its subject CN,
 * and a wildcard only as the whole left-most label (D-209).
 * That of os_tls_client is exactly the certificates in ca_pem, which must be non-empty: an
 * empty ca_pem is -EINVAL and closes the socket, so a missing or empty roots file cannot
 * widen trust to whatever the default store or the environment names (D-208). A DNS name is
 * also sent as SNI; os_tls_connect sends SNI for every name and verifies nothing (SoraNet
 * authenticates the DER leaf in its own protocol). Every failure closes the socket, so no
 * plaintext use follows a failed upgrade. */

static int handshake(mk_entry *e, SSL *ssl, uint64_t deadline) {
    for (;;) {
        ERR_clear_error();
        int status = SSL_is_server(ssl) ? SSL_accept(ssl) : SSL_connect(ssl);
        if (status == 1) return 0;
        int code = SSL_get_error(ssl, status);
        if (code != SSL_ERROR_WANT_READ && code != SSL_ERROR_WANT_WRITE) return -EPROTO;
        int w = mk_rt_wait_fd(e, e->fd, code == SSL_ERROR_WANT_READ ? MK_WAIT_READ : MK_WAIT_WRITE, deadline);
        if (w) return w;
    }
}

static SSL_CTX *tls_context(bool verified, bool server) {
    SSL_CTX *ctx = SSL_CTX_new(server ? TLS_server_method() : TLS_client_method());
    if (!ctx) return NULL;
    if (verified) SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER |
        (server ? SSL_VERIFY_FAIL_IF_NO_PEER_CERT : 0), NULL);
    SSL_CTX_set_mode(ctx, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
    if (SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION) != 1 ||
        SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION) != 1) {
        SSL_CTX_free(ctx);
        return NULL;
    }
    return ctx;
}

/* Name checks and SNI for `name`, then the socket. 0 or a negative errno. */
static int64_t client_bind(SSL *ssl, mk_entry *e, const char *name, bool verified) {
    unsigned char ip[16];
    bool ip_literal = inet_pton(AF_INET, name, ip) == 1 || inet_pton(AF_INET6, name, ip) == 1;
    /* Only subjectAltName identifiers name the peer, never the subject CN, and a wildcard
     * must be the whole left-most label (RFC 9525 §6.3, D-209). */
    if (verified)
        SSL_set_hostflags(ssl, X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
    if (verified && !(ip_literal ? X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(ssl), name) == 1
                                 : SSL_set1_host(ssl, name) == 1))
        return -EINVAL;
    if ((!verified || !ip_literal) && SSL_set_tlsext_host_name(ssl, name) != 1) return -EINVAL;
    return SSL_set_fd(ssl, e->fd) == 1 ? 0 : -ENOMEM;
}

static bool verified_peer(SSL *ssl) {
    return SSL_get0_peer_certificate(ssl) && SSL_get_verify_result(ssl) == X509_V_OK;
}

#ifdef MK_RT_TESTING
/* Test builds only: the file os_tls_verified reads in place of the compiled-in one. */
const char *mk_rt_test_system_roots;
#endif

/* The trust store of os_tls_verified (D-211): exactly the certificates of the file compiled
 * into libcrypto, never a file or directory the environment names. A missing or unreadable
 * file leaves the store empty, so verification fails. */
static void load_system_roots(SSL_CTX *ctx) {
    const char *file = X509_get_default_cert_file();
#ifdef MK_RT_TESTING
    if (mk_rt_test_system_roots) file = mk_rt_test_system_roots;
#endif
    if (X509_STORE_load_file(SSL_CTX_get_cert_store(ctx), file) != 1) ERR_clear_error();
}

/* Fail an upgrade: free the TLS state, close the socket, return `err`. */
static int64_t upgrade_failed(mk_entry *e, SSL *ssl, int64_t err) {
    SSL_free(ssl);
    (void)mk_handle_close_held(e);
    return err;
}

/* The 0.1 upgrades: exactly one ALPN protocol, which the server must select (or, for
 * os_tls_verified, it may select none). The handshake is bounded by os_connect's timeout. */
static int64_t tls_upgrade(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                           const uint8_t *alpn, uint64_t ac, uint64_t an, bool verified) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    if (e->tls) {
        mk_handle_release(e);
        return -EBADF;
    }
    char name[NI_MAXHOST];
    err = mk_string_arg(host, cap, n, name, sizeof name);
    if (!err && (an == 0 || an > 255 || an > ac)) err = -EINVAL;
    if (!err) err = mk_rt_check_cancel();
    if (err) return upgrade_failed(e, NULL, err);
    unsigned char proto[256];
    proto[0] = (unsigned char)an;
    memcpy(proto + 1, alpn, (size_t)an);
    SSL_CTX *ctx = tls_context(verified, false);
    SSL *ssl = NULL;
    if (ctx && verified) load_system_roots(ctx);
    if (ctx) ssl = SSL_new(ctx);
    SSL_CTX_free(ctx);
    if (!ssl) return upgrade_failed(e, NULL, -ENOMEM);
    uint64_t deadline = e->timeout_ms ? mk_rt_now_ms() + e->timeout_ms : MK_NO_DEADLINE;
    if ((err = client_bind(ssl, e, name, verified)) ||
        (err = SSL_set_alpn_protos(ssl, proto, (unsigned)an + 1) == 0 ? 0 : -ENOMEM) ||
        (err = handshake(e, ssl, deadline)))
        return upgrade_failed(e, ssl, err);
    const unsigned char *selected = NULL;
    unsigned len = 0;
    SSL_get0_alpn_selected(ssl, &selected, &len);
    bool alpn_ok = (len == an && !memcmp(selected, alpn, len)) || (verified && len == 0);
    if (!SSL_get0_peer_certificate(ssl) || (verified && !verified_peer(ssl)) || !alpn_ok)
        return upgrade_failed(e, ssl, -EPROTO);
    e->tls = ssl;
    mk_handle_release(e);
    return 0;
}

/* Contract of both: result = 0. */
int64_t mk_os_tls_connect(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                          const uint8_t *alpn, uint64_t ac, uint64_t an) {
    return tls_upgrade(h, host, cap, n, alpn, ac, an, false);
}

int64_t mk_os_tls_verified(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                           const uint8_t *alpn, uint64_t ac, uint64_t an) {
    return tls_upgrade(h, host, cap, n, alpn, ac, an, true);
}

/* PEM input never prompts: an encrypted key fails. */
static int no_password(char *buf, int size, int rwflag, void *u) {
    (void)buf; (void)size; (void)rwflag; (void)u;
    return -1;
}

/* The PEM reader stopped at the end of its input rather than at an error. */
static bool pem_at_end(void) {
    unsigned long last = ERR_peek_last_error();
    bool end = ERR_GET_LIB(last) == ERR_LIB_PEM && ERR_GET_REASON(last) == PEM_R_NO_START_LINE;
    ERR_clear_error();
    return end;
}

/* Trust exactly the certificates of `pem` (at least one). */
static int64_t load_roots(SSL_CTX *ctx, const uint8_t *pem, uint64_t len) {
    BIO *bio = BIO_new_mem_buf(pem, (int)len);
    if (!bio) return -ENOMEM;
    X509_STORE *store = SSL_CTX_get_cert_store(ctx);
    int64_t err = 0;
    unsigned count = 0;
    X509 *cert;
    while (!err && (cert = PEM_read_bio_X509(bio, NULL, no_password, NULL))) {
        if (X509_STORE_add_cert(store, cert) != 1) err = -EINVAL;
        X509_free(cert);
        count++;
    }
    if (!err && (!pem_at_end() || count == 0)) err = -EINVAL;
    BIO_free(bio);
    return err;
}

/* The client certificate chain (leaf first) and its private key. */
static int64_t load_identity(SSL_CTX *ctx, const uint8_t *cert_pem, uint64_t cert_len,
                             const uint8_t *key_pem, uint64_t key_len) {
    BIO *certs = BIO_new_mem_buf(cert_pem, (int)cert_len);
    BIO *keys = BIO_new_mem_buf(key_pem, (int)key_len);
    int64_t err = certs && keys ? 0 : -ENOMEM;
    X509 *cert = err ? NULL : PEM_read_bio_X509(certs, NULL, no_password, NULL);
    if (!err && (!cert || SSL_CTX_use_certificate(ctx, cert) != 1)) err = -EINVAL;
    X509_free(cert);
    while (!err && (cert = PEM_read_bio_X509(certs, NULL, no_password, NULL))) {
        if (SSL_CTX_add0_chain_cert(ctx, cert) != 1) {
            X509_free(cert);
            err = -EINVAL;
        }
    }
    if (!err && !pem_at_end()) err = -EINVAL;
    EVP_PKEY *key = err ? NULL : PEM_read_bio_PrivateKey(keys, NULL, no_password, NULL);
    if (!err && (!key || SSL_CTX_use_PrivateKey(ctx, key) != 1 || SSL_CTX_check_private_key(ctx) != 1))
        err = -EINVAL;
    EVP_PKEY_free(key);
    BIO_free(certs);
    BIO_free(keys);
    ERR_clear_error();
    return err;
}

/* An ALPN wire-format list: entries of one length byte (1..255) and that many bytes. */
static bool alpn_list_ok(const uint8_t *p, uint64_t len) {
    if (len > 65535) return false;
    for (uint64_t i = 0; i < len; i += 1 + (uint64_t)p[i])
        if (p[i] == 0 || p[i] > len - i - 1) return false;
    return true;
}

static bool alpn_offered(const uint8_t *list, uint64_t len, const unsigned char *p, unsigned n) {
    for (uint64_t i = 0; i < len; i += 1 + (uint64_t)list[i])
        if (list[i] == n && !memcmp(list + i + 1, p, n)) return true;
    return false;
}

/* Contract: result = 0. In TLS 1.3 a server that rejects the client certificate does so
 * after the client's handshake has finished, so that rejection surfaces at the first
 * os_recv, not here. */
int64_t mk_os_tls_client(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                         const uint8_t *ca, uint64_t ca_len, const uint8_t *cert,
                         uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline_ms) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    if (e->tls) {
        mk_handle_release(e);
        return -EBADF;
    }
    char name[NI_MAXHOST];
    err = mk_string_arg(host, cap, n, name, sizeof name);
    /* An empty trust list is refused, never replaced by the default store (D-208). */
    if (!err && (!alpn_list_ok(alpn, alpn_len) || (cert_len == 0) != (key_len == 0) ||
                 ca_len == 0 || ca_len > INT_MAX || cert_len > INT_MAX || key_len > INT_MAX))
        err = -EINVAL;
    if (!err) err = mk_rt_check_cancel();
    if (err) return upgrade_failed(e, NULL, err);
    SSL_CTX *ctx = tls_context(true, false);
    if (!ctx) return upgrade_failed(e, NULL, -ENOMEM);
    err = load_roots(ctx, ca, ca_len);
    if (!err && cert_len) err = load_identity(ctx, cert, cert_len, key, key_len);
    SSL *ssl = err ? NULL : SSL_new(ctx);
    SSL_CTX_free(ctx);
    if (err || !ssl) return upgrade_failed(e, ssl, err ? err : -ENOMEM);
    if ((err = client_bind(ssl, e, name, true)) ||
        (err = alpn_len && SSL_set_alpn_protos(ssl, alpn, (unsigned)alpn_len) != 0 ? -ENOMEM : 0) ||
        (err = handshake(e, ssl, deadline_ms)))
        return upgrade_failed(e, ssl, err);
    const unsigned char *selected = NULL;
    unsigned len = 0;
    SSL_get0_alpn_selected(ssl, &selected, &len);
    if (!verified_peer(ssl) || (len && !alpn_offered(alpn, alpn_len, selected, len)))
        return upgrade_failed(e, ssl, -EPROTO);
    e->tls = ssl;
    mk_handle_release(e);
    return 0;
}

/* The list is borrowed only during SSL_accept. Reject no-overlap instead
 * of using the fallback protocol returned by SSL_select_next_proto. */
struct server_protocols { const uint8_t *data; unsigned len; };
static int select_protocol(SSL *ssl, const unsigned char **out, unsigned char *len,
                           const unsigned char *in, unsigned size, void *unused) {
    (void)unused;
    const struct server_protocols *p = SSL_get_app_data(ssl);
    unsigned char *choice = NULL;
    if (!p || SSL_select_next_proto(&choice, len, p->data, p->len, in, size) != OPENSSL_NPN_NEGOTIATED)
        return SSL_TLSEXT_ERR_ALERT_FATAL;
    *out = choice;
    return SSL_TLSEXT_ERR_OK;
}

/* The two server upgrades. With client_auth the client must present a certificate that
 * chains to ca_pem, which must be nonempty: an empty one is -EINVAL and closes the socket,
 * so an empty CA file cannot turn client authentication off (D-210). Without it no client
 * certificate is requested (os_tls_server_no_client_auth). */
static int64_t tls_server_upgrade(int64_t h, const uint8_t *ca, uint64_t ca_len,
                                  const uint8_t *cert, uint64_t cert_len, const uint8_t *key,
                                  uint64_t key_len, const uint8_t *alpn, uint64_t alpn_len,
                                  uint64_t deadline, bool client_auth) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    if (e->tls) {
        mk_handle_release(e);
        return -EBADF;
    }
    if (!cert_len || !key_len || !key || !cert || client_auth != (ca_len != 0) || (ca_len && !ca) ||
        (alpn_len && !alpn) || ca_len > INT_MAX || cert_len > INT_MAX || key_len > INT_MAX ||
        !alpn_list_ok(alpn, alpn_len))
        return upgrade_failed(e, NULL, -EINVAL);
    if ((err = mk_rt_check_cancel())) return upgrade_failed(e, NULL, err);
    SSL_CTX *ctx = tls_context(ca_len != 0, true);
    if (!ctx) return upgrade_failed(e, NULL, -ENOMEM);
    err = ca_len ? load_roots(ctx, ca, ca_len) : 0;
    if (!err) err = load_identity(ctx, cert, cert_len, key, key_len);
    if (alpn_len) SSL_CTX_set_alpn_select_cb(ctx, select_protocol, NULL);
    SSL *ssl = err ? NULL : SSL_new(ctx);
    SSL_CTX_free(ctx);
    if (err || !ssl) return upgrade_failed(e, ssl, err ? err : -ENOMEM);
    struct server_protocols protocols = { alpn, (unsigned)alpn_len };
    if (!SSL_set_app_data(ssl, &protocols) || SSL_set_fd(ssl, e->fd) != 1)
        return upgrade_failed(e, ssl, -ENOMEM);
    err = handshake(e, ssl, deadline);
    SSL_set_app_data(ssl, NULL);
    if (err) return upgrade_failed(e, ssl, err);
    const unsigned char *selected = NULL;
    unsigned len = 0;
    SSL_get0_alpn_selected(ssl, &selected, &len);
    if ((ca_len && !verified_peer(ssl)) || (alpn_len && !len) ||
        (len && !alpn_offered(alpn, alpn_len, selected, len)))
        return upgrade_failed(e, ssl, -EPROTO);
    e->tls = ssl;
    mk_handle_release(e);
    return 0;
}

int64_t mk_os_tls_server(int64_t h, const uint8_t *ca, uint64_t ca_len,
                         const uint8_t *cert, uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline) {
    return tls_server_upgrade(h, ca, ca_len, cert, cert_len, key, key_len, alpn, alpn_len,
                              deadline, true);
}

int64_t mk_os_tls_server_no_client_auth(int64_t h, const uint8_t *cert, uint64_t cert_len,
                                        const uint8_t *key, uint64_t key_len,
                                        const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline) {
    return tls_server_upgrade(h, NULL, 0, cert, cert_len, key, key_len, alpn, alpn_len,
                              deadline, false);
}

/* The peer's leaf certificate in DER. Contract: 1 <= result <= cap; window [0, cap). */
int64_t mk_os_tls_peer_der(int64_t h, uint8_t *out, uint64_t cap) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    int64_t result = -EBADF;
    if (e->tls) {
        X509 *cert = SSL_get0_peer_certificate(e->tls);
        int len = cert ? i2d_X509(cert, NULL) : -1;
        unsigned char *p = out;
        result = len <= 0 ? -EPROTO : (uint64_t)len > cap ? -ENOBUFS
               : i2d_X509(cert, &p) == len ? len : -EPROTO;
    }
    mk_handle_release(e);
    return result;
}

/* The selected ALPN protocol. Contract: 0 <= result <= min(255, cap); window [0, cap). */
int64_t mk_os_tls_alpn(int64_t h, uint8_t *out, uint64_t cap) {
    int64_t err;
    mk_entry *e = mk_handle_acquire(h, MK_KIND(MK_STREAM), &err);
    if (!e) return err;
    int64_t result = -EBADF;
    if (e->tls) {
        const unsigned char *selected = NULL;
        unsigned len = 0;
        SSL_get0_alpn_selected(e->tls, &selected, &len);
        result = len > cap ? -ENOBUFS : (int64_t)len;
        if (len && len <= cap) memcpy(out, selected, len);
    }
    mk_handle_release(e);
    return result;
}
#endif
