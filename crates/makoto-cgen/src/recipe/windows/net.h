/* The TCP part of rt_abi.h, included by services.c. Both Windows targets have
 * 64-bit SOCKETs and size_t, with 32-bit int and long. No SDK headers or CRT. */
typedef struct {
    uint16_t version, highest, max_sockets, max_datagram;
    char *vendor;
    char description[257], status[129];
} ws_data;
typedef struct ws_address {
    int flags, family, type, protocol;
    size_t length;
    WCHAR *canonical;
    void *address, *blob;
    size_t blob_size;
    void *provider;
    struct ws_address *next;
} ws_address;
typedef struct { uintptr_t internal, high; void *pointer; HANDLE event; } ws_overlapped;
typedef struct { unsigned count; uintptr_t sockets[1]; } ws_set;
typedef struct { long seconds, micros; } ws_time;
_Static_assert(sizeof(ws_data) == 408 && sizeof(ws_address) == 72 && sizeof(ws_overlapped) == 32 &&
               sizeof(ws_set) == 16 && sizeof(ws_time) == 8, "Winsock ABI");

WIN int WSAStartup(uint16_t, ws_data *);
WIN int WSAGetLastError(void);
WIN int GetAddrInfoExW(const WCHAR *, const WCHAR *, DWORD, void *, const ws_address *,
                       ws_address **, ws_time *, ws_overlapped *, void *, HANDLE *);
WIN int GetAddrInfoExCancel(HANDLE *);
WIN int GetAddrInfoExOverlappedResult(ws_overlapped *);
WIN void FreeAddrInfoExW(ws_address *);
WIN uintptr_t socket(int, int, int);
WIN int ioctlsocket(uintptr_t, long, unsigned long *);
WIN int setsockopt(uintptr_t, int, int, const void *, int);
WIN int getsockopt(uintptr_t, int, int, void *, int *);
WIN int getsockname(uintptr_t, void *, int *);
WIN int connect(uintptr_t, const void *, int);
WIN int bind(uintptr_t, const void *, int);
WIN int listen(uintptr_t, int);
WIN uintptr_t accept(uintptr_t, void *, int *);
WIN int select(int, ws_set *, ws_set *, ws_set *, const ws_time *);
WIN int send(uintptr_t, const void *, int, int);
WIN int recv(uintptr_t, void *, int, int);
WIN int shutdown(uintptr_t, int);
WIN int closesocket(uintptr_t);

enum { WS_WOULD_BLOCK = 10035, WS_SOL_SOCKET = 0xffff, WS_EXCLUSIVEADDRUSE = -5, WS_ERROR = 0x1007,
       WS_IPPROTO_TCP = 6, WS_TCP_NODELAY = 1 };

/* Use the same negative status codes as the other services hosts. Never
 * expose raw WSA error numbers outside the host contract's [-4095, -1]. */
static int ws_error(int code) {
    switch (code) {
    case 10004: return -4;
    case 10013: return -13;
    case 10022: return -22;
    case 10024: return -24;
    case WS_WOULD_BLOCK: return -11;
    case 10038: return -9;
    case 10040: return -90;
    case 10047: return -97;
    case 10048: return -98;
    case 10049: return -99;
    case 10050: return -100;
    case 10051: return -101;
    case 10053: return -103;
    case 10054: return -104;
    case 10055: return -105;
    case 10057: return -107;
    case 10058: return -32;
    case 10060: return -110;
    case 10061: return -111;
    case 10065: return -113;
    default: return -5;
    }
}

/* One process-wide Winsock lifetime. Startup can load protocol providers.
 * Do not occupy a scheduler worker while starting or waiting on another task. */
static int ws_start(void) {
    static int state; /* 0 idle, 1 starting, 2 ready, negative on failure */
    int status = __atomic_load_n(&state, __ATOMIC_ACQUIRE);
    if (status == 2) return 0;
    leave_worker();
    status = 0;
    if (__atomic_compare_exchange_n(&state, &status, 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        ws_data data;
        int error = WSAStartup(0x0202, &data);
        status = error ? ws_error(error) : 2;
        __atomic_store_n(&state, status, __ATOMIC_RELEASE);
    } else {
        while (status == 1) {
            Sleep(1);
            status = __atomic_load_n(&state, __ATOMIC_ACQUIRE);
        }
    }
    enter_worker();
    return status == 2 ? 0 : status;
}

static void close_socket(uintptr_t raw) { (void)closesocket(raw); }

static int ws_nonblocking(uintptr_t fd) {
    unsigned long on = 1;
    return ioctlsocket(fd, (long)0x8004667eUL /* FIONBIO */, &on) ? ws_error(WSAGetLastError()) : 0;
}

/* Keep a socket busy for one entire ABI call, including the retry after a
 * readiness notification. As in mk_handle_acquire, back off for a momentary
 * operation and return EBUSY if the holder has suspended its worker. */
enum { WS_IDLE, WS_ACTIVE, WS_BLOCKED };

static int64_t ws_acquire(int64_t h, unsigned kinds, slot **out) {
    slot *s = acquire(h, kinds);
    if (!s) return -9;
    while (!closing(s)) {
        unsigned state = WS_IDLE;
        if (__atomic_compare_exchange_n(&s->net_waiting, &state, WS_ACTIVE, false,
                                         __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
#ifdef MAKOTO_WINDOWS_CRYPTO
            // A failed TLS upgrade may have closed the stream between our
            // first check and acquiring the lock. Never fall back to TCP.
            if (closing(s)) {
                __atomic_store_n(&s->net_waiting, WS_IDLE, __ATOMIC_RELEASE);
                break;
            }
#endif
            *out = s;
            return 0;
        }
        if (state == WS_BLOCKED) { release(s); return -16; }
        Sleep(0);
    }
    release(s);
    return -9;
}

static void ws_release(slot *s) {
    __atomic_store_n(&s->net_waiting, WS_IDLE, __ATOMIC_RELEASE);
    release(s);
}

/* A slot reference keeps the socket alive until the waiter has exited.
 * Check cancellation and concurrent close at least once per select interval.
 * A new nonblocking connect uses both the write and exception sets. */
static int64_t ws_wait(slot *s, uintptr_t fd, bool writing, uint64_t deadline) {
    int64_t error = 0;
    for (;;) {
        if (s && closing(s)) { error = -9; break; }
        if ((error = cancelled())) break;
        uint64_t now = (uint64_t)mk_os_steady_ms();
        if (now >= deadline) { error = -110; break; }
        long ms = deadline - now > 20 ? 20 : (long)(deadline - now);
        ws_time timeout = {0, ms * 1000};
        ws_set ready = {1, {fd}}, failed = ready;
        if (s) __atomic_store_n(&s->net_waiting, WS_BLOCKED, __ATOMIC_RELEASE);
        leave_worker();
        int rc = select(0, writing ? NULL : &ready, writing ? &ready : NULL, s ? NULL : &failed, &timeout);
        int code = rc < 0 ? WSAGetLastError() : 0;
        enter_worker();
        if (s) __atomic_store_n(&s->net_waiting, WS_ACTIVE, __ATOMIC_RELEASE);
        if (s && closing(s)) { error = -9; break; }
        if ((error = cancelled())) break;
        if (rc > 0) break;
        if (rc < 0 && code != 10004) { error = ws_error(code); break; }
    }
    return error;
}

static int64_t ws_connect(uintptr_t fd, const ws_address *addr, uint64_t deadline) {
    if (connect(fd, addr->address, (int)addr->length) == 0) return 0;
    int code = WSAGetLastError();
    if (code != WS_WOULD_BLOCK) return ws_error(code);
    int64_t error = ws_wait(NULL, fd, true, deadline);
    if (error) return error;
    int size = sizeof code;
    if (getsockopt(fd, WS_SOL_SOCKET, WS_ERROR, &code, &size)) return ws_error(WSAGetLastError());
    return code ? ws_error(code) : 0;
}

static int ws_listen(uintptr_t fd, const ws_address *addr, uint32_t backlog) {
    int yes = 1;
    /* Winsock SO_REUSEADDR allows another listener on the same live endpoint. */
    if (setsockopt(fd, WS_SOL_SOCKET, WS_EXCLUSIVEADDRUSE, &yes, sizeof yes) ||
        bind(fd, addr->address, (int)addr->length) ||
        listen(fd, backlog > INT_MAX ? INT_MAX : (int)backlog)) return ws_error(WSAGetLastError());
    return 0;
}

/* All buffers, including the address-list pointer itself, must remain
 * live through completion even if cancellation wins the wait. */
static int ws_resolve(const WCHAR *node, const WCHAR *digits, bool listener, ws_address **list) {
    if (cancelled()) return -125;
    ws_address hints = {0};
    hints.flags = listener ? 1 : 0; /* AI_PASSIVE */
    hints.type = 1; /* SOCK_STREAM */
    hints.protocol = 6; /* IPPROTO_TCP */
    ws_overlapped pending = {0};
    pending.event = CreateEventW(NULL, 1, 0, NULL);
    if (!pending.event) return -12;
    task *t = current();
    HANDLE request = NULL;
    leave_worker();
    DWORD ready = 0;
    int rc = GetAddrInfoExW(node, digits, 0, NULL, &hints, list, NULL, &pending, NULL, &request);
    if (rc == 997) { /* WSA_IO_PENDING */
        HANDLE events[] = {pending.event, t ? t->cancel : NULL};
        ready = WaitForMultipleObjects(t ? 2 : 1, events, 0, UINT32_MAX);
        if (ready != 0) {
            // Completion may have raced the cancellation request. Only the
            // completion event licenses releasing the request's storage.
            (void)GetAddrInfoExCancel(&request);
            if (WaitForSingleObject(pending.event, UINT32_MAX) != 0) exit(1);
        }
        rc = GetAddrInfoExOverlappedResult(&pending);
    }
    CloseHandle(pending.event);
    enter_worker();
    if (cancelled()) return -125;
    if (ready > 1) return -5;
    return !rc ? 0 : rc == 8 ? -12 : -113;
}

/* Resolve IPv4 and IPv6 using the exact nonempty UTF-8 hostname prefix.
 * The connection attempts share one timeout measured after resolution. */
static int64_t ws_open(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port,
                       bool listener, uint32_t limit) {
    WCHAR node[1025], service[6];
    if (!host || !n || n > cap) return -22;
    if (n > 1024) return -36;
    for (uint64_t i = 0; i < n; ++i) if (!host[i]) return -22;
    int len = MultiByteToWideChar(65001, 8, (const char *)host, (int)n, node, 1024);
    if (!len) return -22;
    node[len] = 0;
    WCHAR *digits = service + 5;
    *digits = 0;
    do { *--digits = (WCHAR)('0' + port % 10); } while ((port /= 10));
    int64_t error = cancelled();
    if (error || (error = ws_start())) return error;
    ws_address *list = NULL;
    error = ws_resolve(node, digits, listener, &list);
    if (error) {
        if (list) FreeAddrInfoExW(list);
        return error;
    }
    uint64_t deadline = (uint64_t)mk_os_steady_ms() + limit;
    int64_t result = listener ? -99 : -111;
    for (ws_address *addr = list; addr; addr = addr->next) {
        if ((error = cancelled())) { result = error; break; }
        if (!listener && (uint64_t)mk_os_steady_ms() >= deadline) { result = -110; break; }
        if ((addr->family != 2 && addr->family != 23) || addr->length > INT_MAX) continue;
        uintptr_t fd = socket(addr->family, addr->type, addr->protocol);
        if (fd == UINTPTR_MAX) { result = ws_error(WSAGetLastError()); continue; }
        result = ws_nonblocking(fd);
        if (!result) result = listener ? ws_listen(fd, addr, limit) : ws_connect(fd, addr, deadline);
        if (!result) {
#ifdef MAKOTO_WINDOWS_CRYPTO
            result = save_handle_timed(fd, listener ? LISTENER : STREAM, listener ? 0 : limit);
#else
            result = save_handle(fd, listener ? LISTENER : STREAM);
#endif
            break;
        }
        close_socket(fd);
        if (result == -125 || result == -110) break;
    }
    FreeAddrInfoExW(list);
    return result;
}

int64_t mk_os_connect(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port, uint32_t ms) {
    if (!port || !ms || ms > INT_MAX) return -22;
    return ws_open(host, cap, n, port, false, ms);
}

int64_t mk_os_listen(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port, uint32_t backlog) {
    return ws_open(host, cap, n, port, true, backlog);
}

int64_t mk_os_local_port(int64_t h) {
    slot *s;
    int64_t result = ws_acquire(h, STREAM | LISTENER, &s);
    if (result) return result;
    /* Both sockaddr_in and sockaddr_in6 store the network-order port at byte 2. */
    uint64_t address[16];
    int size = sizeof address;
    if (getsockname(s->raw, address, &size)) result = ws_error(WSAGetLastError());
    else {
        const uint8_t *bytes = (const uint8_t *)address;
        int port = size >= 4 ? bytes[2] * 256 + bytes[3] : 0;
        result = port ? port : -107;
    }
    ws_release(s);
    return result;
}

int64_t mk_os_accept(int64_t h, uint64_t deadline) {
    slot *s;
    int64_t error = ws_acquire(h, LISTENER, &s);
    if (error) return error;
    error = cancelled();
    uintptr_t fd = UINTPTR_MAX;
    while (!error) {
        fd = accept(s->raw, NULL, NULL);
        if (fd != UINTPTR_MAX) break;
        int code = WSAGetLastError();
        if (code == 10004 || code == 10053) continue;
        error = code == WS_WOULD_BLOCK ? ws_wait(s, s->raw, false, deadline) : ws_error(code);
    }
    ws_release(s);
    if (error) return error;
    error = ws_nonblocking(fd);
    if (error) { close_socket(fd); return error; }
    return save_handle(fd, STREAM);
}

/* Try before testing the deadline, so a past deadline still takes ready data.
 * Each successful transfer describes just one (possibly short) send or recv. */
static int64_t ws_io(int64_t h, const uint8_t *in, uint8_t *out, uint64_t cap,
                     uint64_t start, uint64_t n, uint64_t deadline) {
    if (start > cap || n > cap - start || n > INT_MAX || (n && !in && !out)) return -22;
    slot *s;
    int64_t rc = ws_acquire(h, STREAM, &s);
    if (rc) return rc;
    while (n && !rc) {
        if ((rc = cancelled())) break;
#ifdef MAKOTO_WINDOWS_CRYPTO
        if (s->tls) {
            rc = mk_tls_io(s->tls, s, in ? in + start : NULL, out ? out + start : NULL, n, deadline);
            break;
        }
#endif
        rc = in ? send(s->raw, in + start, (int)n, 0) : recv(s->raw, out + start, (int)n, 0);
        if (rc >= 0) {
            if (in && !rc) rc = -32;
            break;
        }
        int code = WSAGetLastError();
        if (code == 10004) { rc = 0; continue; }
        rc = code == WS_WOULD_BLOCK ? ws_wait(s, s->raw, in != NULL, deadline) : ws_error(code);
    }
    ws_release(s);
    return rc;
}

int64_t mk_os_recv(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n, uint64_t deadline) {
    return ws_io(h, NULL, out, cap, start, n, deadline);
}

int64_t mk_os_send(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start, uint64_t n, uint64_t deadline) {
    return n ? ws_io(h, in, NULL, cap, start, n, deadline) : -22;
}

int64_t mk_os_shutdown(int64_t h, uint8_t how) {
    if (how > 2) return -22;
    slot *s;
    int64_t result = ws_acquire(h, STREAM, &s);
    if (result) return result;
#ifdef MAKOTO_WINDOWS_CRYPTO
    if (s->tls && how != 0) mk_tls_shutdown(s->tls);
#endif
    if (shutdown(s->raw, how)) result = ws_error(WSAGetLastError());
    ws_release(s);
    return result;
}

int64_t mk_os_net_close(int64_t h) { return close_handle(h, STREAM | LISTENER); }

/* D-214: no Unix domain sockets in this runtime yet (Windows has AF_UNIX since 10 1803,
 * but nothing here is built or run on Windows). Nothing is opened. */
int64_t mk_os_unix_connect(const uint8_t *path, uint64_t cap, uint64_t n, uint32_t ms) {
    (void)path;
    (void)cap;
    (void)n;
    (void)ms;
    return -95; // ENOTSUP
}

/* D-213: TCP_NODELAY on a connected stream, plain or TLS; a listener is -EBADF. */
int64_t mk_os_tcp_nodelay(int64_t h, uint8_t on) {
    if (on > 1) return -22;
    slot *s;
    int64_t result = ws_acquire(h, STREAM, &s);
    if (result) return result;
    int value = on;
    if (setsockopt(s->raw, WS_IPPROTO_TCP, WS_TCP_NODELAY, &value, sizeof value))
        result = ws_error(WSAGetLastError());
    ws_release(s);
    return result;
}
#ifdef MAKOTO_WINDOWS_CRYPTO

int64_t mk_tls_wait(slot *s, int writing, uint64_t deadline) {
    return ws_wait(s, s->raw, writing != 0, deadline);
}

static int64_t ws_upgrade(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                          const uint8_t *ca, uint64_t ca_len, const uint8_t *cert, uint64_t cert_len,
                          const uint8_t *key, uint64_t key_len, const uint8_t *alpn, uint64_t ac,
                          uint64_t an, enum mk_tls_mode mode, uint64_t deadline,
                          bool no_client_auth) {
    slot *s;
    int64_t err = ws_acquire(h, STREAM, &s);
    if (err) return err;
    if (s->tls) { ws_release(s); return -9; }
    if (mode != MK_TLS_CLIENT && mode != MK_TLS_SERVER) {
        uint32_t ms = s->timeout_ms;
        deadline = ms ? (uint64_t)mk_os_steady_ms() + ms : UINT64_MAX;
    }
    mk_tls *session = NULL;
    if (n > cap || an > ac) err = -22;
    // os_tls_client trusts exactly ca_pem, and os_tls_server requires a client certificate
    // chaining to it: an empty one is refused (D-208, D-210), never replaced by the default
    // store or read as "no client authentication", which only
    // os_tls_server_no_client_auth asks for. The stream is closed below like any rejected
    // argument.
    if ((mode == MK_TLS_CLIENT || (mode == MK_TLS_SERVER && !no_client_auth)) && ca_len == 0)
        err = -22;
    if (no_client_auth && ca_len != 0) err = -22;
    if (!err) err = cancelled();
    if (!err) {
        // Loading the trust store can touch the file system.
        __atomic_store_n(&s->net_waiting, WS_BLOCKED, __ATOMIC_RELEASE);
        leave_worker();
        err = mk_tls_prepare(&session, s->raw, mode, host, n, ca, ca_len, cert, cert_len,
                             key, key_len, alpn, an);
        enter_worker();
        __atomic_store_n(&s->net_waiting, WS_ACTIVE, __ATOMIC_RELEASE);
        if (!err) err = closing(s) ? -9 : cancelled();
    }
    if (!err) err = mk_tls_handshake(session, s, mode, alpn, an, deadline);
    if (err) {
        // Remove the public handle before releasing the exclusive operation.
        // Even a rejected argument must not leave a usable plaintext stream.
        (void)close_handle(h, STREAM);
        mk_tls_free(session);
    } else {
        s->tls = session;
    }
    ws_release(s);
    return err;
}

int64_t mk_os_tls_connect(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                          const uint8_t *alpn, uint64_t ac, uint64_t an) {
    return ws_upgrade(h, host, cap, n, NULL, 0, NULL, 0, NULL, 0, alpn, ac, an, MK_TLS_CONNECT, 0, false);
}

int64_t mk_os_tls_verified(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                           const uint8_t *alpn, uint64_t ac, uint64_t an) {
    return ws_upgrade(h, host, cap, n, NULL, 0, NULL, 0, NULL, 0, alpn, ac, an, MK_TLS_VERIFIED, 0, false);
}

int64_t mk_os_tls_client(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                         const uint8_t *ca, uint64_t ca_len, const uint8_t *cert, uint64_t cert_len,
                         const uint8_t *key, uint64_t key_len, const uint8_t *alpn,
                         uint64_t alpn_len, uint64_t deadline) {
    return ws_upgrade(h, host, cap, n, ca, ca_len, cert, cert_len, key, key_len,
                      alpn, alpn_len, alpn_len, MK_TLS_CLIENT, deadline, false);
}

int64_t mk_os_tls_server(int64_t h, const uint8_t *ca, uint64_t ca_len,
                         const uint8_t *cert, uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline) {
    return ws_upgrade(h, NULL, 0, 0, ca, ca_len, cert, cert_len, key, key_len,
                      alpn, alpn_len, alpn_len, MK_TLS_SERVER, deadline, false);
}

int64_t mk_os_tls_server_no_client_auth(int64_t h, const uint8_t *cert, uint64_t cert_len,
                                        const uint8_t *key, uint64_t key_len,
                                        const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline) {
    return ws_upgrade(h, NULL, 0, 0, NULL, 0, cert, cert_len, key, key_len,
                      alpn, alpn_len, alpn_len, MK_TLS_SERVER, deadline, true);
}

static int64_t ws_tls_read(int64_t h, uint8_t *out, uint64_t cap, bool der) {
    slot *s;
    int64_t result = ws_acquire(h, STREAM, &s);
    if (result) return result;
    result = s->tls ? mk_tls_info(s->tls, out, cap, der) : -9;
    ws_release(s);
    return result;
}

int64_t mk_os_tls_peer_der(int64_t h, uint8_t *out, uint64_t cap) {
    return ws_tls_read(h, out, cap, true);
}

int64_t mk_os_tls_alpn(int64_t h, uint8_t *out, uint64_t cap) {
    return ws_tls_read(h, out, cap, false);
}
#endif
