/* Exercise the freestanding TCP ABI over loopback, with no fixed port, DNS
 * server or remote peer. Keep every potentially blocking operation bounded. */
static void blocked_accept(void *arg, void *ret) {
    *(int64_t *)ret = mk_os_accept((int64_t)(uintptr_t)arg, (uint64_t)mk_os_steady_ms() + 10000);
}

static void blocked_recv(void *arg, void *ret) {
    uint8_t byte;
    *(int64_t *)ret = mk_os_recv((int64_t)(uintptr_t)arg, &byte, 1, 0, 1, (uint64_t)mk_os_steady_ms() + 10000);
}

/* Both tasks use one worker. Wait until the child has returned the permit
 * from inside its socket call before attempting any other operation. */
static int wait_for_busy(int64_t h) {
    uint64_t deadline = (uint64_t)mk_os_steady_ms() + 5000;
    int64_t port;
    do {
        CHECK(mk_os_sleep_ms(5) == 0);
        port = mk_os_local_port(h);
    } while (port > 0 && (uint64_t)mk_os_steady_ms() < deadline);
    CHECK(port == -16);
    return 0;
}

static int interrupt_accept(int64_t listener) {
    for (int cancel = 1; cancel >= 0; --cancel) {
        uint64_t task = mk_rt_spawn(blocked_accept, (void *)(uintptr_t)listener, sizeof(int64_t));
        CHECK(task);
        CHECK(wait_for_busy(listener) == 0);
        CHECK(mk_os_accept(listener, 0) == -16);
        if (cancel) mk_rt_cancel(task);
        else CHECK(mk_os_net_close(listener) == 0);
        int64_t result;
        mk_rt_join(task, &result);
        CHECK(result == (cancel ? -125 : -9));
    }
    return 0;
}

static int interrupt_recv(int64_t stream) {
    uint64_t task = mk_rt_spawn(blocked_recv, (void *)(uintptr_t)stream, sizeof(int64_t));
    CHECK(task && wait_for_busy(stream) == 0);
    uint8_t byte = 9;
    CHECK(mk_os_recv(stream, &byte, 1, 0, 1, 0) == -16 && byte == 9);
    CHECK(mk_os_send(stream, &byte, 1, 0, 1, 0) == -16);
    CHECK(mk_os_shutdown(stream, 1) == -16);
    mk_rt_cancel(task);
    int64_t result;
    mk_rt_join(task, &result);
    CHECK(result == -125 && mk_os_local_port(stream) > 0);
    return 0;
}

static int tcp_test(void) {
    const uint8_t host[] = "127.0.0.1#ignored";
    uint8_t bytes[] = {1, 2, 3, 4, 5, 6};
    const uint8_t packet[] = {8, 0, 255, 9};
    CHECK(mk_os_unix_connect((const uint8_t *)"/sock", 5, 5, 1000) == -95);
    CHECK(mk_os_listen(host, 8, 9, 0, 4) == -22);
    CHECK(mk_os_listen(host, sizeof host, sizeof host, 0, 4) == -22);
    CHECK(mk_os_listen((const uint8_t *)"\xff", 1, 1, 0, 4) == -22);
    CHECK(mk_os_connect(host, sizeof host, 9, 0, 5000) == -22);
    CHECK(mk_os_connect(host, sizeof host, 9, 1, 0) == -22);
    int64_t listener = mk_os_listen(host, sizeof host, 9, 0, 4);
    CHECK(listener > 0);
    CHECK(mk_os_tcp_nodelay(listener, 1) == -9);
    int64_t port = mk_os_local_port(listener);
    CHECK(port >= 1 && port <= 65535);
    int64_t duplicate = mk_os_listen(host, sizeof host, 9, (uint16_t)port, 4);
    CHECK(duplicate == -98 || duplicate == -13);
    CHECK(mk_os_accept(listener, 0) == -110);
    CHECK(mk_os_shutdown(listener, 1) == -9);
    CHECK(mk_os_recv(listener, bytes, sizeof bytes, 0, 1, 0) == -9);
    int64_t client = mk_os_connect(host, sizeof host, 9, (uint16_t)port, 5000);
    CHECK(client > 0 && client != listener);
    CHECK(mk_os_accept(client, 0) == -9);
    uint64_t deadline = (uint64_t)mk_os_steady_ms() + 5000;
    int64_t server = mk_os_accept(listener, deadline);
    CHECK(server > 0 && server != client && server != listener);
    CHECK(mk_os_tcp_nodelay(client, 2) == -22);
    CHECK(mk_os_tcp_nodelay(client, 1) == 0 && mk_os_tcp_nodelay(client, 0) == 0);
    CHECK(mk_os_tcp_nodelay(server, 1) == 0 && mk_os_tcp_nodelay(server, 0) == 0);
    CHECK(mk_os_local_port(server) == port);
    CHECK(interrupt_accept(listener) == 0);
    CHECK(mk_os_local_port(listener) == -9);
    CHECK(interrupt_recv(server) == 0);
    CHECK(mk_os_recv(server, bytes, sizeof bytes, 0, 0, 0) == 0);
    CHECK(mk_os_recv(server, bytes, sizeof bytes, 1, UINT64_MAX, 0) == -22);
    CHECK(mk_os_recv(server, bytes, sizeof bytes, UINT64_MAX, 1, 0) == -22);
    CHECK(mk_os_send(client, packet, sizeof packet, 0, 0, 0) == -22);
    CHECK(mk_os_send(client, packet, sizeof packet, 2, 3, 0) == -22);
    CHECK(mk_os_shutdown(client, 3) == -22);
    uint64_t timeout = (uint64_t)mk_os_steady_ms() + 10;
    CHECK(mk_os_recv(server, bytes, sizeof bytes, 0, sizeof bytes, timeout) == -110);
    CHECK((uint64_t)mk_os_steady_ms() >= timeout);
    CHECK(!memcmp(bytes, "\1\2\3\4\5\6", sizeof bytes));
    for (uint64_t sent = 0; sent < 2;) {
        int64_t n = mk_os_send(client, packet, sizeof packet, 1 + sent, 2 - sent, deadline);
        CHECK(n >= 1 && (uint64_t)n <= 2 - sent);
        sent += (uint64_t)n;
    }
    CHECK(mk_os_shutdown(client, 1) == 0);
    for (uint64_t got = 0; got < 2;) {
        int64_t n = mk_os_recv(server, bytes, sizeof bytes, 2 + got, 2 - got, deadline);
        CHECK(n >= 1 && (uint64_t)n <= 2 - got);
        got += (uint64_t)n;
    }
    CHECK(!memcmp(bytes, "\1\2\0\377\5\6", sizeof bytes));
    CHECK(mk_os_recv(server, bytes, sizeof bytes, 0, 1, deadline) == 0);
    CHECK(mk_os_send(server, bytes, sizeof bytes, 3, 1, deadline) == 1);
    CHECK(mk_os_recv(client, bytes, sizeof bytes, 1, 1, deadline) == 1 && bytes[1] == 255);
    CHECK(mk_os_net_close(client) == 0);
    CHECK(mk_os_net_close(client) == -9);
    CHECK(mk_os_tcp_nodelay(client, 1) == -9);
    CHECK(mk_os_send(client, packet, sizeof packet, 0, 1, 0) == -9);
    CHECK(mk_os_net_close(server) == 0);
    return 0;
}
