/* Maintainer-only scheduler checks. Install a private overlapped pipe
 * without permitting pipe paths or additional imports in the release.
 * Interpose only on this test object's imports to control the races. */
#define ReadFile observed_read
#define WaitForMultipleObjects observed_wait
#define CancelIoEx observed_cancel
#define WaitForSingleObject observed_single
#define GetOverlappedResult observed_result
#include <services.c>
#undef ReadFile
#undef WaitForMultipleObjects
#undef CancelIoEx
#undef WaitForSingleObject
#undef GetOverlappedResult
WIN int ReadFile(HANDLE, void *, DWORD, DWORD *, void *);
WIN DWORD WaitForMultipleObjects(DWORD, const HANDLE *, int, DWORD);
WIN int CancelIoEx(HANDLE, file_overlapped *);
WIN DWORD WaitForSingleObject(HANDLE, DWORD);
WIN int GetOverlappedResult(HANDLE, file_overlapped *, DWORD *, int);
WIN HANDLE CreateNamedPipeW(const WCHAR *, DWORD, DWORD, DWORD, DWORD, DWORD, DWORD, security_attributes *);
WIN int ConnectNamedPipe(HANDLE, file_overlapped *);
WIN int TerminateProcess(HANDLE, unsigned);
WIN HANDLE GetStdHandle(DWORD);
// Some controls run without a worker permit. Printing through the ordinary
// console would try to release a worker there.
static void fail(const char *message, unsigned line) {
    DWORD ignored;
    (void)WriteFile(GetStdHandle((DWORD)-12), message, (DWORD)length(message), &ignored, NULL);
    exit(line);
}
#define CHECK(expr) do { if (!(expr)) fail(#expr "\n", __LINE__); } while (0)

enum transfer { BLOCK_READ, BEFORE_SUBMIT, COMPLETE_FIRST, BLOCK_WRITE, REFUSE_CANCEL };
static enum transfer scenario;
static HANDLE server, peer;
static unsigned ready, observed, requests, waits, results;
static HANDLE completion_event;

static int intercept_read(HANDLE h, void *p, DWORD n, DWORD *done, void *op) {
    if (server && h == server && scenario == BEFORE_SUBMIT) {
        // Stop between the sticky check and the actual ReadFile. At this
        // point CancelSynchronousIo has no pending request to interrupt.
        __atomic_store_n(&ready, 1, __ATOMIC_RELEASE);
        CHECK(WaitForSingleObject(current()->cancel, UINT32_MAX) == 0);
    }
    return ReadFile(h, p, n, done, op);
}
static DWORD intercept_wait(DWORD count, const HANDLE *objects, int all, DWORD timeout) {
    if (server && count == 2) {
        CHECK(objects[1] == current()->cancel && !all && timeout == UINT32_MAX);
        CHECK(!observed++ && WaitForSingleObject(objects[0], 0) == 258);
        completion_event = objects[0];
        __atomic_store_n(&ready, 1, __ATOMIC_RELEASE);
    }
    return WaitForMultipleObjects(count, objects, all, timeout);
}
static int intercept_cancel(HANDLE h, file_overlapped *op) {
    CHECK(h == server && op && op->event == completion_event && !requests++);
    if (scenario == REFUSE_CANCEL) return 0;
    if (scenario == COMPLETE_FIRST) {
        // Cancellation won the wait. Force real completion before the
        // request can be cancelled. The byte must still be reported.
        DWORD done;
        CHECK(WriteFile(peer, "X", 1, &done, NULL) && done == 1);
        CHECK(WaitForSingleObject(op->event, UINT32_MAX) == 0);
    }
    return CancelIoEx(h, op);
}
static DWORD intercept_single(HANDLE h, DWORD timeout) {
    if (server && current() != &root_task && h == completion_event) {
        CHECK(timeout == UINT32_MAX && requests == 1 && !waits++);
        if (scenario == REFUSE_CANCEL) {
            // Keep the real I/O pending until the service starts draining,
            // even though the simulated cancellation attempt failed.
            DWORD done;
            CHECK(WaitForSingleObject(h, 0) == 258);
            CHECK(WriteFile(peer, "X", 1, &done, NULL) && done == 1);
        }
    }
    return WaitForSingleObject(h, timeout);
}
static int intercept_result(HANDLE h, file_overlapped *op, DWORD *done, int wait) {
    if (server && h == server) {
        CHECK(op->event == completion_event && waits == 1 && !wait && !results++);
        CHECK(WaitForSingleObject(op->event, 0) == 0);
    }
    return GetOverlappedResult(h, op, done, wait);
}
void *__imp_observed_read = (void *)intercept_read;
void *__imp_observed_wait = (void *)intercept_wait;
void *__imp_observed_cancel = (void *)intercept_cancel;
void *__imp_observed_single = (void *)intercept_single;
void *__imp_observed_result = (void *)intercept_result;

static void transfer_one(void *arg, void *ret) {
    uint8_t out[3] = {1, 2, 3};
    int64_t id = (int64_t)(uintptr_t)arg;
    if (scenario == BLOCK_WRITE) {
        const uint64_t size = 1 << 20;
        uint8_t *data = calloc(1, size);
        CHECK(data);
        *(int64_t *)ret = mk_os_write(id, data, size, 0, size);
        free(data);
    } else {
        *(int64_t *)ret = mk_os_read(id, out, 3, 1, 1);
        if (scenario == COMPLETE_FIRST || scenario == REFUSE_CANCEL) CHECK(out[1] == 'X');
    }
    CHECK(out[0] == 1 && out[2] == 3);
    CHECK(mk_os_sleep_ms(0) == -125);
}

static void test_transfer(enum transfer which, bool concurrent_close) {
    scenario = which;
    ready = observed = requests = waits = results = 0;
    completion_event = NULL;
    WCHAR name[64] = L"\\\\.\\pipe\\makoto-";
    uint8_t random[16];
    CHECK(!mk_os_random(random, 16, 16));
    size_t prefix = wide_len(name);
    for (unsigned i = 0; i < 16; ++i) {
        name[prefix++] = "0123456789abcdef"[random[i] >> 4];
        name[prefix++] = "0123456789abcdef"[random[i] & 15];
    }
    private_access access;
    CHECK(private_attributes(&access));
    server = CreateNamedPipeW(name, 0x40080003, 8, 1, 4096, 4096, 0, &access.sa);
    CHECK(server != (HANDLE)-1);
    peer = CreateFileW(name, 0xc0000000, 0, NULL, 3, 0, NULL);
    CHECK(peer != (HANDLE)-1);
    file_overlapped op = {0, 0, 0, 0, CreateEventW(NULL, 1, 0, NULL)};
    CHECK(op.event && (!ConnectNamedPipe(server, &op) && GetLastError() == 535));
    CHECK(CloseHandle(op.event));
    int64_t id = save_handle((uintptr_t)server, REGULAR);
    CHECK(id > 0);
    uint64_t t = mk_rt_spawn(transfer_one, (void *)(uintptr_t)id, sizeof(int64_t));
    CHECK(t);
    while (!__atomic_load_n(&ready, __ATOMIC_ACQUIRE)) CHECK(mk_os_sleep_ms(1) == 0);
    CHECK(mk_os_sync(id) == -16);
    if (concurrent_close) CHECK(mk_os_close(id) == 0);
    mk_rt_cancel(t);
    int64_t result;
    mk_rt_join(t, &result);
    CHECK(observed == 1 && requests == 1 && waits == 1 && results == 1);
    bool completed = which == COMPLETE_FIRST || which == REFUSE_CANCEL;
    CHECK(result == (completed ? 1 : -125));
    if (!concurrent_close) {
        slot *s = acquire(id, REGULAR);
        CHECK(s && s->cursor == (completed ? 1u : 0u));
        release(s);
    }
    CHECK(mk_os_close(id) == (concurrent_close ? -9 : 0));
    CHECK(CloseHandle(peer));
    server = peer = NULL;
}

// Controlled Winsock responses. The process never contacts an external
// resolver. Exercise both cancellation and a racing successful completion.
static ws_overlapped *lookup;
static ws_address **answer;
static ws_address address;
static unsigned started_lookup, cancelled_lookup, drained, freed;
static bool race;
static int resolve(const WCHAR *node, const WCHAR *service, DWORD ns, void *provider,
                   const ws_address *hints, ws_address **out, ws_time *timeout,
                   ws_overlapped *op, void *callback, HANDLE *token) {
    CHECK(node[0] == 'x' && node[1] == 0 && service[0] == '0' && service[1] == 0);
    CHECK(ns == 0 && !provider && hints->flags == 1 && !timeout && !callback);
    CHECK(op->event && WaitForSingleObject(op->event, 0) == 258);
    lookup = op;
    answer = out;
    *token = op;
    __atomic_store_n(&started_lookup, 1, __ATOMIC_RELEASE);
    return 997;
}
static int cancel_lookup(HANDLE *token) {
    CHECK(*token == lookup && !cancelled_lookup++);
    if (race) *answer = &address;
    CHECK(SetEvent(lookup->event));
    return race ? 6 : 0;
}
static int completion(ws_overlapped *op) {
    CHECK(op == lookup && cancelled_lookup == 1 && !drained++);
    CHECK(WaitForSingleObject(op->event, 0) == 0);
    return race ? 0 : 995;
}
static void free_answer(ws_address *list) {
    CHECK(race && list == &address && drained == 1 && !freed++);
}
// Only this test object supplies the four DLL import pointers.
void *__imp_GetAddrInfoExW = (void *)resolve;
void *__imp_GetAddrInfoExCancel = (void *)cancel_lookup;
void *__imp_GetAddrInfoExOverlappedResult = (void *)completion;
void *__imp_FreeAddrInfoExW = (void *)free_answer;

static void listen_one(void *arg, void *ret) {
    (void)arg;
    *(int64_t *)ret = mk_os_listen((const uint8_t *)"x", 1, 1, 0, 1);
}
static void test_dns(bool success) {
    race = success;
    started_lookup = cancelled_lookup = drained = freed = 0;
    uint64_t t = mk_rt_spawn(listen_one, NULL, sizeof(int64_t));
    CHECK(t);
    while (!__atomic_load_n(&started_lookup, __ATOMIC_ACQUIRE)) CHECK(mk_os_sleep_ms(1) == 0);
    mk_rt_cancel(t);
    int64_t result;
    mk_rt_join(t, &result);
    CHECK(result == -125 && cancelled_lookup == 1 && drained == 1 && freed == success);
}

static void test_directory(void) {
    const uint8_t path[] = "d";
    CHECK(mk_os_mkdir(path, 1, 1) == 0);
    HANDLE guard = CreateFileW(L"d", 0x80000000, 1, NULL, 3, 0x02200000, NULL);
    CHECK(guard != (HANDLE)-1);
    int64_t dir = mk_os_open(path, 1, 1, 2);
    uint8_t out[32];
    CHECK(dir > 0 && mk_os_dir_next(dir, out, sizeof out) == 0);
    CHECK(mk_os_sync(dir) < 0 && mk_os_close(dir) == 0);
    CHECK(CloseHandle(guard));
    dir = mk_os_open(path, 1, 1, 2);
    CHECK(dir > 0 && mk_os_sync(dir) == 0 && mk_os_close(dir) == 0);
}

// Exercise the service APIs in a disposable child. Its parent examines
// both names after abrupt termination, including cuts before close.
static unsigned cut;
static void checkpoint(unsigned step) {
    if (cut == step) {
        (void)TerminateProcess(GetCurrentProcess(), 20000 + step);
        fail("TerminateProcess returned", __LINE__);
    }
}
static void publish(void *ret) {
    (void)ret;
    const uint8_t path[] = "d", stage[] = "d/tmp", live[] = "d/live", data[] = "makoto";
    int64_t file = mk_os_open(stage, 5, 5, 5);
    CHECK(file > 0);
    CHECK(mk_os_write(file, data, 6, 0, 2) == 2);
    checkpoint(0);
    CHECK(mk_os_write(file, data, 6, 2, 4) == 4);
    checkpoint(1);
    if (cut == 8) {
        int64_t readonly = mk_os_open(stage, 5, 5, 4);
        CHECK(readonly > 0 && mk_os_sync(readonly) < 0);
        checkpoint(8);
    }
    CHECK(mk_os_sync(file) == 0);
    checkpoint(2);
    CHECK(mk_os_close(file) == 0);
    checkpoint(3);
    CHECK(mk_os_link(stage, 5, 5, live, 6, 6) == 0);
    checkpoint(4);
    if (cut == 9) {
        HANDLE guard = CreateFileW(L"d", 0x80000000, 1, NULL, 3, 0x02200000, NULL);
        CHECK(guard != (HANDLE)-1);
        int64_t readonly = mk_os_open(path, 1, 1, 2);
        CHECK(readonly > 0 && mk_os_sync(readonly) < 0);
        checkpoint(9);
    }
    int64_t dir = mk_os_open(path, 1, 1, 2);
    CHECK(dir > 0 && mk_os_sync(dir) == 0);
    checkpoint(5);
    CHECK(mk_os_unlink(stage, 5, 5) == 0);
    checkpoint(6);
    CHECK(mk_os_sync(dir) == 0);
    checkpoint(7);
    fail("unexpected publication step", __LINE__);
}

static void run(void *ret) {
    test_directory();
    test_transfer(BLOCK_READ, false);
    test_transfer(BLOCK_READ, true);
    test_transfer(BEFORE_SUBMIT, false);
    test_transfer(COMPLETE_FIRST, false);
    test_transfer(BLOCK_WRITE, true);
    test_transfer(REFUSE_CANCEL, false);
    test_dns(false);
    test_dns(true);
    CHECK(!open_count && !handles && tasks == &root_task && !tasks->next);
    *(int *)ret = 0;
}
int makoto_main(int argc, char **argv) {
    int result;
    if (argc == 2) {
        CHECK(argv[1][0] >= '0' && argv[1][0] <= '9' && !argv[1][1]);
        cut = argv[1][0] - '0';
        mk_rt_main_single(argc, argv, publish, &result, 0, 0);
        return 1;
    }
    mk_rt_main(argc, argv, run, &result, 1, 256);
    return result;
}
