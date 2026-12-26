/* Maintainer-only scheduler checks. Install a private overlapped pipe
 * without permitting pipe paths or additional imports in the release.
 * Interpose only on this test object's imports to control the races. */
#define ReadFile observed_read
#define WriteFile observed_write
#define WaitForMultipleObjects observed_wait
#define CancelIoEx observed_cancel
#define WaitForSingleObject observed_single
#define GetOverlappedResult observed_result
#define SetEvent observed_set
#define CancelSynchronousIo observed_interrupt
#define CloseHandle observed_close
#define ReleaseSemaphore observed_release
#include <services.c>
#undef ReadFile
#undef WriteFile
#undef WaitForMultipleObjects
#undef CancelIoEx
#undef WaitForSingleObject
#undef GetOverlappedResult
#undef SetEvent
#undef CancelSynchronousIo
#undef CloseHandle
#undef ReleaseSemaphore
WIN int ReadFile(HANDLE, void *, DWORD, DWORD *, void *);
WIN int WriteFile(HANDLE, const void *, DWORD, DWORD *, void *);
WIN DWORD WaitForMultipleObjects(DWORD, const HANDLE *, int, DWORD);
WIN int CancelIoEx(HANDLE, file_overlapped *);
WIN DWORD WaitForSingleObject(HANDLE, DWORD);
WIN int GetOverlappedResult(HANDLE, file_overlapped *, DWORD *, int);
WIN int SetEvent(HANDLE);
WIN int CancelSynchronousIo(HANDLE);
WIN int CloseHandle(HANDLE);
WIN int ReleaseSemaphore(HANDLE, long, long *);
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

enum transfer { BLOCK_READ, BEFORE_SUBMIT, COMPLETE_FIRST, BLOCK_WRITE, REFUSE_CANCEL,
                WAIT_FAILED, NO_CANCEL };
enum resolution { ABORT_LOOKUP, RACE_LOOKUP, FAILED_LOOKUP_WAIT, FINISH_LOOKUP };
static enum transfer scenario;
static enum resolution dns;
static HANDLE server, peer;
static unsigned observed, requests, waits, results;
static HANDLE completion_event, ready, resume;
static task *subject;
static file_overlapped *submitted;

// Log successful worker acquisitions and the releases that enable them,
// including the root task. The single worker orders the permit operations.
// The root can release while the other thread drains, so reserve indices
// atomically and inspect the bytes only after the thread has joined.
static unsigned used;
static char trace[64];
static void record(char event) {
    unsigned i = __atomic_fetch_add(&used, 1, __ATOMIC_RELAXED);
    CHECK(i < sizeof trace);
    trace[i] = event;
}
static void await_request(uint64_t id) {
    CHECK(id && worker_count == 1);
    subject = lookup_task(id);
    CHECK(subject && subject != &root_task);
    ready = CreateEventW(NULL, 1, 0, NULL);
    resume = CreateEventW(NULL, 1, 0, NULL);
    CHECK(ready && resume);
    leave_worker();
    CHECK(WaitForSingleObject(ready, UINT32_MAX) == 0);
    enter_worker();
}
static void finish_trace(void) {
    record('\n');
    DWORD n;
    CHECK(WriteFile(GetStdHandle((DWORD)-11), trace, used, &n, NULL) && n == used);
    CHECK(CloseHandle(ready) && CloseHandle(resume));
    ready = resume = NULL;
    subject = NULL;
    used = 0;
}
static int intercept_release(HANDLE h, long n, long *old) {
    CHECK(h == workers && n == 1 && !old);
    if (ready) record(current() == &root_task ? 'l' : 'L');
    return ReleaseSemaphore(h, n, old);
}
static int intercept_set(HANDLE h) {
    CHECK(ready && current() == &root_task && h == subject->cancel);
    // For a registered operation also require the actual thread interrupt.
    if (!subject->disk_io) record('c');
    return SetEvent(h);
}
static int intercept_interrupt(HANDLE h) {
    CHECK(ready && current() == &root_task && h == subject->thread && subject->disk_io);
    CHECK(WaitForSingleObject(subject->cancel, 0) == 0);
    record('C');
    return CancelSynchronousIo(h);
}
static int intercept_close(HANDLE h) {
    if (ready && current() != &root_task && h == completion_event) {
        CHECK(CloseHandle(h));
        completion_event = NULL;
        record('X');
        return 1;
    }
    return CloseHandle(h);
}
static void registration(file_overlapped *op) {
    CHECK(current() == subject && subject->disk_io && op && op->event && !submitted);
    submitted = op;
    record('R');
}
static int intercept_write(HANDLE h, const void *p, DWORD n, DWORD *done, void *op) {
    if (server && h == server) registration(op);
    return WriteFile(h, p, n, done, op);
}

static int intercept_read(HANDLE h, void *p, DWORD n, DWORD *done, void *op) {
    if (server && h == server) registration(op);
    if (server && h == server && scenario == BEFORE_SUBMIT) {
        // Stop between the sticky check and the actual ReadFile. At this
        // point CancelSynchronousIo has no pending request to interrupt.
        // SetEvent(cancel) comes before that call. Wait for the root to
        // finish both actions before allowing ReadFile to start.
        CHECK(SetEvent(ready));
        CHECK(WaitForSingleObject(resume, UINT32_MAX) == 0);
        CHECK(WaitForSingleObject(current()->cancel, 0) == 0);
    }
    return ReadFile(h, p, n, done, op);
}
static DWORD intercept_wait(DWORD count, const HANDLE *objects, int all, DWORD timeout) {
    if (ready && count == 2) {
        CHECK(current() == subject && !subject->disk_io);
        CHECK(objects[1] == current()->cancel && !all && timeout == UINT32_MAX);
        CHECK(!observed++ && WaitForSingleObject(objects[0], 0) == 258);
        CHECK(objects[0] == (server ? submitted->event : completion_event));
        completion_event = objects[0];
        if (server) record('Q');
        if (!server || scenario != BEFORE_SUBMIT) CHECK(SetEvent(ready));
        if (server ? scenario == WAIT_FAILED : dns == FAILED_LOOKUP_WAIT) {
            CHECK(WaitForSingleObject(resume, UINT32_MAX) == 0);
            return UINT32_MAX;
        }
    }
    return WaitForMultipleObjects(count, objects, all, timeout);
}
static int intercept_cancel(HANDLE h, file_overlapped *op) {
    CHECK(h == server && op == submitted && op->event == completion_event && !requests++);
    record('A');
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
    if (workers && h == workers) {
        DWORD status = WaitForSingleObject(h, timeout);
        if (!status && ready) record(current() == &root_task ? 'e' : 'E');
        return status;
    }
    if (current() && current() != &root_task && ready && h == completion_event) {
        CHECK(timeout == UINT32_MAX && !waits++);
        if (server) CHECK(requests == (scenario != NO_CANCEL));
        if (server && scenario == REFUSE_CANCEL) {
            // Keep the real I/O pending until the service starts draining,
            // even though the simulated cancellation attempt failed.
            DWORD done;
            CHECK(WaitForSingleObject(h, 0) == 258);
            CHECK(WriteFile(peer, "X", 1, &done, NULL) && done == 1);
        }
        CHECK(WaitForSingleObject(h, timeout) == 0);
        record('D');
        return 0;
    }
    return WaitForSingleObject(h, timeout);
}
static int intercept_result(HANDLE h, file_overlapped *op, DWORD *done, int wait) {
    if (server && h == server) {
        CHECK(op == submitted && op->event == completion_event && waits == 1 && !wait && !results++);
        CHECK(WaitForSingleObject(op->event, 0) == 0);
        record('F');
    }
    return GetOverlappedResult(h, op, done, wait);
}
void *__imp_observed_read = (void *)intercept_read;
void *__imp_observed_write = (void *)intercept_write;
void *__imp_observed_set = (void *)intercept_set;
void *__imp_observed_interrupt = (void *)intercept_interrupt;
void *__imp_observed_release = (void *)intercept_release;
void *__imp_observed_close = (void *)intercept_close;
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
        if (scenario == COMPLETE_FIRST || scenario == REFUSE_CANCEL || scenario == NO_CANCEL)
            CHECK(out[1] == 'X');
    }
    CHECK(out[0] == 1 && out[2] == 3);
    CHECK(mk_os_sleep_ms(0) == (scenario == NO_CANCEL || scenario == WAIT_FAILED ? 0 : -125));
}

static void test_transfer(enum transfer which, bool concurrent_close) {
    scenario = which;
    observed = requests = waits = results = 0;
    submitted = NULL;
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
    await_request(t);
    CHECK(mk_os_sync(id) == -16);
    if (concurrent_close) CHECK(mk_os_close(id) == 0);
    if (which == NO_CANCEL) {
        DWORD done;
        CHECK(WriteFile(peer, "X", 1, &done, NULL) && done == 1);
    } else if (which == WAIT_FAILED) {
        CHECK(SetEvent(resume));
    } else {
        mk_rt_cancel(t);
        if (which == BEFORE_SUBMIT) CHECK(SetEvent(resume));
    }
    int64_t result;
    mk_rt_join(t, &result);
    CHECK(observed == 1 && requests == (which != NO_CANCEL) && waits == 1 && results == 1);
    finish_trace();
    bool completed = which == COMPLETE_FIRST || which == REFUSE_CANCEL || which == NO_CANCEL;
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
static unsigned cancelled_lookup, drained, freed;
static int resolve(const WCHAR *node, const WCHAR *service, DWORD ns, void *provider,
                   const ws_address *hints, ws_address **out, ws_time *timeout,
                   ws_overlapped *op, void *callback, HANDLE *token) {
    CHECK(node[0] == 'x' && node[1] == 0 && service[0] == '0' && service[1] == 0);
    CHECK(ns == 0 && !provider && hints->flags == 1 && !timeout && !callback);
    CHECK(op->event && WaitForSingleObject(op->event, 0) == 258);
    lookup = op;
    answer = out;
    *token = op;
    CHECK(current() == subject && !subject->disk_io);
    completion_event = op->event;
    record('S');
    return 997;
}
static int cancel_lookup(HANDLE *token) {
    CHECK(*token == lookup && !cancelled_lookup++);
    record('A');
    if (dns == RACE_LOOKUP) *answer = &address;
    CHECK(SetEvent(lookup->event));
    return dns == RACE_LOOKUP ? 6 : 0;
}
static int completion(ws_overlapped *op) {
    CHECK(op == lookup && cancelled_lookup == (dns != FINISH_LOOKUP) && !drained++);
    CHECK(WaitForSingleObject(op->event, 0) == 0);
    record('F');
    if (dns == FINISH_LOOKUP) return 11001; // WSAHOST_NOT_FOUND
    return dns == RACE_LOOKUP ? 0 : 995;
}
static void free_answer(ws_address *list) {
    CHECK(dns == RACE_LOOKUP && list == &address && drained == 1 && !freed++);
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
static void test_dns(enum resolution which) {
    dns = which;
    observed = waits = cancelled_lookup = drained = freed = 0;
    uint64_t t = mk_rt_spawn(listen_one, NULL, sizeof(int64_t));
    await_request(t);
    if (which == FINISH_LOOKUP) {
        CHECK(SetEvent(completion_event));
    } else if (which == FAILED_LOOKUP_WAIT) {
        CHECK(SetEvent(resume));
    } else {
        mk_rt_cancel(t);
    }
    int64_t result;
    mk_rt_join(t, &result);
    CHECK(result == (which == FINISH_LOOKUP ? -113 : which == FAILED_LOOKUP_WAIT ? -5 : -125));
    CHECK(drained == 1 && freed == (which == RACE_LOOKUP));
    CHECK(observed == 1 && waits == (which != FINISH_LOOKUP));
    finish_trace();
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

// One invocation per path. A positive result must be a working reader or
// directory cursor, including at non-ASCII paths.
static void walk(void *ret) {
    uint8_t path[4096], buf[1024];
    int64_t size = mk_os_arg(1, path, sizeof path);
    CHECK(size > 0 && size <= (int64_t)sizeof path);
    int64_t file = mk_os_open(path, sizeof path, size, 6);
    int64_t dir = mk_os_open(path, sizeof path, size, 7);
    if (file > 0) {
        CHECK(mk_os_read_at(file, buf, sizeof buf, 0, 3, 1) == 3 && !memcmp(buf, "ako", 3));
        CHECK(mk_os_read(file, buf, sizeof buf, 0, 6) == 6 && !memcmp(buf, "makoto", 6));
        CHECK(mk_os_write(file, buf, sizeof buf, 0, 1) < 0 && mk_os_close(file) == 0);
        file = 1;
    }
    if (dir > 0) {
        // The non-root success case is a writable test directory.
        if (size > 3) CHECK(mk_os_sync(dir) == 0);
        CHECK(mk_os_dir_next(dir, buf, sizeof buf) >= 0 && mk_os_close(dir) == 0);
        dir = 1;
    }
    CHECK(file >= -125 && file <= 1 && dir >= -125 && dir <= 1);
    *(int *)ret = 100000 + (int)(file + 125) * 256 + (int)(dir + 125);
}

static void run(void *ret) {
    test_directory();
    test_transfer(BLOCK_READ, false);
    test_transfer(BLOCK_READ, true);
    test_transfer(BEFORE_SUBMIT, false);
    test_transfer(COMPLETE_FIRST, false);
    test_transfer(BLOCK_WRITE, true);
    test_transfer(REFUSE_CANCEL, false);
    test_transfer(WAIT_FAILED, false);
    test_transfer(NO_CANCEL, false);
    test_dns(ABORT_LOOKUP);
    test_dns(RACE_LOOKUP);
    test_dns(FAILED_LOOKUP_WAIT);
    test_dns(FINISH_LOOKUP);
    CHECK(!open_count && !handles && tasks == &root_task && !tasks->next);
    *(int *)ret = 0;
}
int makoto_main(int argc, char **argv) {
    int result;
    if (argc == 3) {
        mk_rt_main(argc, argv, walk, &result, 1, 256);
        return result;
    }
    if (argc == 2) {
        CHECK(argv[1][0] >= '0' && argv[1][0] <= '9' && !argv[1][1]);
        cut = argv[1][0] - '0';
        mk_rt_main_single(argc, argv, publish, &result, 0, 0);
        return 1;
    }
    mk_rt_main(argc, argv, run, &result, 1, 256);
    return result;
}
