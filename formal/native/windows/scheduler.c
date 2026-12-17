/* Maintainer-only scheduler checks. The production service is included so
 * tests can install an anonymous pipe as a private slot, without permitting
 * pipe paths or additional imports in the release runtime. */
#include <services.c>
WIN int CreatePipe(HANDLE *, HANDLE *, void *, DWORD);
WIN int GetThreadIOPendingFlag(HANDLE, int *);
#define CHECK(expr) do { if (!(expr)) { fputs(#expr "\n", stderr); exit(__LINE__); } } while (0)

static void read_one(void *arg, void *ret) {
    uint8_t out[3] = {1, 2, 3};
    *(int64_t *)ret = mk_os_read((int64_t)(uintptr_t)arg, out, 3, 1, 1);
    CHECK(out[0] == 1 && out[2] == 3);
    CHECK(mk_os_sleep_ms(0) == -125);
}

static void test_read(bool concurrent_close) {
    HANDLE reader, writer;
    CHECK(CreatePipe(&reader, &writer, NULL, 0));
    int64_t id = save_handle((uintptr_t)reader, REGULAR);
    CHECK(id > 0);
    uint64_t t = mk_rt_spawn(read_one, (void *)(uintptr_t)id, sizeof(int64_t));
    CHECK(t);
    // Do not cancel until Windows itself reports pending I/O.
    int pending = 0;
    do {
        CHECK(mk_os_sleep_ms(1) == 0);
        internal_lock(&tasks_lock);
        task *child = owned_task(t);
        CHECK(!child->done);
        if (child->disk_io) CHECK(GetThreadIOPendingFlag(child->thread, &pending));
        mk_rt_unlock(&tasks_lock);
    } while (!pending);
    CHECK(mk_os_sync(id) == -16);
    if (concurrent_close) CHECK(mk_os_close(id) == 0);
    mk_rt_cancel(t);
    int64_t result;
    mk_rt_join(t, &result);
    CHECK(result == -125);
    CHECK(mk_os_close(id) == (concurrent_close ? -9 : 0));
    CHECK(CloseHandle(writer));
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

static void run(void *ret) {
    test_directory();
    test_read(false);
    test_read(true);
    test_dns(false);
    test_dns(true);
    CHECK(!open_count && !handles && tasks == &root_task && !tasks->next);
    *(int *)ret = 0;
}
int makoto_main(int argc, char **argv) {
    int result;
    mk_rt_main(argc, argv, run, &result, 1, 256);
    return result;
}
