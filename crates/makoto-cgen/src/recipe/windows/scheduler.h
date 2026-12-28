/* A Windows task owns one non-migrating OS thread. The semaphore limits how
 * many may execute Makoto at once. Blocking waits return their worker permits.
 * All changes to the task list, done and detached are under tasks_lock. */
WIN HANDLE CreateThread(void *, size_t, DWORD (*)(void *), void *, DWORD, DWORD *);
WIN DWORD TlsAlloc(void);
WIN int TlsSetValue(DWORD, void *);
WIN void *TlsGetValue(DWORD);
WIN DWORD GetActiveProcessorCount(unsigned short);
WIN HANDLE CreateSemaphoreW(void *, long, long, const WCHAR *);
WIN int ReleaseSemaphore(HANDLE, long, long *);
WIN HANDLE CreateEventW(void *, int, int, const WCHAR *);
WIN int SetEvent(HANDLE);
WIN DWORD WaitForSingleObject(HANDLE, DWORD);
WIN DWORD WaitForMultipleObjects(DWORD, const HANDLE *, int, DWORD);
WIN int CancelSynchronousIo(HANDLE);
WIN void Sleep(DWORD);

// Internal critical sections never wait on a task. These can be taken
// outside a worker permit, e.g. while publishing a new file handle.
static void internal_lock(mk_lock *lock) {
    while (__atomic_exchange_n(&lock->word, 1, __ATOMIC_ACQUIRE)) Sleep(0);
}
void mk_rt_lock(mk_lock *lock) {
    while (__atomic_exchange_n(&lock->word, 1, __ATOMIC_ACQUIRE)) mk_rt_yield();
}
void mk_rt_unlock(mk_lock *lock) { __atomic_store_n(&lock->word, 0, __ATOMIC_RELEASE); }

typedef struct task task;
struct task {
    task *next;
    uint64_t id, size;
    void (*entry)(void *, void *);
    void (*drop)(void *);
    void *block, *result;
    HANDLE cancel, permit, thread;
    bool done, detached, joined, disk_io;
};
static mk_lock tasks_lock;
static task root_task, *tasks;
static DWORD task_key;
static uint64_t next_id = 1;
static uint32_t worker_count = 1;
static size_t task_stack;
static HANDLE workers;

static task *current(void) { return workers ? TlsGetValue(task_key) : NULL; }
static void leave_worker(void) {
    if (workers && !ReleaseSemaphore(workers, 1, NULL)) exit(1);
}
static void enter_worker(void) {
    if (workers && WaitForSingleObject(workers, UINT32_MAX) != 0) exit(1);
}
void mk_console_begin(void) { if (current()) leave_worker(); }
void mk_console_end(void) { if (current()) enter_worker(); }
static int64_t cancelled(void) {
    task *t = current();
    return t && WaitForSingleObject(t->cancel, 0) == 0 ? -125 : 0;
}
// Only the target task's own thread can enter and leave this region. The
// same lock protects registration, cancellation and thread handle lifetime.
// Unregister after submission, before waiting for asynchronous completion.
static bool begin_disk(void) {
    task *t = current();
    if (!t) return true;
    internal_lock(&tasks_lock);
    bool start = !cancelled();
    t->disk_io = start;
    mk_rt_unlock(&tasks_lock);
    return start;
}
static void end_disk(void) {
    task *t = current();
    if (!t) return;
    internal_lock(&tasks_lock);
    t->disk_io = false;
    mk_rt_unlock(&tasks_lock);
}
static task *lookup_task(uint64_t id) {
    for (task *t = tasks; t; t = t->next) if (t->id == id) return t;
    return NULL;
}
static void remove_task(task *t) {
    task **p = &tasks;
    while (*p != t) p = &(*p)->next;
    *p = t->next;
}
static bool events(task *t) {
    t->cancel = CreateEventW(NULL, 1, 0, NULL);
    t->permit = CreateEventW(NULL, 0, 0, NULL);
    return t->cancel && t->permit;
}
static void dispose(task *t) {
    if (t->thread) CloseHandle(t->thread);
    if (t->permit) CloseHandle(t->permit);
    if (t->cancel) CloseHandle(t->cancel);
    if (t->drop && t->size) t->drop(t->result);
    free(t->result);
    free(t);
}

static DWORD run_task(void *arg) {
    task *t = arg;
    if (!TlsSetValue(task_key, t)) exit(1);
    enter_worker();
    t->entry(t->block, t->result);
    internal_lock(&tasks_lock);
    t->done = true;
    bool reclaim = t->detached;
    if (reclaim) remove_task(t);
    mk_rt_unlock(&tasks_lock);
    if (reclaim) {
        if (!TlsSetValue(task_key, NULL)) exit(1);
        dispose(t);
    }
    leave_worker();
    return 0;
}
uint64_t mk_rt_spawn(void (*entry)(void *, void *), void *block, uint64_t size) {
    if (!current()) exit(1);
    task *t = calloc(1, sizeof *t);
    if (!t) return 0;
    t->entry = entry;
    t->block = block;
    t->size = size;
    t->result = calloc(1, size);
    if (!t->result || !events(t)) { dispose(t); return 0; }
    internal_lock(&tasks_lock);
    if (next_id == UINT64_MAX) exit(1);
    uint64_t id = t->id = ++next_id;
    t->next = tasks;
    tasks = t;
    // STACK_SIZE_PARAM_IS_A_RESERVATION. The caller still owns block on failure.
    t->thread = CreateThread(NULL, task_stack, run_task, t, 0x10000, NULL);
    if (!t->thread) { remove_task(t); id = 0; }
    mk_rt_unlock(&tasks_lock);
    if (!id) dispose(t);
    return id;
}
// A pending join reserves the result. The task can still cancel itself
// while its joiner waits. Only join and detach consume the handle.
static task *spawned_task(uint64_t id) {
    task *t = lookup_task(id);
    if (!t || t == &root_task || t->detached) exit(1);
    return t;
}
void mk_rt_join(uint64_t id, void *ret) {
    internal_lock(&tasks_lock);
    task *t = spawned_task(id);
    if (t == current() || t->joined) exit(1);
    t->joined = true;
    mk_rt_unlock(&tasks_lock);
    leave_worker();
    if (WaitForSingleObject(t->thread, UINT32_MAX) != 0) exit(1);
    enter_worker();
    internal_lock(&tasks_lock);
    remove_task(t);
    mk_rt_unlock(&tasks_lock);
    if (ret && t->size) memcpy(ret, t->result, t->size);
    dispose(t);
}
void mk_rt_detach(uint64_t id, void (*drop)(void *)) {
    internal_lock(&tasks_lock);
    task *t = spawned_task(id);
    if (t->joined) exit(1);
    t->drop = drop;
    t->detached = true;
    bool reclaim = t->done;
    if (reclaim) remove_task(t);
    mk_rt_unlock(&tasks_lock);
    if (reclaim) dispose(t);
}
void mk_rt_cancel(uint64_t id) {
    internal_lock(&tasks_lock);
    task *t = spawned_task(id);
    if (!SetEvent(t->cancel)) exit(1);
    // Best effort. The driver may already have committed the operation,
    // or there may be no pending IRP. Keep cancellation sticky either way.
    if (t->disk_io) (void)CancelSynchronousIo(t->thread);
    mk_rt_unlock(&tasks_lock);
}
void mk_rt_unpark(uint64_t id) {
    internal_lock(&tasks_lock);
    task *t = lookup_task(id);
    if (t && !t->done && !SetEvent(t->permit)) exit(1);
    mk_rt_unlock(&tasks_lock);
}
void mk_rt_yield(void) { leave_worker(); Sleep(0); enter_worker(); }
uint64_t mk_rt_current(void) { task *t = current(); return t ? t->id : 0; }
uint64_t mk_rt_task_id(uint64_t id) { return id; }
uint32_t mk_rt_workers(void) { return worker_count; }

static int64_t wait_until(uint64_t deadline, bool park) {
    task *t = current();
    if (park && !t) exit(1);
    for (;;) {
        uint64_t now = (uint64_t)mk_os_steady_ms();
        uint64_t span = deadline > now ? deadline - now : 0;
        DWORD limit = span >= UINT32_MAX ? UINT32_MAX - 1 : (DWORD)span;
        if (!t) {
            if (!span) return 0;
            Sleep(limit);
            continue;
        }
        HANDLE events[] = {t->cancel, t->permit};
        leave_worker();
        DWORD status = WaitForMultipleObjects(park ? 2 : 1, events, 0, limit);
        enter_worker();
        if (status == 0 || cancelled()) return -125;
        if (park && status == 1) return 0;
        if (status != 258) return -5;
        if (deadline <= (uint64_t)mk_os_steady_ms()) return park ? -110 : 0;
    }
}
int64_t mk_rt_park(uint64_t deadline) { return wait_until(deadline, true); }
int64_t mk_os_sleep_until(uint64_t deadline) { return wait_until(deadline, false); }
int64_t mk_os_sleep_ms(uint32_t ms) { return mk_os_sleep_until((uint64_t)mk_os_steady_ms() + ms); }

void mk_rt_main_single(int argc, char **argv, void (*entry)(void *), void *ret,
                       uint32_t count, uint32_t kib) {
    if (count > 1024 || (kib && (kib < 64 || kib > 8192))) exit(1);
    mk_os_init(argc, argv);
    entry(ret);
}
typedef struct { void (*entry)(void *); void *ret; } root_call;
static DWORD run_root(void *arg) {
    root_call *call = arg;
    if (!TlsSetValue(task_key, &root_task)) exit(1);
    enter_worker();
    call->entry(call->ret);
    leave_worker();
    return 0;
}
void mk_rt_main(int argc, char **argv, void (*entry)(void *), void *ret,
                uint32_t count, uint32_t kib) {
    if (!kib && !count) { mk_rt_main_single(argc, argv, entry, ret, 0, 0); return; }
    if (count > 1024 || kib < 64 || kib > 8192) exit(1);
    mk_os_init(argc, argv);
    worker_count = count ? count : GetActiveProcessorCount(0xffff);
    if (!worker_count) worker_count = 1;
    if (worker_count > 1024) worker_count = 1024;
    // Include space for the guard page. Windows rounds the reservation up
    // to the allocation granularity. Use the same reservation for root.
    task_stack = (size_t)kib * 1024 + 4096;
    task_key = TlsAlloc();
    workers = CreateSemaphoreW(NULL, worker_count, worker_count, NULL);
    if (!workers || task_key == UINT32_MAX || !events(&root_task)) exit(1);
    root_task.id = 1;
    tasks = &root_task;
    root_call call = {entry, ret};
    HANDLE thread = CreateThread(NULL, task_stack, run_root, &call, 0x10000, NULL);
    if (!thread || WaitForSingleObject(thread, UINT32_MAX) != 0) exit(1);
    CloseHandle(thread);
    // The generated entry exits the process immediately. Detached tasks may still run.
}
