#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#define CHECK(expr) do { if (!(expr)) { fputs(#expr, stderr); return __LINE__; } } while (0)

static void child(void *p, void *ret) {
    uint64_t deadline = (uint64_t)mk_os_steady_ms() + 10000;
    int64_t result = mk_rt_park(deadline);
    *(int64_t *)ret = p ? result : result == -125 ? mk_os_sleep_ms(1) : -1;
}

static void cancel_self(void *p, void *ret) {
    (void)p;
    mk_rt_cancel(mk_rt_current());
    int64_t *result = ret;
    result[0] = mk_rt_park((uint64_t)mk_os_steady_ms() + 1000);
    result[1] = mk_os_sleep_ms(1);
}

static unsigned detached;
static void release_self(void *ret) {
    __atomic_store_n(&detached, *(uint64_t *)ret == 42 ? 1 : 2, __ATOMIC_RELEASE);
}
static void detach_self(void *p, void *ret) {
    (void)p;
    mk_rt_detach(mk_rt_current(), release_self);
    *(uint64_t *)ret = 42;
}
static void unexpected_drop(void *ret) {
    (void)ret;
    exit(1);
}
static void detach_empty(void *p, void *ret) {
    (void)p;
    (void)ret;
    mk_rt_detach(mk_rt_current(), unexpected_drop);
    __atomic_store_n(&detached, 3, __ATOMIC_RELEASE);
}

static mk_lock shared;
static unsigned phase;
static void hold_lock(void *p, void *ret) {
    (void)p;
    mk_rt_lock(&shared);
    __atomic_store_n(&phase, 1, __ATOMIC_RELEASE);
    *(int64_t *)ret = mk_os_sleep_ms(10);
    __atomic_store_n(&phase, 2, __ATOMIC_RELEASE);
    mk_rt_unlock(&shared);
}
static void drop_result(void *ret) {
    __atomic_store_n(&phase, *(int64_t *)ret == 0 ? 3 : 4, __ATOMIC_RELEASE);
}

static int task_test(void) {
    CHECK(mk_rt_workers() == 1 && mk_rt_current() != 0);
    int64_t value = -1;
    uint64_t t = mk_rt_spawn(child, &value, sizeof value);
    CHECK(t && mk_rt_task_id(t) == t && t != mk_rt_current());
    mk_rt_unpark(t);
    mk_rt_join(t, &value);
    CHECK(value == 0);
    t = mk_rt_spawn(child, NULL, sizeof value);
    CHECK(t);
    mk_rt_cancel(t);
    mk_rt_join(t, &value);
    CHECK(value == -125);
    mk_rt_unpark(t);
    // The only worker stays with the parent until join releases its permit.
    // Cancellation by the child must still work while that join is pending.
    int64_t cancelled[2] = {0, 0};
    t = mk_rt_spawn(cancel_self, NULL, sizeof cancelled);
    CHECK(t);
    mk_rt_join(t, cancelled);
    CHECK(cancelled[0] == -125 && cancelled[1] == -125);
    t = mk_rt_spawn(detach_self, NULL, sizeof(uint64_t));
    CHECK(t);
    int64_t until = mk_os_steady_ms() + 10000;
    while (!__atomic_load_n(&detached, __ATOMIC_ACQUIRE) && mk_os_steady_ms() < until)
        mk_rt_yield();
    CHECK(__atomic_load_n(&detached, __ATOMIC_ACQUIRE) == 1);
    t = mk_rt_spawn(detach_empty, NULL, 0);
    CHECK(t);
    until = mk_os_steady_ms() + 10000;
    while (__atomic_load_n(&detached, __ATOMIC_ACQUIRE) == 1 && mk_os_steady_ms() < until)
        mk_rt_yield();
    CHECK(__atomic_load_n(&detached, __ATOMIC_ACQUIRE) == 3);
    t = mk_rt_spawn(child, &value, sizeof value);
    CHECK(t);
    mk_rt_unpark(t);
    mk_rt_join(t, NULL);
    CHECK(mk_rt_park(0) == -110);
    mk_rt_unpark(mk_rt_current());
    mk_rt_unpark(mk_rt_current());
    CHECK(mk_rt_park(0) == 0 && mk_rt_park(0) == -110);
    t = mk_rt_spawn(hold_lock, NULL, sizeof value);
    CHECK(t);
    mk_rt_detach(t, drop_result);
    int64_t end = mk_os_steady_ms() + 10000;
    while (!__atomic_load_n(&phase, __ATOMIC_ACQUIRE) && mk_os_steady_ms() < end)
        mk_rt_yield();
    mk_rt_lock(&shared);
    CHECK(__atomic_load_n(&phase, __ATOMIC_ACQUIRE) >= 2);
    mk_rt_unlock(&shared);
    while (__atomic_load_n(&phase, __ATOMIC_ACQUIRE) == 2 && mk_os_steady_ms() < end)
        mk_rt_yield();
    CHECK(__atomic_load_n(&phase, __ATOMIC_ACQUIRE) == 3);
    mk_rt_yield();
    return 0;
}
static int file_test(void) {
    const uint8_t name[] = "workspace/file";
    const uint8_t copy[] = "workspace/link";
    const uint8_t root[] = "workspace";
    CHECK(mk_os_mkdir(root, 9, 9) == 0);
    CHECK(mk_os_open(name, sizeof name, sizeof name, 5) < 0);
    CHECK(mk_os_open(name, 13, 14, 5) < 0);
    CHECK(mk_os_open((const uint8_t *)"//./pipe/x", 10, 10, 0) == -22);
    CHECK(mk_os_open((const uint8_t *)"file:stream", 11, 11, 5) == -22);
    CHECK(mk_os_open((const uint8_t *)"\xff", 1, 1, 0) == -22);
    CHECK(mk_os_open(name, 14, 14, 6) == -22 && mk_os_open(root, 9, 9, 7) == -22);
    CHECK(mk_os_open(name, 14, 14, 8) == -22);
    int64_t file = mk_os_open(name, 14, 14, 5);
    CHECK(file > 0 && mk_os_open(name, 14, 14, 1) < 0);
    uint8_t buf[72] = {0};
    CHECK(mk_os_write(file, name, 14, 10, 4) == 4);
    CHECK(mk_os_sync(file) == 0);
    CHECK(mk_os_read_at(file, buf, 72, 1, 4, 0) == 4);
    CHECK(!memcmp(buf + 1, "file", 4) && !buf[0] && !buf[5]);
    CHECK(mk_os_read_at(file, buf, 72, 0, 4, UINT64_C(1) << 32) == 0);
    CHECK(!memcmp(buf + 1, "file", 4) && !buf[0] && !buf[5]);
    CHECK(mk_os_read(file, buf, 72, 0, 1) == 0);
    CHECK(mk_os_read_at(file, buf, 72, UINT64_MAX, 1, 0) < 0);
    CHECK(mk_os_file_snapshot(file, buf, 63) < 0 && !memcmp(buf + 1, "file", 4));
    CHECK(mk_os_file_snapshot(file, buf, 72) == 64 && buf[24] == 4 && !buf[64]);
    uint8_t saved[72];
    memcpy(saved, buf, sizeof saved);
    CHECK(mk_os_file_stat(file, buf, sizeof buf) == -95 && !memcmp(buf, saved, sizeof saved));
    CHECK(mk_os_path_stat(name, 14, 14, buf, sizeof buf) == -95 && !memcmp(buf, saved, sizeof saved));
    CHECK(mk_os_close(file) == 0 && mk_os_close(file) < 0);
    CHECK(mk_os_read(file, buf, 72, 0, 1) < 0);
    int64_t owner = mk_os_open(name, 14, 14, 4);
    CHECK(owner > 0 && owner != file);
    CHECK(mk_os_read(owner, buf, 72, 0, 2) == 2 && !memcmp(buf, "fi", 2));
    CHECK(mk_os_read_at(owner, buf, 72, 0, 2, 3) == 1 && buf[0] == 'e');
    CHECK(mk_os_write(owner, name, 14, 0, 1) < 0);
    CHECK(mk_os_read(owner, buf, 72, 0, 4) == 2 && !memcmp(buf, "le", 2));
    CHECK(mk_os_read(owner, buf, 72, 0, 1) == 0 && mk_os_close(owner) == 0);
    int64_t locked = mk_os_open(name, 14, 14, 3);
    CHECK(locked > 0 && mk_os_open(name, 14, 14, 3) < 0 && mk_os_close(locked) == 0);
    CHECK(mk_os_link(name, 14, 14, copy, 14, 14) == 0);
    CHECK(mk_os_link(name, 14, 14, copy, 14, 14) == -17);
    int64_t dir = mk_os_open(root, 9, 9, 2);
    CHECK(dir > 0 && mk_os_sync(dir) == 0);
    CHECK(mk_os_dir_next(dir, buf, 72) == 4);
    CHECK(mk_os_dir_next(dir, buf, 72) == 4);
    CHECK(mk_os_dir_next(dir, buf, 72) == 0);
    CHECK(mk_os_unlink(copy, 14, 14) == 0 && mk_os_unlink(name, 14, 14) == 0);
    CHECK(mk_os_sync(dir) == 0 && mk_os_close(dir) == 0);
    int64_t tmp = mk_os_tempfile();
    CHECK(tmp > 0 && mk_os_close(tmp) == 0);
    return 0;
}
static int runtime_test(void) {
    uint8_t bytes[80] = {0};
    CHECK(mk_os_harden_process() == -95 && mk_os_signal_wait(0) == -95);
    CHECK(mk_os_steady_ns() >= 0);
    CHECK(mk_os_arg(1, bytes, 80) == 8 && !memcmp(bytes, "two args", 8));
    CHECK(mk_os_arg(2, bytes, 80) < 0);
    CHECK(mk_os_env_get((const uint8_t *)"TRIAL", 5, bytes, 2) == 5 && !memcmp(bytes, "va", 2));
    uint64_t used = 0;
    int64_t n = mk_vec_env_copy(NULL, 0, &used);
    CHECK(n >= 12 && used == 0);
    uint8_t *snapshot = mk_heap_alloc(n, 4096);
    CHECK(snapshot && (uintptr_t)snapshot % 4096 == 0);
    CHECK(mk_vec_env_copy(snapshot, n, &used) == n && used == (uint64_t)n);
    uint8_t first = snapshot[0];
    CHECK(mk_heap_realloc(snapshot, n, UINT64_MAX, 4096) == NULL && snapshot[0] == first);
    snapshot = mk_heap_realloc(snapshot, n, n + 32, 4096);
    CHECK(snapshot && snapshot[0] == first);
    mk_heap_free(snapshot, n + 32, 4096);
    CHECK(mk_os_random(bytes, 80, 81) < 0 && bytes[0] == 'v');
    CHECK(mk_os_random(bytes, 80, 64) == 0 && !bytes[64]);
    int64_t start = mk_os_steady_ms();
    CHECK(start >= 0 && mk_os_sleep_ms(2) == 0 && mk_os_steady_ms() >= start + 2);
    CHECK(mk_os_unix_seconds() > 0 && mk_os_unix_ms() > 0);
    return 0;
}
static void entry(void *ret) {
    int code = runtime_test();
    if (!code) code = file_test();
    if (!code) code = task_test();
    if (!code) code = tcp_test();
    *(int *)ret = code;
}
int main(int argc, char **argv) {
    int code;
    mk_rt_set_max_handles(128);
    mk_rt_main(argc, argv, entry, &code, 1, 256);
    return code;
}
