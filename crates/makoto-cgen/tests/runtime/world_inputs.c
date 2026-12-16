/* Run the checked-suite adapter against the actual scheduler. The CLI tests
 * cover parsing the world and emitting its tables. This fixture supplies the
 * tables directly so we can also cross-compile it for the Linux guests. */
#include "check.h"
#include "../../src/env_lookup.h"

static const int64_t mk_world_steady[] = {1000, 5, 0};
static const int64_t mk_world_unix[] = {2501, 3002, 0};
static const uint8_t mk_world_random[] = {7, 0, 255, 0};
typedef struct { const uint8_t *ptr; uint64_t len; } mk_world_bytes;
static const mk_world_bytes mk_world_args[] = {
    {(const uint8_t *)"a\0b", 3}, {NULL, 0}
};
static const mk_world_bytes mk_world_env[] = {
    {(const uint8_t *)"X", 1}, {(const uint8_t *)"a=b", 3}, {NULL, 0}
};
static const int64_t mk_world_enobufs = ENOBUFS;
static const int64_t mk_world_etimedout = ETIMEDOUT;
#define MK_ATOMIC_CAS(p, e, v) atomic_compare_exchange_strong((p), (e), (v))
#include "../../src/test_world.c"

static void inputs(void) {
    uint8_t out[5] = {9, 9, 9, 9, 9};
    CHECK_EQ(mk_test_os_random(out + 1, 3, 4), -EINVAL);
    CHECK_EQ(mk_test_os_random(out + 1, 3, 1), 0);
    CHECK_EQ(mk_test_os_random(out + 2, 2, 2), 0);
    CHECK_EQ(mk_test_os_random(NULL, 0, 0), 0);
    CHECK(!memcmp(out, (uint8_t[]){9, 7, 0, 255, 9}, sizeof(out)));
    CHECK_EQ(mk_test_os_arg(1, out, sizeof(out)), -ENOENT);
    CHECK_EQ(mk_test_os_arg(0, out, 2), -ENOBUFS);
    CHECK_EQ(out[0], 9);
    CHECK_EQ(mk_test_os_arg(0, out, sizeof(out)), 3);
    CHECK(!memcmp(out, "a\0b", 3));
    const uint8_t key[] = "X";
    out[2] = 9;
    CHECK_EQ(mk_test_os_env_get(key, 1, out, 2), 3);
    CHECK(!memcmp(out, "a=", 2));
    CHECK_EQ(out[2], 9);
    CHECK_EQ(mk_test_os_env_get(NULL, 0, out, 3), -EINVAL);
    CHECK_EQ(mk_test_os_env_get((const uint8_t *)"=", 1, out, 3), -EINVAL);
    CHECK_EQ(mk_test_os_env_get((const uint8_t *)"Y", 1, out, 3), -ENOENT);
    CHECK_EQ(mk_test_os_env_get(key, 2, out, 3), -EINVAL);
    uint8_t image[6] = {1};
    uint64_t size = 0;
    CHECK_EQ(mk_test_vec_env_copy(image, 5, &size), 6);
    CHECK_EQ(size, 0);
    CHECK_EQ(image[0], 1);
    CHECK_EQ(mk_test_vec_env_copy(image, sizeof(image), &size), 6);
    CHECK_EQ(size, 6);
    CHECK_EQ(mk_env_lookup(image, size, key, 1, out, 3), 3);
    CHECK(!memcmp(out, "a=b", 3));
    CHECK_EQ(mk_test_os_unix_seconds(), 2);
    CHECK_EQ(mk_test_os_unix_ms(), 3002);
}

static void cancelled(void *block, void *ret) {
    (void)block;
    (void)ret;
    CHECK_EQ(mk_test_rt_park(2000), -ECANCELED);
    CHECK_EQ(mk_test_os_sleep_until(2000), -ECANCELED);
    CHECK_EQ(mk_test_os_sleep_ms(1), -ECANCELED);
}

static void task(void *result) {
    CHECK_EQ(mk_test_os_steady_ms(), 1000);
    CHECK_EQ(mk_test_os_sleep_until(1002), 0);
    CHECK_EQ(mk_test_os_steady_ms(), 5);
    CHECK_EQ(mk_test_os_sleep_ms(1), 0);
    CHECK_EQ(mk_world_now, 1003);
    mk_rt_unpark(mk_rt_current());
    CHECK_EQ(mk_test_rt_park(2000), 0);
    CHECK_EQ(mk_world_now, 1003);
    CHECK_EQ(mk_test_rt_park(1005), -ETIMEDOUT);
    CHECK_EQ(mk_test_rt_park(1004), -ETIMEDOUT);
    CHECK_EQ(mk_world_now, 1005);
    uint64_t child = mk_rt_spawn(cancelled, NULL, 0);
    CHECK(child != 0);
    mk_rt_cancel(child);
    mk_rt_join(child, NULL);
    CHECK_EQ(mk_world_now, 1005);
    *(int *)result = 0;
}

int main(int argc, char **argv) {
    inputs();
    int result = 1;
    mk_rt_main(argc, argv, task, &result, 1, 1024);
    CHECK_EQ(result, 0);
    note("world inputs, sleep, park timeout, permit and cancellation");
    return 0;
}
