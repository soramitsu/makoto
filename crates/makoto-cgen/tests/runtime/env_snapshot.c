/* Capture while single-threaded. Only the C test harness can change the
 * process environment. No environment values are logged. */
#include "check.h"
#include "../../src/env_lookup.h"

int main(void) {
    const uint8_t key[] = "MAKOTO_SNAPSHOT_TEST";
    const uint64_t n = sizeof(key) - 1;
    CHECK_EQ(setenv((const char *)key, "a=b", 1), 0);
    uint64_t size = 0;
    int64_t needed = mk_vec_env_copy(NULL, 0, &size);
    CHECK(needed > 0);
    CHECK_EQ(size, 0);
    uint8_t *data = malloc((size_t)needed);
    CHECK(data);
    memset(data, 7, (size_t)needed);
    CHECK_EQ(mk_vec_env_copy(data, (uint64_t)needed - 1, &size), needed);
    CHECK_EQ(size, 0);
    for (int64_t i = 0; i < needed; ++i) CHECK_EQ(data[i], 7);
    CHECK_EQ(mk_vec_env_copy(data, (uint64_t)needed, &size), needed);
    CHECK_EQ(size, needed);

    CHECK_EQ(setenv((const char *)key, "later", 1), 0);
    uint8_t out[6] = {9, 9, 9, 9, 9, 9};
    CHECK_EQ(mk_env_lookup(data, size, key, n, NULL, 0), 3);
    CHECK_EQ(mk_env_lookup(data, size, key, n, out, 1), 3);
    CHECK_EQ(out[0], 'a');
    CHECK_EQ(out[1], 9);
    CHECK_EQ(mk_env_lookup(data, size, key, n, out, sizeof(out)), 3);
    CHECK(!memcmp(out, "a=b", 3));
    CHECK_EQ(out[3], 9);
    CHECK_EQ(mk_os_env_get(key, n, out, sizeof(out)), 5);
    CHECK(!memcmp(out, "later", 5));
    CHECK_EQ(out[5], 9);
    free(data);

    const uint8_t image[] = {'X','=','a',0,'Y','=',0,'Z','=','a'};
    const uint8_t bad[] = {'X',0,'Y'};
    CHECK_EQ(mk_env_lookup(image, sizeof(image), image + 4, 1, out, 1), 0);
    CHECK_EQ(mk_env_lookup(image, sizeof(image), image + 7, 1, out, 1), -ENOENT);
    CHECK_EQ(mk_env_lookup(image, sizeof(image), NULL, 0, out, 1), -EINVAL);
    CHECK_EQ(mk_env_lookup(image, sizeof(image), image, 2, out, 1), -EINVAL);
    CHECK_EQ(mk_env_lookup(image, sizeof(image), bad, sizeof(bad), out, 1), -EINVAL);
    CHECK_EQ(mk_env_lookup(NULL, 0, key, n, out, 1), -ENOENT);
    CHECK(!memcmp(out, "later", 5));
    note("owned environment snapshot and bounded pure lookup");
    return 0;
}
