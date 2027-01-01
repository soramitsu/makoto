/* A native library takes and gives big integers under the documented ownership
 * rules, from several threads as well. */
#include "big.h"
#include <assert.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <process.h>
#undef small
#else
#include <pthread.h>
#endif
#define N(x) makoto_3big_##x
#define F(x) makoto_3big_4code_##x
static N(big) shared;
#ifdef _WIN32
static unsigned __stdcall work(void *arg) {
#else
static void *work(void *arg) {
#endif
    (void)arg;
    for (int i = 0; i < 2000; ++i) {
        N(big) three[3] = {N(big_share)(shared), {.small = i}, {.small = -i}};
        N(slice_mk_big) xs = {three, 3};
        N(big) sum = F(total)(&xs);
        uint64_t limb[3];
        assert(N(big_export)(sum, limb, 3) == 3 && limb[0] == 5 && limb[1] == 0 && limb[2] == 7 && sum.small < 0);
        N(big_discard)(sum);
        N(big_discard)(three[0]);
    }
    return 0;
}
int main(void) {
    const uint64_t limbs[4] = {5, 0, 7, 0};
    shared = N(big_import)(limbs, 4, 1);
    N(s0) f = {N(big_share)(shared), N(big_import)(limbs, 3, 0)}, g = F(half)(f);
    uint64_t low = 0;
    assert(N(big_export)(g.f1, &low, 1) == 3 && low == 10);
    F(scale)(&f, (N(big)){.small = -1});
    assert(f.f0.small == 1 && N(big_export)(f.f0, 0, 0) == 3);
    N(big) minimum = N(big_import)((const uint64_t[1]){UINT64_C(1) << 63}, 1, 1);
    assert(!minimum.p && minimum.small == INT64_MIN);
    N(big_discard)(f.f0); N(big_discard)(f.f1); N(big_discard)(g.f0); N(big_discard)(g.f1);
#ifdef _WIN32
    HANDLE t[4];
    for (int i = 0; i < 4; ++i) {
        t[i] = (HANDLE)_beginthreadex(NULL, 0, work, NULL, 0, NULL);
        assert(t[i] != NULL);
    }
    for (int i = 0; i < 4; ++i) {
        assert(WaitForSingleObject(t[i], INFINITE) == WAIT_OBJECT_0);
        assert(CloseHandle(t[i]));
    }
#else
    pthread_t t[4];
    for (int i = 0; i < 4; ++i) assert(!pthread_create(&t[i], 0, work, 0));
    for (int i = 0; i < 4; ++i) assert(!pthread_join(t[i], 0));
#endif
    N(big_discard)(shared);
    return 0;
}
