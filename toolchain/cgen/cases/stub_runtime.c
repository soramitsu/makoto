/* A single-threaded stand-in for the task runtime with the signatures of rt_abi.h,
   from crates/makoto-cgen/src/emission_tests/core02.rs. A spawned task runs to the
   end inside mk_rt_spawn. Wrong use of a lock or a handle aborts. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint32_t word; } mk_lock;
void *mk_heap_alloc(uint64_t size, uint64_t align) { (void)align; return calloc(1, size ? (size_t)size : 1); }
void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    (void)old_size; (void)align; return realloc(p, new_size ? (size_t)new_size : 1);
}
void mk_heap_free(void *p, uint64_t size, uint64_t align) { (void)size; (void)align; free(p); }
typedef struct { void *ret; uint64_t size; int live; } task;
static task tasks[64];
static uint64_t next_task = 1;
uint64_t mk_rt_spawn(void (*entry)(void *, void *), void *block, uint64_t ret_size) {
    if (next_task >= 64) return 0;
    uint64_t id = next_task++;
    tasks[id].ret = calloc(1, ret_size ? (size_t)ret_size : 1);
    tasks[id].size = ret_size;
    tasks[id].live = 1;
    entry(block, tasks[id].ret);
    return id;
}
static task *live(uint64_t t) { if (t == 0 || t >= next_task || !tasks[t].live) abort(); return &tasks[t]; }
void mk_rt_join(uint64_t t, void *out) { task *k = live(t); memcpy(out, k->ret, (size_t)k->size); free(k->ret); k->live = 0; }
void mk_rt_detach(uint64_t t, void (*drop)(void *)) { task *k = live(t); if (drop) drop(k->ret); free(k->ret); k->live = 0; }
void mk_rt_cancel(uint64_t t) { (void)live(t); }
void mk_rt_yield(void) {}
int64_t mk_rt_park(uint64_t deadline) { (void)deadline; return 0; }
void mk_rt_unpark(uint64_t id) { (void)id; }
uint64_t mk_rt_current(void) { return 0; }
uint64_t mk_rt_task_id(uint64_t t) { return t; }
uint32_t mk_rt_workers(void) { return 1; }
void mk_rt_lock(mk_lock *l) { if (l->word) abort(); l->word = 1; }
void mk_rt_unlock(mk_lock *l) { if (!l->word) abort(); l->word = 0; }
static uint32_t handles;
void mk_rt_set_max_handles(uint32_t max_handles) { handles = max_handles; }
void mk_rt_main(int argc, char **argv, void (*entry)(void *), void *ret, uint32_t workers, uint32_t stack_kib) {
    (void)argc; (void)argv;
    if (workers != 0 || stack_kib != 256 || handles != 65536) abort();
    entry(ret);
}
