/* Scheduler, task, park/unpark, cancellation, lock and channel tests of the Makoto host
 * runtime, run as the root task of mk_rt_main.
 *
 * usage: sched_test WORKERS STACK_KIB [all|guard-small|guard-big|abandon|exit-code]
 * Every wait in these tests is bounded by a deadline far above the expected time (the
 * machine that runs them may be heavily loaded); exceeding it fails the test. */
#include "check.h"

#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

static uint32_t stack_kib;
static const uint64_t SLACK_MS = 120000; /* the bound on any wait that should succeed */

static uint64_t now_ms(void) { return (uint64_t)mk_os_steady_ms(); }

/* --- spawn, join, results ------------------------------------------------------------- */

static void double_entry(void *block, void *ret) {
    uint64_t v = (uint64_t)(uintptr_t)block;
    mk_rt_yield();
    v *= 2;
    memcpy(ret, &v, sizeof v);
}

static void test_spawn_join(void) {
    enum { N = 200 };
    uint64_t tasks[N];
    for (uint64_t i = 0; i < N; ++i) {
        tasks[i] = mk_rt_spawn(double_entry, (void *)(uintptr_t)(i + 1), sizeof(uint64_t));
        CHECK(tasks[i] != 0);
        CHECK_EQ(mk_rt_task_id(tasks[i]), tasks[i]);
        for (uint64_t j = 0; j < i; ++j) CHECK(tasks[j] != tasks[i]);
    }
    for (uint64_t i = 0; i < N; ++i) {
        uint64_t r = 0;
        mk_rt_join(tasks[i], &r);
        CHECK_EQ(r, 2 * (i + 1));
    }
    note("spawn and join 200 tasks with results");
}

static _Atomic uint64_t counter;

static void count_entry(void *block, void *ret) {
    (void)block;
    (void)ret;
    if (atomic_fetch_add(&counter, 1) % 3 == 0) mk_rt_yield();
}

static void test_many_tasks(void) {
    enum { N = 10000 };
    uint64_t *tasks = malloc(N * sizeof *tasks);
    CHECK(tasks);
    atomic_store(&counter, 0);
    for (int i = 0; i < N; ++i) {
        tasks[i] = mk_rt_spawn(count_entry, NULL, 0);
        CHECK(tasks[i] != 0);
    }
    for (int i = 0; i < N; ++i) mk_rt_join(tasks[i], NULL);
    CHECK_EQ(atomic_load(&counter), N);
    free(tasks);
    note("10,000 live tasks spawned and joined");
}

/* --- identity ------------------------------------------------------------------------- */

static void current_entry(void *block, void *ret) {
    (void)block;
    uint64_t id = mk_rt_current();
    memcpy(ret, &id, sizeof id);
}

static void test_identity(uint32_t workers) {
    CHECK_EQ(mk_rt_workers(), workers);
    uint64_t root = mk_rt_current();
    CHECK(root != 0);
    uint64_t t = mk_rt_spawn(current_entry, NULL, sizeof(uint64_t));
    uint64_t seen = 0;
    mk_rt_join(t, &seen);
    CHECK_EQ(seen, t);
    CHECK(seen != root);
    note("current, task_id and workers");
}

/* --- detach and result drops ---------------------------------------------------------- */

static _Atomic uint64_t dropped, finished;

static void drop_counter(void *ret) {
    uint64_t v;
    memcpy(&v, ret, sizeof v);
    CHECK_EQ(v, 77);
    atomic_fetch_add(&dropped, 1);
}

static void seventy_seven(void *block, void *ret) {
    uint64_t park_first = (uint64_t)(uintptr_t)block;
    if (park_first) CHECK_EQ(mk_rt_park(now_ms() + 20), -ETIMEDOUT);
    memcpy(ret, &(uint64_t){77}, sizeof(uint64_t));
    atomic_fetch_add(&finished, 1);
}

static void test_detach(void) {
    enum { N = 64 };
    atomic_store(&dropped, 0);
    atomic_store(&finished, 0);
    uint64_t early[N];
    /* Finished before detach: the drop runs on the detaching task. */
    for (int i = 0; i < N; ++i) early[i] = mk_rt_spawn(seventy_seven, NULL, sizeof(uint64_t));
    uint64_t deadline = now_ms() + SLACK_MS;
    while (atomic_load(&finished) < N) {
        CHECK(now_ms() < deadline);
        mk_os_sleep_ms(1);
    }
    for (int i = 0; i < N; ++i) mk_rt_detach(early[i], drop_counter);
    CHECK_EQ(atomic_load(&dropped), N);
    /* Detached while running: the drop runs on the finishing task. */
    for (int i = 0; i < N; ++i) mk_rt_detach(mk_rt_spawn(seventy_seven, (void *)1, sizeof(uint64_t)), drop_counter);
    /* No result to drop, and a NULL drop function. */
    for (int i = 0; i < N; ++i) mk_rt_detach(mk_rt_spawn(count_entry, NULL, 0), NULL);
    while (atomic_load(&dropped) < 2 * N) {
        CHECK(now_ms() < deadline);
        mk_os_sleep_ms(1);
    }
    note("detach before and after finishing, with and without drops");
}

/* --- park and unpark ------------------------------------------------------------------ */

static void test_park_basics(void) {
    uint64_t me = mk_rt_current();
    mk_rt_unpark(me);
    CHECK_EQ(mk_rt_park(MK_NO_DEADLINE_FOR_TESTS), 0); /* the permit */
    mk_rt_unpark(me);
    mk_rt_unpark(me); /* one permit, not two */
    CHECK_EQ(mk_rt_park(now_ms() + 1000), 0);
    uint64_t start = now_ms();
    CHECK_EQ(mk_rt_park(start + 30), -ETIMEDOUT);
    CHECK(now_ms() >= start + 30);
    CHECK_EQ(mk_rt_park(0), -ETIMEDOUT);       /* a past deadline */
    CHECK_EQ(mk_rt_park(now_ms()), -ETIMEDOUT);
    mk_rt_unpark(0xFFFFFFFFFFFFull);           /* unknown ids are ignored */
    note("park permits, deadlines, unknown unpark");
}

struct pingpong { uint64_t peer; _Atomic uint64_t turn; uint64_t rounds; _Atomic uint64_t a, b; };

static void pong_entry(void *block, void *ret) {
    (void)ret;
    struct pingpong *p = block;
    for (uint64_t i = 0; i < p->rounds; ++i) {
        uint64_t deadline = now_ms() + SLACK_MS;
        while (atomic_load(&p->turn) != 1) CHECK(mk_rt_park(deadline) == 0 || atomic_load(&p->turn) == 1);
        atomic_store(&p->turn, 0);
        atomic_fetch_add(&p->b, 1);
        mk_rt_unpark(p->peer);
    }
}

static void ping_entry(void *block, void *ret) {
    (void)ret;
    struct pingpong *p = block;
    p->peer = mk_rt_current();
    uint64_t pong = mk_rt_spawn(pong_entry, p, 0);
    CHECK(pong);
    for (uint64_t i = 0; i < p->rounds; ++i) {
        atomic_store(&p->turn, 1);
        atomic_fetch_add(&p->a, 1);
        mk_rt_unpark(pong);
        uint64_t deadline = now_ms() + SLACK_MS;
        while (atomic_load(&p->turn) != 0) CHECK(mk_rt_park(deadline) == 0 || atomic_load(&p->turn) == 0);
    }
    mk_rt_join(pong, NULL);
}

static void test_park_races(void) {
    enum { PAIRS = 16, ROUNDS = 2000 };
    struct pingpong p[PAIRS];
    uint64_t t[PAIRS];
    for (int i = 0; i < PAIRS; ++i) {
        memset(&p[i], 0, sizeof p[i]);
        p[i].rounds = ROUNDS;
        t[i] = mk_rt_spawn(ping_entry, &p[i], 0);
        CHECK(t[i]);
    }
    for (int i = 0; i < PAIRS; ++i) {
        mk_rt_join(t[i], NULL);
        CHECK_EQ(atomic_load(&p[i].a), ROUNDS);
        CHECK_EQ(atomic_load(&p[i].b), ROUNDS);
    }
    note("park/unpark hand-offs: 16 pairs x 2000 rounds, no lost wake-up");
}

static void deadline_entry(void *block, void *ret) {
    uint64_t delay = (uint64_t)(uintptr_t)block;
    uint64_t start = now_ms(), deadline = start + delay;
    int64_t rc = mk_rt_park(deadline);
    uint64_t late = now_ms();
    CHECK_EQ(rc, -ETIMEDOUT);
    CHECK(late >= deadline);
    memcpy(ret, &late, sizeof late);
}

static void test_deadlines(void) {
    enum { N = 500 };
    uint64_t t[N], seed = 7;
    for (int i = 0; i < N; ++i) t[i] = mk_rt_spawn(deadline_entry, (void *)(uintptr_t)(rng_next(&seed) % 200), sizeof(uint64_t));
    for (int i = 0; i < N; ++i) mk_rt_join(t[i], &(uint64_t){0});
    note("500 parks with random deadlines expire, none early");
}

/* --- cancellation --------------------------------------------------------------------- */

static void park_forever_entry(void *block, void *ret) {
    (void)block;
    int64_t rc = mk_rt_park(MK_NO_DEADLINE_FOR_TESTS);
    int64_t again = mk_rt_park(now_ms() + 1000); /* sticky */
    int64_t slept = mk_os_sleep_ms(0);
    int64_t rcs[3] = {rc, again, slept};
    memcpy(ret, rcs, sizeof rcs);
}

static void sleep_forever_entry(void *block, void *ret) {
    (void)block;
    int64_t rc = mk_os_sleep_until(now_ms() + 10 * SLACK_MS);
    memcpy(ret, &rc, sizeof rc);
}

static void cancel_self_entry(void *block, void *ret) {
    (void)block;
    mk_rt_cancel(mk_rt_current());
    int64_t rcs[2] = {mk_rt_park(MK_NO_DEADLINE_FOR_TESTS), mk_os_sleep_ms(1)};
    memcpy(ret, rcs, sizeof rcs);
}

static void test_cancel(void) {
    uint64_t t = mk_rt_spawn(park_forever_entry, NULL, 3 * sizeof(int64_t));
    mk_os_sleep_ms(20);
    mk_rt_cancel(t);
    mk_rt_cancel(t); /* idempotent */
    int64_t rcs[3];
    mk_rt_join(t, rcs);
    CHECK_EQ(rcs[0], -ECANCELED);
    CHECK_EQ(rcs[1], -ECANCELED);
    CHECK_EQ(rcs[2], -ECANCELED);

    t = mk_rt_spawn(sleep_forever_entry, NULL, sizeof(int64_t));
    mk_os_sleep_ms(20);
    mk_rt_cancel(t);
    int64_t rc = 0;
    mk_rt_join(t, &rc);
    CHECK_EQ(rc, -ECANCELED);

    /* Cancelled before it first runs. */
    t = mk_rt_spawn(park_forever_entry, NULL, 3 * sizeof(int64_t));
    mk_rt_cancel(t);
    mk_rt_join(t, rcs);
    CHECK_EQ(rcs[0], -ECANCELED);

    t = mk_rt_spawn(cancel_self_entry, NULL, 2 * sizeof(int64_t));
    mk_rt_join(t, rcs);
    CHECK_EQ(rcs[0], -ECANCELED);
    CHECK_EQ(rcs[1], -ECANCELED);

    /* Cancelling a finished, unjoined task has no effect. */
    t = mk_rt_spawn(count_entry, NULL, 0);
    mk_os_sleep_ms(10);
    mk_rt_cancel(t);
    mk_rt_join(t, NULL);
    note("cancellation of parked, sleeping, unstarted, self and finished tasks");
}

static void cancel_race_entry(void *block, void *ret) {
    (void)block;
    int64_t rc = mk_rt_park(now_ms() + SLACK_MS);
    CHECK(rc == -ECANCELED || rc == 0);
    rc = mk_rt_park(now_ms() + SLACK_MS);
    memcpy(ret, &rc, sizeof rc);
}

static void test_cancel_races(void) {
    enum { N = 400 };
    uint64_t t[N];
    for (int i = 0; i < N; ++i) t[i] = mk_rt_spawn(cancel_race_entry, NULL, sizeof(int64_t));
    for (int i = 0; i < N; ++i) {
        if (i % 2) mk_rt_unpark(t[i]);
        mk_rt_cancel(t[i]);
    }
    for (int i = 0; i < N; ++i) {
        int64_t rc = 0;
        mk_rt_join(t[i], &rc);
        CHECK_EQ(rc, -ECANCELED);
    }
    note("cancel racing unpark and park: 400 tasks, every later park cancelled");
}

/* --- locks ---------------------------------------------------------------------------- */

static mk_lock shared_lock;
static uint64_t shared_value; /* only under shared_lock */

static void lock_entry(void *block, void *ret) {
    (void)ret;
    uint64_t n = (uint64_t)(uintptr_t)block;
    for (uint64_t i = 0; i < n; ++i) {
        mk_rt_lock(&shared_lock);
        uint64_t v = shared_value;
        shared_value = v + 1;
        mk_rt_unlock(&shared_lock);
        if (i % 64 == 0) mk_rt_yield();
    }
}

static void test_locks(void) {
    enum { N = 64, EACH = 5000 };
    uint64_t t[N];
    shared_value = 0;
    for (int i = 0; i < N; ++i) t[i] = mk_rt_spawn(lock_entry, (void *)(uintptr_t)EACH, 0);
    for (int i = 0; i < N; ++i) mk_rt_join(t[i], NULL);
    mk_rt_lock(&shared_lock);
    CHECK_EQ(shared_value, (uint64_t)N * EACH);
    mk_rt_unlock(&shared_lock);
    note("contended lock: 64 tasks x 5000 increments");
}

/* --- channels: a model of makoto-tokio's channel over a lock, park and unpark --------- */

struct waiter { uint64_t task; bool woken; struct waiter *next; };
struct chan {
    mk_lock lock;
    uint64_t items[16];
    unsigned head, len;
    bool closed;
    struct waiter *receivers, *senders;
};

static void wake_all(struct waiter **list) {
    for (struct waiter *w = *list; w; w = w->next) {
        w->woken = true;
        mk_rt_unpark(w->task);
    }
    *list = NULL;
}

static void wake_one(struct waiter **list) {
    struct waiter *w = *list;
    if (!w) return;
    *list = w->next;
    w->woken = true;
    mk_rt_unpark(w->task);
}

static void unlink_waiter(struct waiter **list, struct waiter *me) {
    for (struct waiter **p = list; *p; p = &(*p)->next)
        if (*p == me) {
            *p = me->next;
            return;
        }
}

/* Wait on `list` with the channel lock held; returns with it held. */
static void chan_wait(struct chan *c, struct waiter **list) {
    struct waiter me = {mk_rt_current(), false, *list};
    *list = &me;
    mk_rt_unlock(&c->lock);
    int64_t rc = mk_rt_park(now_ms() + SLACK_MS);
    CHECK(rc == 0);
    mk_rt_lock(&c->lock);
    if (!me.woken) unlink_waiter(list, &me);
}

static bool chan_send(struct chan *c, uint64_t v) {
    mk_rt_lock(&c->lock);
    for (;;) {
        if (c->closed) {
            mk_rt_unlock(&c->lock);
            return false;
        }
        if (c->len < 16) {
            c->items[(c->head + c->len++) % 16] = v;
            wake_one(&c->receivers);
            mk_rt_unlock(&c->lock);
            return true;
        }
        chan_wait(c, &c->senders);
    }
}

/* 1 with *v, or 0 when closed and empty. */
static int chan_recv(struct chan *c, uint64_t *v) {
    mk_rt_lock(&c->lock);
    for (;;) {
        if (c->len) {
            *v = c->items[c->head];
            c->head = (c->head + 1) % 16;
            c->len--;
            wake_one(&c->senders);
            mk_rt_unlock(&c->lock);
            return 1;
        }
        if (c->closed) {
            mk_rt_unlock(&c->lock);
            return 0;
        }
        chan_wait(c, &c->receivers);
    }
}

static void chan_close(struct chan *c) {
    mk_rt_lock(&c->lock);
    c->closed = true;
    wake_all(&c->receivers);
    wake_all(&c->senders);
    mk_rt_unlock(&c->lock);
}

struct chan_job { struct chan *c; uint64_t base, count; _Atomic uint64_t *sent, *received, *sum; };

static void producer(void *block, void *ret) {
    (void)ret;
    struct chan_job *j = block;
    for (uint64_t i = 0; i < j->count; ++i) {
        if (!chan_send(j->c, j->base + i)) return;
        atomic_fetch_add(j->sent, 1);
    }
}

static void consumer(void *block, void *ret) {
    (void)ret;
    struct chan_job *j = block;
    uint64_t v;
    while (chan_recv(j->c, &v)) {
        atomic_fetch_add(j->received, 1);
        atomic_fetch_add(j->sum, v);
    }
}

static void run_channel(bool close_early) {
    enum { P = 8, C = 8, EACH = 2000 };
    struct chan c;
    memset(&c, 0, sizeof c);
    _Atomic uint64_t sent = 0, received = 0, sum = 0;
    struct chan_job jobs[P + C];
    uint64_t t[P + C];
    for (int i = 0; i < P + C; ++i) {
        jobs[i] = (struct chan_job){&c, (uint64_t)i * EACH, EACH, &sent, &received, &sum};
        t[i] = mk_rt_spawn(i < P ? producer : consumer, &jobs[i], 0);
        CHECK(t[i]);
    }
    if (close_early) {
        mk_os_sleep_ms(2);
        chan_close(&c);
        for (int i = 0; i < P + C; ++i) mk_rt_join(t[i], NULL);
        CHECK_EQ(atomic_load(&sent), atomic_load(&received));
    } else {
        for (int i = 0; i < P; ++i) mk_rt_join(t[i], NULL);
        chan_close(&c);
        for (int i = P; i < P + C; ++i) mk_rt_join(t[i], NULL);
        uint64_t n = (uint64_t)P * EACH;
        CHECK_EQ(atomic_load(&received), n);
        CHECK_EQ(atomic_load(&sum), n * (n - 1) / 2);
    }
}

static void test_channels(void) {
    run_channel(false);
    for (int i = 0; i < 20; ++i) run_channel(true);
    note("channel model: 8x8 tasks, every item once; 20 close races");
}

/* --- exit paths and stacks ------------------------------------------------------------ */

static void nested_entry(void *block, void *ret) {
    uint64_t depth = (uint64_t)(uintptr_t)block, r = depth;
    if (depth) {
        uint64_t child = mk_rt_spawn(nested_entry, (void *)(uintptr_t)(depth - 1), sizeof r);
        CHECK(child);
        uint64_t sub = 0;
        mk_rt_join(child, &sub);
        r += sub;
    }
    memcpy(ret, &r, sizeof r);
}

static void slow_entry(void *block, void *ret) {
    (void)block;
    mk_os_sleep_ms(30);
    memcpy(ret, &(uint64_t){5}, sizeof(uint64_t));
}

static void test_exit_paths(void) {
    uint64_t r = 0, t = mk_rt_spawn(nested_entry, (void *)(uintptr_t)50, sizeof r);
    mk_rt_join(t, &r);
    CHECK_EQ(r, 50 * 51 / 2);
    t = mk_rt_spawn(slow_entry, NULL, sizeof r); /* join waits */
    mk_rt_join(t, &r);
    CHECK_EQ(r, 5);
    t = mk_rt_spawn(double_entry, (void *)3, sizeof r); /* finished before join */
    mk_os_sleep_ms(20);
    mk_rt_join(t, &r);
    CHECK_EQ(r, 6);
    t = mk_rt_spawn(double_entry, (void *)3, sizeof r);
    mk_rt_join(t, NULL); /* the result is discarded */
    note("nested spawn chains, join before and after finish");
}

static _Atomic char sink; /* written by many tasks at once: atomic, relaxed */

/* ASan may place fixed-size locals on a separate fake stack. Measure from
 * the real entry frame and use a dynamic allocation in each recursion so
 * the bytes we touch and measure belong to the task stack in every build. */
static volatile const unsigned frame_bytes = 512;

static uintptr_t deep(unsigned n, uintptr_t top) {
    volatile char frame[frame_bytes];
    frame[0] = (char)n;
    frame[511] = (char)n;
    uintptr_t used = top - (uintptr_t)&frame[0];
    if (n) used = deep(n - 1, top);
    atomic_store_explicit(&sink, (char)(frame[0] + frame[511]), memory_order_relaxed);
    return used;
}

static void deep_entry(void *block, void *ret) {
    (void)block;
    uintptr_t top = (uintptr_t)__builtin_frame_address(0);
    /* Measure the frame size, then use about 80% of the stack. */
    uintptr_t per = deep(8, top) / 9;
    unsigned levels = (unsigned)((uint64_t)stack_kib * 1024 * 8 / 10 / (per ? per : 1));
    uintptr_t used = deep(levels, top);
    memcpy(ret, &used, sizeof used);
}

static void test_deep_stacks(void) {
    enum { N = 8 };
    uint64_t t[N];
    for (int i = 0; i < N; ++i) t[i] = mk_rt_spawn(deep_entry, NULL, sizeof(uintptr_t));
    for (int i = 0; i < N; ++i) {
        uintptr_t used = 0;
        mk_rt_join(t[i], &used);
        CHECK(used > (uintptr_t)stack_kib * 1024 * 7 / 10);
        CHECK(used < (uintptr_t)stack_kib * 1024);
    }
    note("8 tasks each use about 80% of their stacks");
}

/* --- the guard page (in a child process) ---------------------------------------------- */

static volatile uintptr_t limit = UINTPTR_MAX; /* never reached: defeats -Winfinite-recursion */

static uintptr_t endless(uintptr_t n) {
    volatile char frame[256];
    frame[0] = (char)n;
    if (n == limit) return 0;
    return endless(n + 1) + frame[0];
}

static void overflow_small_entry(void *block, void *ret) {
    (void)block;
    (void)ret;
    atomic_store_explicit(&sink, (char)endless(0), memory_order_relaxed);
}

/* A frame larger than the guard page: only stack probes (___chkstk_darwin, or
 * -fstack-clash-protection on Linux) keep it from stepping over the guard. */
static uintptr_t endless_big(uintptr_t n) {
    volatile char frame[65536];
    frame[0] = (char)n;
    frame[65535] = (char)n;
    if (n == limit) return 0;
    return endless_big(n + 1) + frame[0] + frame[65535];
}

static void overflow_big_entry(void *block, void *ret) {
    (void)block;
    (void)ret;
    atomic_store_explicit(&sink, (char)endless_big(0), memory_order_relaxed);
}

/* --- driver --------------------------------------------------------------------------- */

static const char *mode = "all";
static uint32_t worker_arg;

static void root(void *ret) {
    int code = 0;
    if (!strcmp(mode, "guard-small") || !strcmp(mode, "guard-big")) {
        uint64_t t = mk_rt_spawn(mode[6] == 's' ? overflow_small_entry : overflow_big_entry, NULL, 0);
        mk_rt_join(t, NULL);
        code = 3; /* not reached: the overflow faults on the guard page */
    } else if (!strcmp(mode, "abandon")) {
        for (int i = 0; i < 32; ++i) CHECK(mk_rt_spawn(park_forever_entry, NULL, 3 * sizeof(int64_t)));
        mk_os_sleep_ms(10);
        code = 0; /* return with 32 parked tasks: the process must still exit */
    } else if (!strcmp(mode, "exit-code")) {
        code = 42;
    } else {
        test_identity(worker_arg);
        test_spawn_join();
        test_exit_paths();
        test_park_basics();
        test_cancel();
        test_cancel_races();
        test_deadlines();
        test_detach();
        test_locks();
        test_park_races();
        test_channels();
        test_deep_stacks();
        test_many_tasks();
    }
    memcpy(ret, &code, sizeof code);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: sched_test WORKERS STACK_KIB [MODE]\n");
        return 2;
    }
    worker_arg = (uint32_t)strtoul(argv[1], NULL, 10);
    stack_kib = (uint32_t)strtoul(argv[2], NULL, 10);
    if (argc > 3) mode = argv[3];
    setvbuf(stderr, NULL, _IONBF, 0);
    fprintf(stderr, "sched_test: %u workers, %u KiB stacks, %s\n", worker_arg, stack_kib, mode);
    int code = -1;
    mk_rt_main(argc, argv, root, &code, worker_arg, stack_kib);
    if (code == 0 && !strcmp(mode, "all")) fprintf(stderr, "sched_test: all passed\n");
    return code;
}
