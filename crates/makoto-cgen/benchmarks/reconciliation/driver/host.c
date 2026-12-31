/* The C interface of the reconciliation kernel. This file only marshals
 * arguments. It must not know any reconciliation rule or expected value. */
#if !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif
#define RECONCILIATION_HOST
#include "host.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define KERNEL(name) makoto_23niue_fee_reconciliation_14reconciliation_##name

struct bytes { uint8_t *data; uint64_t len; };
struct words { uint64_t *data; uint64_t len; };
struct wide { uint64_t hi, lo; };
struct totals {
    uint64_t maintenance_receipts;
    struct wide scheduled, collected, waived;
    uint64_t payment_receipts;
    struct wide qualifying, payment_collected;
};
struct window { uint64_t periods; struct wide debits, collected, waived; };
struct statement { struct wide period_collected, collected, waived; };
struct outcome { uint64_t accepted; uint8_t code; };

_Static_assert(sizeof(struct totals) == 96 && sizeof(struct window) == 56
               && sizeof(struct statement) == 48 && sizeof(struct outcome) == 16, "kernel layout");

struct outcome KERNEL(record_batch)(struct totals *, const struct bytes *, const struct words *,
    const struct words *, const struct words *, const struct words *, const struct words *,
    const struct words *, const struct bytes *);
#ifdef SECOND_KERNEL
#define SECOND(name) second_makoto_23niue_fee_reconciliation_14reconciliation_##name
struct outcome SECOND(record_batch)(struct totals *, const struct bytes *, const struct words *,
    const struct words *, const struct words *, const struct words *, const struct words *,
    const struct words *, const struct bytes *);
#endif
uint8_t KERNEL(record_one)(struct totals *, uint8_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint8_t);
uint8_t KERNEL(report_period)(struct statement *, struct wide, struct wide, struct wide);
uint8_t KERNEL(close_period)(struct totals, struct window *);
uint8_t KERNEL(lifetime_valid)(uint64_t, uint64_t, uint64_t);
uint8_t KERNEL(payment_window_ok)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint8_t KERNEL(maintenance_window_ok)(uint64_t, uint64_t, uint64_t, uint64_t);

static void need(int ok) { if (!ok) abort(); }

typedef struct outcome (*batch)(struct totals *, const struct bytes *, const struct words *,
    const struct words *, const struct words *, const struct words *, const struct words *,
    const struct words *, const struct bytes *);

static uint64_t record(batch kernel, uint64_t *totals, size_t words, uint64_t *accepted, size_t one,
                       const uint8_t *kind, size_t nk, const uint64_t *s, size_t ns,
                       const uint64_t *c, size_t nc, const uint64_t *w, size_t nw,
                       const uint64_t *n, size_t nn, const uint64_t *ac, size_t nac,
                       const uint64_t *af, size_t naf, const uint8_t *f, size_t nf) {
    struct totals t;
    need(words == 12 && one == 1);
    memcpy(&t, totals, sizeof t);
    struct bytes ck = {(uint8_t *)kind, nk}, cf = {(uint8_t *)f, nf};
    struct words cs = {(uint64_t *)s, ns}, cc = {(uint64_t *)c, nc}, cw = {(uint64_t *)w, nw},
        cn = {(uint64_t *)n, nn}, ca = {(uint64_t *)ac, nac}, cg = {(uint64_t *)af, naf};
    struct outcome out = kernel(&t, &ck, &cs, &cc, &cw, &cn, &ca, &cg, &cf);
    memcpy(totals, &t, sizeof t);
    accepted[0] = out.accepted;
    return out.code;
}

uint64_t host_batch(uint64_t *totals, size_t words, uint64_t *accepted, size_t one,
                    const uint8_t *kind, size_t nk, const uint64_t *s, size_t ns,
                    const uint64_t *c, size_t nc, const uint64_t *w, size_t nw,
                    const uint64_t *n, size_t nn, const uint64_t *ac, size_t nac,
                    const uint64_t *af, size_t naf, const uint8_t *f, size_t nf) {
    return record(KERNEL(record_batch), totals, words, accepted, one, kind, nk, s, ns, c, nc, w, nw, n, nn,
                  ac, nac, af, naf, f, nf);
}

uint64_t host_second(uint64_t *totals, size_t words, uint64_t *accepted, size_t one,
                     const uint8_t *kind, size_t nk, const uint64_t *s, size_t ns,
                     const uint64_t *c, size_t nc, const uint64_t *w, size_t nw,
                     const uint64_t *n, size_t nn, const uint64_t *ac, size_t nac,
                     const uint64_t *af, size_t naf, const uint8_t *f, size_t nf) {
#ifdef SECOND_KERNEL
    return record(SECOND(record_batch), totals, words, accepted, one, kind, nk, s, ns, c, nc, w, nw, n, nn,
                  ac, nac, af, naf, f, nf);
#else
    (void)totals; (void)words; (void)accepted; (void)one; (void)kind; (void)nk; (void)s; (void)ns;
    (void)c; (void)nc; (void)w; (void)nw; (void)n; (void)nn; (void)ac; (void)nac; (void)af;
    (void)naf; (void)f; (void)nf;
    abort();
#endif
}

uint64_t host_one(uint64_t *totals, size_t words, uint8_t k, uint64_t s, uint64_t c, uint64_t w,
                  uint64_t n, uint64_t ac, uint64_t af, uint8_t f) {
    struct totals t;
    need(words == 12);
    memcpy(&t, totals, sizeof t);
    uint8_t code = KERNEL(record_one)(&t, k, s, c, w, n, ac, af, f);
    memcpy(totals, &t, sizeof t);
    return code;
}

uint64_t host_report(uint64_t *statement, size_t words, const uint64_t *amounts, size_t six) {
    struct statement r;
    need(words == 6 && six == 6);
    memcpy(&r, statement, sizeof r);
    struct wide maintenance = {amounts[0], amounts[1]}, payment = {amounts[2], amounts[3]},
        waived = {amounts[4], amounts[5]};
    uint8_t code = KERNEL(report_period)(&r, maintenance, payment, waived);
    memcpy(statement, &r, sizeof r);
    return code;
}

uint64_t host_close(const uint64_t *period, size_t words, uint64_t *window, size_t seven) {
    struct totals t;
    struct window v;
    need(words == 12 && seven == 7);
    memcpy(&t, period, sizeof t);
    memcpy(&v, window, sizeof v);
    uint8_t ok = KERNEL(close_period)(t, &v);
    memcpy(window, &v, sizeof v);
    return ok;
}

uint64_t host_lifetime(uint64_t expires, uint64_t block, uint64_t ttl) {
    return KERNEL(lifetime_valid)(expires, block, ttl);
}

uint64_t host_payment_window(uint64_t start, uint64_t end, uint64_t block, uint64_t expires,
                             uint64_t ttl) {
    return KERNEL(payment_window_ok)(start, end, block, expires, ttl);
}

uint64_t host_maintenance_window(uint64_t start, uint64_t end, uint64_t block, uint64_t effective) {
    return KERNEL(maintenance_window_ok)(start, end, block, effective);
}

uint64_t host_time(uint64_t cpu) {
    struct timespec t;
    need(clock_gettime(cpu ? CLOCK_THREAD_CPUTIME_ID : CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

#ifdef OBSERVE_ALLOCATIONS
/* One watched call makes at most eight requests and releases each block once.
 * Any other traffic stops the program. */
static struct { uint64_t size; void *live; } slot[8];
static uint64_t requests, freed, refused;
static int watching;

static void *request(size_t size) {
    need(requests < 8 && freed == 0 && size != 0);
    slot[requests].size = size;
    slot[requests].live = NULL;
    if (++requests == refused) return NULL;
    void *p = malloc(size);
    need(p != NULL); /* Distinguish a host failure from the injected one. */
    slot[requests - 1].live = p;
    return p;
}

void *host_malloc(size_t size) { return watching ? request(size) : malloc(size); }

void *host_calloc(size_t count, size_t size) { need(!watching); return calloc(count, size); }

void *host_realloc(void *p, size_t size) {
    if (!watching) return realloc(p, size);
    need(p == NULL);
    return request(size);
}

void host_free(void *p) {
    if (watching && p) {
        size_t i = 0;
        while (i < requests && slot[i].live != p) i++;
        need(i < requests);
        slot[i].live = NULL;
        freed++;
    }
    free(p);
}

uint64_t host_watch(uint64_t refuse) {
    need(!watching);
    memset(slot, 0, sizeof slot);
    requests = freed = 0;
    refused = refuse;
    watching = 1;
    return 0;
}

uint64_t host_unwatch(void) {
    need(watching);
    watching = 0;
    for (size_t i = 0; i < 8; i++) need(slot[i].live == NULL);
    return requests;
}

uint64_t host_request(uint64_t index) { need(index < requests); return slot[index].size; }

uint64_t host_releases(void) { return freed; }
#else
uint64_t host_watch(uint64_t refuse) { (void)refuse; abort(); }
uint64_t host_unwatch(void) { abort(); }
uint64_t host_request(uint64_t index) { (void)index; abort(); }
uint64_t host_releases(void) { abort(); }
#endif
