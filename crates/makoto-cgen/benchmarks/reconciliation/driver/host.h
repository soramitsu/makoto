/* Calls that need the kernel's C interface or an operating system clock.
 * build.sh gives every slice argument as a pointer and a length. */
#ifndef RECONCILIATION_HOST_H
#define RECONCILIATION_HOST_H
#include <stddef.h>
#include <stdint.h>

uint64_t host_batch(uint64_t *totals, size_t words, uint64_t *accepted, size_t one,
                    const uint8_t *kind, size_t nk, const uint64_t *s, size_t ns,
                    const uint64_t *c, size_t nc, const uint64_t *w, size_t nw,
                    const uint64_t *n, size_t nn, const uint64_t *ac, size_t nac,
                    const uint64_t *af, size_t naf, const uint8_t *f, size_t nf);
uint64_t host_second(uint64_t *totals, size_t words, uint64_t *accepted, size_t one,
                     const uint8_t *kind, size_t nk, const uint64_t *s, size_t ns,
                     const uint64_t *c, size_t nc, const uint64_t *w, size_t nw,
                     const uint64_t *n, size_t nn, const uint64_t *ac, size_t nac,
                     const uint64_t *af, size_t naf, const uint8_t *f, size_t nf);
uint64_t host_one(uint64_t *totals, size_t words, uint8_t k, uint64_t s, uint64_t c, uint64_t w,
                  uint64_t n, uint64_t ac, uint64_t af, uint8_t f);
uint64_t host_report(uint64_t *statement, size_t words, const uint64_t *amounts, size_t six);
uint64_t host_close(const uint64_t *period, size_t words, uint64_t *window, size_t seven);
uint64_t host_lifetime(uint64_t expires, uint64_t block, uint64_t ttl);
uint64_t host_payment_window(uint64_t start, uint64_t end, uint64_t block, uint64_t expires,
                             uint64_t ttl);
uint64_t host_maintenance_window(uint64_t start, uint64_t end, uint64_t block, uint64_t effective);
uint64_t host_time(uint64_t cpu);
uint64_t host_watch(uint64_t refuse);
uint64_t host_unwatch(void);
uint64_t host_request(uint64_t index, uint64_t word);
uint64_t host_released(void);
uint64_t host_events(const uint64_t *expected, size_t n, const uint64_t *events, size_t m);
uint64_t host_arm(const uint64_t *expected, size_t n);
uint64_t host_disarm(void);
uint64_t host_place(const uint8_t *data, size_t n);
uint64_t host_place_words(const uint64_t *data, size_t n);
uint64_t host_frame(const uint64_t *frame, size_t words, const uint64_t *registers, size_t ten,
                    uint64_t lo, uint64_t hi, uint64_t *trace, size_t count);

#ifdef OBSERVE
/* Every allocation of the driver goes through observer.c. A typed pointer
 * supplies its element alignment on both request and release. */
#include <stdlib.h>
void *host_malloc(size_t size);
void *host_calloc(size_t count, size_t size);
void *host_realloc(void *p, size_t size, size_t align);
void host_free(void *p, size_t align);
#define malloc(n) host_malloc(n)
#define calloc(n, m) host_calloc(n, m)
#define realloc(p, n) host_realloc(p, n, _Alignof(__typeof__(*(p))))
#define free(p) host_free(p, _Alignof(__typeof__(*(p))))
#endif
#endif
