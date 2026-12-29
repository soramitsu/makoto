/* The C ABI of the Makoto host runtime: plan §1.7, Kotowari 05 §11.6, host contracts
 * 04 §9.12. Generated code declares the entry points it calls with exactly these types;
 * the runtime's units include this header, so each definition is checked against it.
 *
 * Slices cross as (pointer, length of the lent slice) and, where the operation takes a
 * used prefix or a window, the further counts follow (start, n). Every host operation
 * returns int64_t: a negative error code in [-4095, -1], or a value in its success range.
 * No host operation has a precondition (H1): invalid arguments return a negative code
 * and nothing is written. A lent buffer is written only inside its window (H3). */
#ifndef MK_RT_ABI_H
#define MK_RT_ABI_H

#include <stdint.h>

/* --- Process ---------------------------------------------------------------------------
 * Run `entry(ret)` and return when it returns. `entry` writes its result to `ret`.
 * `task_stack_kib == 0` means the program has no `thread` capability: no worker thread or
 * task stack exists, `entry` runs on the calling thread, and blocking calls block that
 * thread; `workers` must then be 0. Otherwise `task_stack_kib` is 64..=8192, `workers` is
 * 0 (online CPUs) or 1..=1024, and `entry` runs as the first task on worker 0, which is
 * the calling thread. Tasks still running when `entry` returns are abandoned: the caller
 * exits the process. */
void mk_rt_main(int argc, char **argv, void (*entry)(void *), void *ret,
                uint32_t workers, uint32_t task_stack_kib);
/* A host program without a thread effect validates the same manifest settings
 * but runs its entry on the calling thread. No worker or task stack is created. */
void mk_rt_main_single(int argc, char **argv, void (*entry)(void *), void *ret,
                       uint32_t workers, uint32_t task_stack_kib);
/* `[runtime] max_handles` (128..=16777216; 65,536 when never called): the bound on open
 * host handles. An addition to plan §1.7, which has no parameter for it: called, if at
 * all, before mk_rt_main or mk_os_init. Out of range or later is a fatal caller error. */
void mk_rt_set_max_handles(uint32_t max_handles);

/* --- Heap (D-173). `align` is a power of two no larger than 4096; anything else is a
 * fatal caller error. A size of zero allocates one byte. */
void *mk_heap_alloc(uint64_t size, uint64_t align);                       /* NULL on failure */
/* NULL on failure, leaving `p` allocated and unchanged. `p == NULL` allocates. */
void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align);
void mk_heap_free(void *p, uint64_t size, uint64_t align);               /* NULL: no effect */

/* --- Tasks (D-186). A task handle is never 0 and equals the task's id. The runtime never
 * frees `block`: the spawned entry consumes it, and on failure (0) the caller still owns
 * it. `ret_size` bytes of result are kept until join or detach. Operations on an invalid
 * handle (never spawned, already joined or detached) are fatal caller errors. */
uint64_t mk_rt_spawn(void (*entry)(void *block, void *ret), void *block, uint64_t ret_size);
void mk_rt_join(uint64_t task, void *ret_out);            /* not cancellable */
void mk_rt_detach(uint64_t task, void (*drop_ret)(void *)); /* drop_ret may be NULL */
void mk_rt_cancel(uint64_t task);   /* sticky: every later blocking call returns -ECANCELED */
void mk_rt_yield(void);
int64_t mk_rt_park(uint64_t deadline_ms);  /* 0 unparked, -ETIMEDOUT, -ECANCELED */
void mk_rt_unpark(uint64_t task_id);       /* keeps one permit; unknown ids are ignored */
uint64_t mk_rt_current(void);
uint64_t mk_rt_task_id(uint64_t task);
uint32_t mk_rt_workers(void);

/* --- Locks (D-188). Zero-initialised is unlocked. A lock body never blocks, so the task
 * that locks is the one that unlocks, on the same thread. */
typedef struct { uint32_t word; } mk_lock;
void mk_rt_lock(mk_lock *l);
void mk_rt_unlock(mk_lock *l);

/* --- Console (io, D-196): 0, or -EIO when the stream refused bytes. */
int64_t mk_print_bytes(const uint8_t *b, uint64_t len);
int64_t mk_eprint_bytes(const uint8_t *b, uint64_t len);

/* --- env */
int64_t mk_os_arg(uint64_t i, uint8_t *out, uint64_t cap);
int64_t mk_vec_env_copy(uint8_t *data, uint64_t cap, uint64_t *len);
int64_t mk_os_env_get(const uint8_t *name, uint64_t name_len, uint8_t *out, uint64_t cap);
/* 0 after RLIMIT_CORE is 0/0 and the process is not dumpable, both read back (Linux);
 * -ENOTSUP with no change elsewhere (D-206). */
int64_t mk_os_harden_process(void);
/* The next stop signal received (2, 3 or 15), at most `ms` later; 0 polls (D-215). */
int64_t mk_os_signal_wait(uint32_t ms);

/* --- fs */
int64_t mk_os_open(const uint8_t *path, uint64_t cap, uint64_t n, uint8_t mode);
int64_t mk_os_read(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n);
int64_t mk_os_read_at(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n,
                      uint64_t position);
int64_t mk_os_write(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start, uint64_t n);
int64_t mk_os_sync(int64_t h);
int64_t mk_os_close(int64_t h);
int64_t mk_os_tempfile(void);
int64_t mk_os_mkdir(const uint8_t *path, uint64_t cap, uint64_t n);
int64_t mk_os_link(const uint8_t *src, uint64_t sc, uint64_t sn, const uint8_t *dst, uint64_t dc,
                   uint64_t dn);
int64_t mk_os_unlink(const uint8_t *path, uint64_t cap, uint64_t n);
int64_t mk_os_dir_next(int64_t h, uint8_t *out, uint64_t cap);
int64_t mk_os_file_snapshot(int64_t h, uint8_t *out, uint64_t cap);
/* 64 after writing out[0, 64) for a file, directory or lock handle (D-206). */
int64_t mk_os_file_stat(int64_t h, uint8_t *out, uint64_t cap);
/* The same 64 bytes for a canonical absolute path with no link in any component (D-214). */
int64_t mk_os_path_stat(const uint8_t *path, uint64_t cap, uint64_t n, uint8_t *out, uint64_t out_cap);

/* --- time */
int64_t mk_os_steady_ms(void);
int64_t mk_os_steady_ns(void);
int64_t mk_os_unix_seconds(void);
int64_t mk_os_unix_ms(void);
int64_t mk_os_sleep_ms(uint32_t ms);
int64_t mk_os_sleep_until(uint64_t deadline_ms);

/* --- rand */
int64_t mk_os_random(uint8_t *out, uint64_t cap, uint64_t n);

/* --- net */
int64_t mk_os_connect(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port, uint32_t ms);
int64_t mk_os_listen(const uint8_t *host, uint64_t cap, uint64_t n, uint16_t port,
                     uint32_t backlog);
int64_t mk_os_local_port(int64_t h);
int64_t mk_os_accept(int64_t listener, uint64_t deadline_ms);
int64_t mk_os_recv(int64_t h, uint8_t *out, uint64_t cap, uint64_t start, uint64_t n,
                   uint64_t deadline_ms);
int64_t mk_os_send(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start, uint64_t n,
                   uint64_t deadline_ms);
int64_t mk_os_shutdown(int64_t h, uint8_t how);
int64_t mk_os_net_close(int64_t h);
int64_t mk_os_tcp_nodelay(int64_t h, uint8_t on);
/* A stream connected to the Unix socket at such a path (D-214). */
int64_t mk_os_unix_connect(const uint8_t *path, uint64_t cap, uint64_t n, uint32_t ms);
int64_t mk_os_tls_connect(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                          const uint8_t *alpn, uint64_t ac, uint64_t an);
int64_t mk_os_tls_verified(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                           const uint8_t *alpn, uint64_t ac, uint64_t an);
int64_t mk_os_tls_client(int64_t h, const uint8_t *host, uint64_t cap, uint64_t n,
                         const uint8_t *ca, uint64_t ca_len, const uint8_t *cert,
                         uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline_ms);
int64_t mk_os_tls_server(int64_t h, const uint8_t *ca, uint64_t ca_len,
                         const uint8_t *cert, uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline);
int64_t mk_os_tls_server_no_client_auth(int64_t h, const uint8_t *cert, uint64_t cert_len,
                                        const uint8_t *key, uint64_t key_len,
                                        const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline);
int64_t mk_os_tls_peer_der(int64_t h, uint8_t *out, uint64_t cap);
int64_t mk_os_tls_alpn(int64_t h, uint8_t *out, uint64_t cap);

/* --- crypto (host_crypto.c; no effect). Pure functions of their inputs (H4), except that
 * ML-DSA-65 verification promises only its range. */
int64_t mk_os_x25519_public(const uint8_t *sk, uint64_t sklen, uint8_t *out, uint64_t cap);
int64_t mk_os_x25519_shared(const uint8_t *sk, uint64_t sklen, const uint8_t *pk, uint64_t pklen,
                            uint8_t *out, uint64_t cap);
int64_t mk_os_mlkem768_public(const uint8_t *seed, uint64_t seedlen, uint8_t *out, uint64_t cap);
int64_t mk_os_mlkem768_decap(const uint8_t *seed, uint64_t seedlen, const uint8_t *ct,
                             uint64_t ctlen, uint8_t *out, uint64_t cap);
int64_t mk_os_mldsa65_verify(const uint8_t *pk, uint64_t pklen, const uint8_t *sig,
                             uint64_t siglen, const uint8_t *domain, uint64_t domainlen,
                             const uint8_t *msg, uint64_t capacity, uint64_t used);
int64_t mk_os_chacha_seal(const uint8_t *key, uint64_t keylen, const uint8_t *nonce,
                          uint64_t noncelen, const uint8_t *aad, uint64_t aadcap,
                          uint64_t aadlen, const uint8_t *data, uint64_t datacap, uint64_t used,
                          uint8_t *out, uint64_t cap);
int64_t mk_os_chacha_open(const uint8_t *key, uint64_t keylen, const uint8_t *nonce,
                          uint64_t noncelen, const uint8_t *aad, uint64_t aadcap,
                          uint64_t aadlen, const uint8_t *data, uint64_t datacap, uint64_t used,
                          uint8_t *out, uint64_t cap);
int64_t mk_os_argon2id(const uint8_t *pass, uint64_t passcap, uint64_t used, const uint8_t *salt,
                       uint64_t saltlen, uint32_t memory, uint32_t time, uint32_t lanes,
                       uint8_t *out, uint64_t cap);
int64_t mk_os_bls_sign(const uint8_t *sk, uint64_t sklen, const uint8_t *msg, uint64_t cap,
                       uint64_t used, const uint8_t *dst, uint64_t dstlen, const uint8_t *aug,
                       uint64_t auglen, uint8_t *out, uint64_t outcap);

#endif
