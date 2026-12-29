/* Checked suites only. The interpreter has already run every case. A
 * native over-read is a disagreement and must never fall back to the OS.
 * Atomic reservation avoids a data race even if tasks use a shared stream.
 * Scheduling itself is native and may differ from the interpreter. */
static uint64_t mk_world_take(_Atomic uint64_t *cursor, uint64_t n, uint64_t len) {
    uint64_t start = (*cursor += n) - n;
    if (start > len || n > len - start) exit(EXIT_FAILURE);
    return start;
}

/* Like the interpreter, advance the shared scheduler clock on a reading or
 * an expired wait. A cancellation or a park permit never consumes time. */
static _Atomic uint64_t mk_world_now;

static void mk_world_advance(uint64_t instant) {
    uint64_t prev = mk_world_now;
    while (prev < instant && !MK_ATOMIC_CAS(&mk_world_now, &prev, instant)) {}
}

int64_t mk_test_os_steady_ms(void) {
    static _Atomic uint64_t pos;
    uint64_t count = sizeof mk_world_steady / sizeof *mk_world_steady - 1;
    int64_t tick = mk_world_steady[mk_world_take(&pos, 1, count)];
    mk_world_advance((uint64_t)tick);
    return tick;
}

int64_t mk_test_os_steady_ns(void) {
    int64_t tick = mk_test_os_steady_ms();
    return tick > INT64_MAX / 1000000 ? -34 : tick * 1000000;
}

/* Keep actual scheduling, cancellation and permits on the native runtime.
 * Only the remaining delay belongs in its clock domain. */
extern int64_t mk_os_steady_ms(void);
extern int64_t mk_rt_park(uint64_t);
extern int64_t mk_os_sleep_until(uint64_t);
extern int64_t mk_os_sleep_ms(uint32_t);

static uint64_t mk_world_deadline(uint64_t deadline) {
    uint64_t elapsed = mk_world_now;
    if (deadline == UINT64_MAX) return deadline;
    if (deadline <= elapsed) return 0;
    uint64_t remaining = deadline - elapsed;
    int64_t tick = mk_os_steady_ms();
    if (tick < 0) exit(EXIT_FAILURE);
    uint64_t now = (uint64_t)tick;
    return remaining >= UINT64_MAX - now ? UINT64_MAX - 1 : now + remaining;
}

int64_t mk_test_os_sleep_until(uint64_t deadline) {
    int64_t result = mk_os_sleep_until(mk_world_deadline(deadline));
    if (!result) mk_world_advance(deadline);
    return result;
}

int64_t mk_test_os_sleep_ms(uint32_t ms) {
    uint64_t start = mk_world_now;
    int64_t result = mk_os_sleep_ms(ms);
    if (!result) mk_world_advance(ms > UINT64_MAX - start ? UINT64_MAX : start + ms);
    return result;
}

int64_t mk_test_rt_park(uint64_t deadline) {
    int64_t result = mk_rt_park(mk_world_deadline(deadline));
    if (result == -mk_world_etimedout) mk_world_advance(deadline);
    return result;
}

int64_t mk_test_os_unix_ms(void) {
    static _Atomic uint64_t pos;
    uint64_t count = sizeof mk_world_unix / sizeof *mk_world_unix - 1;
    return mk_world_unix[mk_world_take(&pos, 1, count)];
}

int64_t mk_test_os_unix_seconds(void) {
    return mk_test_os_unix_ms() / 1000;
}

int64_t mk_test_os_random(uint8_t *out, uint64_t cap, uint64_t n) {
    static _Atomic uint64_t pos;
    if (n > cap) return -22;
    uint64_t start = mk_world_take(&pos, n, sizeof mk_world_random - 1);
    if (n) memcpy(out, mk_world_random + start, n);
    return 0;
}

int64_t mk_test_os_arg(uint64_t index, uint8_t *out, uint64_t cap) {
    if (index >= sizeof mk_world_args / sizeof *mk_world_args - 1) return -2;
    mk_world_bytes arg = mk_world_args[index];
    if (arg.len > cap) return -mk_world_enobufs;
    if (arg.len) memcpy(out, arg.ptr, arg.len);
    return (int64_t)arg.len;
}

/* Keep generated suites within the same external symbol set as other
 * checked programs. Environment data is counted and can contain NUL. */
static int mk_world_invalid(const uint8_t *name, uint64_t len) {
    if (!len) return 1;
    for (uint64_t i = 0; i < len; ++i) {
        if (!name[i] || name[i] == '=') return 1;
    }
    return 0;
}

int64_t mk_test_os_env_get(const uint8_t *name, uint64_t len, uint8_t *out, uint64_t cap) {
    if (mk_world_invalid(name, len)) return -22;
    for (const mk_world_bytes *p = mk_world_env; p->ptr; p += 2) {
        if (len != p->len) continue;
        uint64_t i = 0;
        while (i < len && name[i] == p->ptr[i]) ++i;
        if (i != len) continue;
        uint64_t n = p[1].len < cap ? p[1].len : cap;
        if (n) memcpy(out, p[1].ptr, n);
        return (int64_t)p[1].len;
    }
    return -2;
}

int64_t mk_test_vec_env_copy(uint8_t *data, uint64_t cap, uint64_t *len) {
    uint64_t n = 0;
    for (const mk_world_bytes *p = mk_world_env; p->ptr; p += 2) {
        if (mk_world_invalid(p->ptr, p->len)) return -22;
        for (uint64_t i = 0; i < p[1].len; ++i) {
            if (!p[1].ptr[i]) return -22;
        }
        n += p->len + p[1].len + 2;
    }
    if (n <= cap) {
        for (const mk_world_bytes *p = mk_world_env; p->ptr; p += 2) {
            memcpy(data, p->ptr, p->len);
            data += p->len;
            *data++ = '=';
            memcpy(data, p[1].ptr, p[1].len);
            data += p[1].len;
            *data++ = 0;
        }
        *len = n;
    }
    return (int64_t)n;
}
