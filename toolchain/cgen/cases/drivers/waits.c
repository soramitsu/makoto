/* A suite with the clock of cases/waits.json. Only the rest of a delay belongs to
 * the clock of the runtime, and an expired wait advances the clock of the world. */
static uint64_t observed;
static int64_t status;
int64_t mk_os_steady_ms(void) { return 5000; }
int64_t mk_rt_park(uint64_t deadline) { observed = deadline; return status; }
int64_t mk_os_sleep_until(uint64_t deadline) { observed = deadline; return status; }
int64_t mk_os_sleep_ms(uint32_t ms) { observed = ms; return status; }
void mk_rt_main(int argc, char **argv, void (*entry)(void *), void *arg, uint32_t workers, uint32_t stack) {
    (void)argc; (void)argv; (void)entry; (void)arg; (void)workers; (void)stack;
}
void mk_rt_main_single(int argc, char **argv, void (*entry)(void *), void *arg, uint32_t workers, uint32_t stack) {
    mk_rt_main(argc, argv, entry, arg, workers, stack);
}
void mk_rt_set_max_handles(uint32_t n) { (void)n; }
int main(void) {
    if (mk_test_os_steady_ms() != 1000) return 1;
    if (mk_test_os_sleep_until(1100) || observed != 5100) return 2;
    if (mk_test_os_sleep_until(1100) || observed != 0) return 3;
    if (mk_test_os_steady_ms() != 5 || mk_test_os_sleep_ms(20)) return 4;
    if (mk_test_rt_park(UINT64_MAX) || observed != UINT64_MAX) return 5;
    if (mk_test_rt_park(1200) || observed != 5080) return 6;
    status = -1;
    if (!mk_test_os_sleep_until(1500) || !mk_test_os_sleep_ms(100)) return 7;
    status = -mk_world_etimedout;
    if (!mk_test_rt_park(1200) || observed != 5080) return 8;
    if (!mk_test_rt_park(1200) || observed != 0) return 9;
    if (mk_test_os_steady_ns() != 1500000000 || mk_test_os_steady_ns() != -34) return 10;
    return 0;
}
