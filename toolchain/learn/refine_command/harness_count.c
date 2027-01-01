
#undef main
#undef malloc
#undef calloc
#undef realloc
#undef fwrite

int main(void) {
    alarm(30);
    for (int side = 0; side < 2; ++side) {
        for (size_t i = 0; i < LEARN_ROWS; ++i) {
#ifdef LEARN_RESET
            LEARN_RESET();
#endif
            learn_allocations = learn_requested = learn_writes = learn_written = 0;
            learn_results[i] = side ? LEARN_CANDIDATE(i) : LEARN_TEACHER(i);
            if (!learn_equal(learn_results[i], learn_expected[side][i]) ||
                !LEARN_STATE_EQUAL(i)) return 3;
            printf("%llu %llu %llu %llu\n", (unsigned long long)learn_allocations,
                   (unsigned long long)learn_requested, (unsigned long long)learn_writes,
                   (unsigned long long)learn_written);
        }
        LEARN_RELEASE();
    }
    return 0;
}
