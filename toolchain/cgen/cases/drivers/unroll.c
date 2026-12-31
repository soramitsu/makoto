/* An unroll request that the compiler cannot meet must not become an error. */
int main(void) {
    volatile uint64_t n = 9;
    uint64_t want = 0;
    for (uint64_t i = 0; i < n; ++i) want = want * 3 + i;
    return COUNT(n) != want;
}
