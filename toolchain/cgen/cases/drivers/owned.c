/* PROBE returns every allocation that it made. */
int main(void) {
    (void)PROBE();
    return mk_live_blocks != 0;
}
