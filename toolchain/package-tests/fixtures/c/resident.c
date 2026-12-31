/* Whether the largest resident set of the program stays below 32 MiB. */
#include <stdio.h>
#include <sys/resource.h>
int main(void) {
    int status = package_main();
    struct rusage usage;
    getrusage(RUSAGE_SELF, &usage);
#if defined(__APPLE__)
    long kib = usage.ru_maxrss / 1024;
#else
    long kib = usage.ru_maxrss;
#endif
    if (kib < 32 * 1024) return status;
    fprintf(stderr, "%ld KiB\n", kib);
    return 1;
}
