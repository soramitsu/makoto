/* POSIX operations for the proof launcher. Makoto's file APIs do not
 * expose a working directory descriptor or a child process timer.
 * The child performs all file reads, bounds checks and proof decisions. */
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int number(const char *s) {
    char *end;
    errno = 0;
    long n = strtol(s, &end, 10);
    if (errno || *end || end == s || n < 0 || n > INT_MAX) exit(2);
    return (int)n;
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    if (!strcmp(argv[1], "--seconds")) {
        int seconds = number(argv[2]);
        if (!seconds) return 2;
        alarm((unsigned)seconds);
    } else {
        int fd;
        if (!strcmp(argv[1], "--directory")) {
            size_t n = strlen(argv[2]);
            while (n > 1 && argv[2][n-1] == '/') argv[2][--n] = 0;
            fd = open(argv[2], O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_NONBLOCK);
        } else if (!strcmp(argv[1], "--fd")) {
            fd = number(argv[2]);
        } else return 2;
        if (argv[3][0] != '/' || fd < 0 || fchdir(fd) || close(fd)) {
            fputs("invalid proof directory\n", stderr);
            return 1;
        }
    }
    execv(argv[3], argv+3);
    perror(argv[3]);
    return 1;
}
