#include <stdint.h>
enum { ENOTDIR = 20, ELOOP = 40 };
extern int64_t mk_os_steady_ms(void);
extern int64_t mk_os_open(const uint8_t *, uint64_t, uint64_t, uint8_t);
extern int64_t mk_os_close(int64_t);
static int64_t directory(const char *path) {
    uint64_t n = 0;
    while (path[n]) ++n;
    return mk_os_open((const uint8_t *)path, n, n, 7);
}
int main(int argc, char **argv) {
    if (argc != 4 || mk_os_steady_ms() < 0) return 1;
    int64_t handle = directory(argv[1]);
    if (handle < 1 || mk_os_close(handle)) return 2;
    if (directory(argv[2]) != -ELOOP) return 3;
    if (directory(argv[3]) != -ENOTDIR) return 4;
    return 0;
}
