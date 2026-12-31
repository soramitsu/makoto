#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
struct big { unsigned char data[65536]; };
struct big copy_big(struct big *source) { return *source; }
struct big zero_big(void) { return (struct big){0}; }
int main(void) {
    unsigned char b[5] = {1, 2, 3, 4, 5};
    if (memmove(b + 1, b, 4) != b + 1 || b[1] != 1 || b[4] != 4) return 1;
    if (memmove(b, b + 1, 4) != b || b[0] != 1 || b[3] != 4) return 2;
    if (memmove(b, b, 5) != b || b[1] != 2 || b[4] != 4) return 3;
    if (memmove(b, b + 1, 0) != b || b[0] != 1) return 4;
    if (memset(b, 258, 2) != b || b[0] != 2 || b[1] != 2 || b[2] != 3) return 5;
    memset(b, 0, 1);
    if (b[0] != 0 || b[1] != 2) return 6;
    struct big a = zero_big();
    a.data[0] = 0x4d;
    (void)fwrite(a.data, 1, 2, stdout);
    return 37;
}
