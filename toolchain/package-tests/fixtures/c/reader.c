/* The host and the library read from one stream. */
#include "reader.h"
#include <stdio.h>
#define next_byte makoto_5input_4code_next_byte
int main(void) {
    static char buffer[37];
    if (setvbuf(stdin, buffer, _IOFBF, sizeof buffer)) return 1;
    for (unsigned i = 0; i < 131089; ++i) {
        unsigned expected = (i * 151 + (i >> 8)) & 255;
        // The host and two successive calls into the library share one FILE position.
        int actual = i % 3 == 0 ? fgetc(stdin) : (int)next_byte();
        if (actual != (int)expected) return 2;
    }
    if (next_byte() != 256 || fgetc(stdin) != EOF || !feof(stdin)) return 3;
    if (next_byte() != 256 || ferror(stdin)) return 4;
    // Pushing a byte back clears EOF. A subsequent host seek restores normal reading.
    if (ungetc(255, stdin) != 255 || next_byte() != 255) return 5;
    if (fseek(stdin, 1, SEEK_SET) || next_byte() != 151) return 6;
    return 0;
}
