
#include <stdio.h>
#include "tls.h"

int main(void) {
    const enum mk_tls_mode modes[] = {MK_TLS_CONNECT, MK_TLS_VERIFIED, MK_TLS_CLIENT, MK_TLS_SERVER};
    for (unsigned m = 0; m < 4; ++m)
        for (unsigned i = 0; i < 64; ++i)
            putchar('0' + mk_tls_admit(modes[m], i >> 5, (i >> 4) & 1, (i >> 3) & 1,
                                       (i >> 2) & 1, (i >> 1) & 1, i & 1));
    return 0;
}
