
#define main adapter_main
#include "vector_sail.c"
#undef main
#include <limits.h>
#include "sail_heap.h"
extern void sail_heap_free(void *);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    sail_heap_install();
    boot();
    mpz_ptr x = *z_Z.data[0].bits, y = *z_Z.data[1].bits;
    mpz_set_ui(x, 1);
    mpz_set_ui(y, 2);
    sail_heap_open();
    switch (argv[1][0]) {
    case '0': break;
    case '1': mpz_realloc2(x, 4096); break;
    case '2': z_Z.data[1].bits = z_Z.data[0].bits; break;
    case '3': ++z_Z.len; break;
    case '4': x->_mp_size = INT_MIN; break;
    case '5': ++x->_mp_alloc; break;
    case '6': *y = *x; break;
    case '7': sail_heap_index(z_Z.data, z_Z.len, sizeof(lbits), z_Z.len); break;
    case '8': sail_heap_bits(z_Z.data, 0); break;
    case '9': sail_heap_free(z_Z.data[0].bits); z_Z.data[0].bits = NULL; break;
    case 'a': z_Z.data = NULL; break;
    case 'b': sail_heap_index(z_Z.data, SIZE_MAX, sizeof(lbits), 0); break;
    case 'c': sail_heap_bits(&z_Z, 0); break;
    case 'd': sail_heap_free(&z_Z); break;
    case 'e': sail_heap_stack(&z_Z); break;
    default: return 2;
    }
    sail_heap_step();
    sail_heap_close();
    return 0;
}
