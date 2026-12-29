#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
static const uint64_t table = 0x1000;
static void require_ok(bool ok, const char *msg) {
    if (!ok) { fprintf(stderr, "%s\n", msg); exit(1); }
}
#include "vector_trace.h"
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t inputs[][2] = {{0x2000,8},{0x3000,96},{0x4000,8},{0x5000,192},{0x6000,4}};
    trace_begin(inputs, 5, 0);
    trace_instruction(0x6000);
    trace_access(strtoull(argv[1], NULL, 16), argv[2][0]=='w');
    trace_finish();
    return 0;
}
