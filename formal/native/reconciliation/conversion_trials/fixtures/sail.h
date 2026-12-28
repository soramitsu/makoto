// Minimal declarations for exercising the conversion pair against GMP.
#include <stdint.h>
#include <gmp.h>
typedef int64_t mach_int;
typedef mpz_t sail_int;
#define CONVERT_OF(dst, src) convert_to_##dst
mach_int CONVERT_OF(mach_int, sail_int)(const sail_int op);
void CONVERT_OF(sail_int, mach_int)(sail_int *rop, const mach_int op);
