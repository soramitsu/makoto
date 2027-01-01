// The functions between a native program and its C runtime, as in the
// section "Machine code" of CONTRACT.md.
#include <stdint.h>

// The program defines this one. It returns the exit status.
uint32_t mk_entry(void);

_Noreturn void mk_fault(uint32_t class, uint64_t position);
void mk_print_int(int64_t);
void mk_print_uint(uint64_t);
void mk_print_bool(uint64_t); // 0 or 1
void mk_println(void);
void mk_print_bytes(const uint8_t *, uint64_t);
void mk_eprint_bytes(const uint8_t *, uint64_t);
int64_t mk_read_byte(void); // the byte, or -1 at the end
