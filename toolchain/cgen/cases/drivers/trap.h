/* A checked unit whose faults come back to the driver. */
#include <setjmp.h>
static jmp_buf fault_exit;
static _Noreturn __attribute__((unused)) void mk_checked_fault(const char *message, size_t length, int status) {
    (void)message;
    (void)length;
    longjmp(fault_exit, status);
}
