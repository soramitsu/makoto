/* Context switch for the Makoto task runtime on x86-64 (System V AMD64 ABI).
 *
 * void mk_rt_switch(void **save_sp, void *next_sp)      rdi = save_sp, rsi = next_sp
 *   Saves the callee-saved registers on the current stack, stores the stack pointer in
 *   *save_sp, switches to next_sp, restores the registers saved there and returns into
 *   the context that saved them.
 *
 * Saved: rbx, rbp, r12-r15, the MXCSR control and status register and the x87 control
 * word: the callee-saved state of the System V ABI (§3.2.1, "callee-saved"; the control
 * bits of MXCSR and the x87 control word are preserved across calls). The frame is
 * 56 bytes above the return address.
 * Not saved: rax, rcx, rdx, rsi, rdi, r8-r11, xmm0-xmm15, the x87 stack and RFLAGS
 * (caller-saved; the direction flag is clear at every call as the ABI requires).
 *
 * void mk_rt_task_start(void)
 *   The first return address of a new task (rt_sched.c, initial_frame): rbx holds the
 *   task and rsp is 16-byte aligned, so the call below enters mk_rt_task_main with the
 *   alignment of a normal call. rbp = 0 ends frame chains. */

#if defined(__APPLE__)
#define SYM(name) _##name
#else
#define SYM(name) name
#endif

    .text

#if defined(__APPLE__)
    .globl  _mk_rt_switch
    .p2align 4
_mk_rt_switch:
#else
    .globl  mk_rt_switch
    .type   mk_rt_switch, @function
    .p2align 4
mk_rt_switch:
#endif
    pushq   %rbp
    pushq   %rbx
    pushq   %r12
    pushq   %r13
    pushq   %r14
    pushq   %r15
    subq    $8, %rsp
    stmxcsr (%rsp)
    fnstcw  4(%rsp)
    movq    %rsp, (%rdi)
    movq    %rsi, %rsp
    ldmxcsr (%rsp)
    fldcw   4(%rsp)
    addq    $8, %rsp
    popq    %r15
    popq    %r14
    popq    %r13
    popq    %r12
    popq    %rbx
    popq    %rbp
    ret
#if !defined(__APPLE__)
    .size   mk_rt_switch, . - mk_rt_switch
#endif

#if defined(__APPLE__)
    .globl  _mk_rt_task_start
    .p2align 4
_mk_rt_task_start:
#else
    .globl  mk_rt_task_start
    .type   mk_rt_task_start, @function
    .p2align 4
mk_rt_task_start:
#endif
    movq    %rbx, %rdi
    call    SYM(mk_rt_task_main)
    ud2
#if !defined(__APPLE__)
    .size   mk_rt_task_start, . - mk_rt_task_start
#endif

#if defined(__linux__)
    .section .note.GNU-stack, "", @progbits
#endif
