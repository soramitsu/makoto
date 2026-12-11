/* Context switch for the Makoto task runtime on arm64 (AAPCS64; Apple's arm64 variant).
 *
 * void mk_rt_switch(void **save_sp, void *next_sp)
 *   Saves the callee-saved registers of the procedure call standard on the current stack,
 *   stores the stack pointer in *save_sp, switches to next_sp, restores the registers
 *   saved there and returns into the context that saved them.
 *
 * Saved: x19-x28, x29 (frame pointer), x30 (link register), and the low 64 bits of
 * v8-v15 (d8-d15), which are all the callee-saved general and SIMD registers of AAPCS64.
 * The frame is 160 bytes, so sp stays 16-byte aligned.
 * Not saved: x0-x17 and v0-v7, v16-v31 (caller-saved: the C caller of mk_rt_switch has
 * already given them up); x18, the platform register, which Apple reserves and Linux
 * treats as caller-saved, and which this code never touches; FPCR and FPSR, which no code
 * in a Makoto program changes (Makoto has no floating point and the runtime sets no
 * floating-point mode), so every context sees the same values; NZCV (caller-saved).
 *
 * void mk_rt_task_start(void)
 *   The first return address of a new task (rt_sched.c, initial_frame): x19 holds the
 *   task. Calls mk_rt_task_main(task), which never returns; x29 = 0 ends frame chains. */

#if defined(__APPLE__)
#define SYM(name) _##name
#else
#define SYM(name) name
#endif

    .text

#if defined(__APPLE__)
    .globl  _mk_rt_switch
    .p2align 2
_mk_rt_switch:
#else
    .globl  mk_rt_switch
    .type   mk_rt_switch, %function
    .p2align 2
mk_rt_switch:
#endif
    sub     sp, sp, #160
    stp     x19, x20, [sp, #0]
    stp     x21, x22, [sp, #16]
    stp     x23, x24, [sp, #32]
    stp     x25, x26, [sp, #48]
    stp     x27, x28, [sp, #64]
    stp     x29, x30, [sp, #80]
    stp     d8, d9, [sp, #96]
    stp     d10, d11, [sp, #112]
    stp     d12, d13, [sp, #128]
    stp     d14, d15, [sp, #144]
    mov     x9, sp
    str     x9, [x0]
    mov     sp, x1
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x24, [sp, #32]
    ldp     x25, x26, [sp, #48]
    ldp     x27, x28, [sp, #64]
    ldp     x29, x30, [sp, #80]
    ldp     d8, d9, [sp, #96]
    ldp     d10, d11, [sp, #112]
    ldp     d12, d13, [sp, #128]
    ldp     d14, d15, [sp, #144]
    add     sp, sp, #160
    ret
#if !defined(__APPLE__)
    .size   mk_rt_switch, . - mk_rt_switch
#endif

#if defined(__APPLE__)
    .globl  _mk_rt_task_start
    .p2align 2
_mk_rt_task_start:
#else
    .globl  mk_rt_task_start
    .type   mk_rt_task_start, %function
    .p2align 2
mk_rt_task_start:
#endif
    mov     x0, x19
    bl      SYM(mk_rt_task_main)
    brk     #1
#if !defined(__APPLE__)
    .size   mk_rt_task_start, . - mk_rt_task_start
#endif

#if defined(__linux__)
    .section .note.GNU-stack, "", %progbits
#endif
