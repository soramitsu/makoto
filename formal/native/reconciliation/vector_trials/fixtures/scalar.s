// Synthetic AArch64 batch for the scalar transport check. This is a
// standalone integer loop, with a wrapper that publishes the packed
// ledger on every shape-valid return. The six edit sites exercise
// stores and return state. The linked product bodies remain pinned
// separately in adaptive_release/pins.json.
    .text
    .p2align 2
batch:
    mov x9, x1
    ldr x8, [x1, #8]
    tbz x8, #16, Lcheck
    mov w1, #7
    mov x0, #0
    ret
Lcheck:
    sub sp, sp, #112
    stp x0, x30, [sp, #96]
    mov x2, x0
    mov x0, sp
    bl Lfunc
    mov x8, x0
    ldp x0, x30, [sp, #96]
    cmp x1, #7
    b.eq Lunwind
    ldp x9, x10, [sp]
    stp x9, x10, [x0]
    ldp x9, x10, [sp, #16]
    stp x9, x10, [x0, #16]
    ldp x9, x10, [sp, #32]
    stp x9, x10, [x0, #32]
    ldp x9, x10, [sp, #48]
    stp x9, x10, [x0, #48]
    ldr x9, [sp, #64]
    str x9, [x0, #64]
    ldp x10, x14, [sp, #72]
    b Lend

// Compute counts and totals into the temporary ledger at SP.
Lfunc:
    ldr x8, [x1, #8]
    ldr x9, [x1, #24]
    cmp x9, x8
    b.ne LBB0_9
    ldr x9, [x1, #40]
    cmp x9, x8
    b.ne LBB0_9
    ldr x9, [x1, #56]
    cmp x9, x8
    b.ne LBB0_9
    ldr x9, [x1, #72]
    cmp x9, x8
    b.ne LBB0_9
    ldr x9, [x1, #88]
    cmp x9, x8
    b.ne LBB0_9
    ldr x9, [x1, #104]
    cmp x9, x8
    b.ne LBB0_9
    ldr x9, [x1, #120]
    cmp x9, x8
    b.ne LBB0_9
    ldr x10, [x2]
    str x10, [x0]
    ldr x11, [x2, #8]
    str x11, [x0, #8]
    ldr x12, [x2, #16]
    str x12, [x0, #16]
    ldr x13, [x2, #24]
    str x13, [x0, #24]
    ldr x14, [x2, #32]
    str x14, [x0, #32]
    ldr x15, [x2, #40]
    str x15, [x0, #40]
    ldr x16, [x2, #48]
    str x16, [x0, #48]
    ldr x17, [x2, #56]
    str x17, [x0, #56]
    ldr x3, [x2, #64]
    str x3, [x0, #64]
    ldr x4, [x2, #72]
    str x4, [x0, #72]
    ldr x5, [x2, #80]
    str x5, [x0, #80]
    ldr x2, [x2, #88]
    str x2, [x0, #88]
    ldr x8, [x1, #8]
    cbz x8, LBB0_32
    stp x22, x21, [sp, #-32]!
    stp x20, x19, [sp, #16]
    mov x6, #0
    b LBB0_13
LBB0_9:
    mov x8, #0
    mov w9, #7
LBB0_10:
    mov x0, x8
    mov x1, x9
    ret
LBB0_11:
    cmp x4, x19
    cinc x3, x3, lo
    cmp x2, x8
    add x17, x17, #1
    stp x17, x3, [x0, #56]
    cinc x5, x5, lo
    stp x4, x5, [x0, #72]
    str x2, [x0, #88]
LBB0_12:
    mov x9, #0
    add x6, x6, #1
    ldr x8, [x1, #8]
    cmp x6, x8
    b.hs LBB0_38
LBB0_13:
    ldr x8, [x1, #16]
    ldr x7, [x8, x6, lsl #3]
    ldr x8, [x1, #32]
    ldr x8, [x8, x6, lsl #3]
    ldr x9, [x1, #48]
    ldr x9, [x9, x6, lsl #3]
    add x19, x9, x8
    cmp x7, x8
    ccmp x7, x19, #0, hs
    b.ne LBB0_33
    ldr x19, [x1, #64]
    ldr x19, [x19, x6, lsl #3]
    ldr x20, [x1, #112]
    ldrb w20, [x20, x6]
    ldr x21, [x1]
    ldrb w21, [x21, x6]
    cmp w21, #1
    b.eq LBB0_25
    cbnz w21, LBB0_35
    and x20, x20, #0x7
    cmp x20, #4
    ccmp x19, #0, #0, eq
    b.ne LBB0_37
    cmn x10, #1
    b.eq LBB0_34
    adds x12, x12, x7
    b.lo LBB0_20
    cmn x11, #1
    b.eq LBB0_31
LBB0_20:
    add x14, x14, x8
    cmp x14, x8
    b.hs LBB0_22
    cmn x13, #1
    b.eq LBB0_31
LBB0_22:
    add x16, x16, x9
    cmp x16, x9
    b.hs LBB0_24
    cmn x15, #1
    b.eq LBB0_31
LBB0_24:
    cmp x12, x7
    cinc x11, x11, lo
    cmp x14, x8
    cinc x13, x13, lo
    add x10, x10, #1
    stp x10, x11, [x0]
    cmp x16, x9
    stp x12, x13, [x0, #16]
    cinc x15, x15, lo
    stp x14, x15, [x0, #32]
    str x16, [x0, #48]
    b LBB0_12
LBB0_25:
    ldr x7, [x1, #80]
    ldr x7, [x7, x6, lsl #3]
    ldr x21, [x1, #96]
    ldr x21, [x21, x6, lsl #3]
    and x20, x20, #0xf
    cmp x9, #0
    ccmp x20, #11, #0, eq
    ccmp x19, #0, #4, eq
    ccmp x19, x7, #0, ne
    ccmp x8, x21, #0, eq
    b.ne LBB0_36
    cmn x17, #1
    b.eq LBB0_34
    adds x4, x4, x19
    b.lo LBB0_29
    cmn x3, #1
    b.eq LBB0_31
LBB0_29:
    add x2, x2, x8
    cmp x2, x8
    b.hs LBB0_11
    cmn x5, #1
    b.ne LBB0_11
LBB0_31:
    mov x8, x6
    mov w9, #5
    b LBB0_38
LBB0_32:
    mov x9, #0
    b LBB0_10
LBB0_33:
    mov x8, x6
    mov w9, #1
    b LBB0_38
LBB0_34:
    mov x8, x6
    mov w9, #4
    b LBB0_38
LBB0_35:
    mov x8, x6
    mov w9, #6
    b LBB0_38
LBB0_36:
    mov x8, x6
    mov w9, #3
    b LBB0_38
LBB0_37:
    mov x8, x6
    mov w9, #2
LBB0_38:
    ldp x20, x19, [sp, #16]
    ldp x22, x21, [sp], #32
    b LBB0_10
    .long 3
    .org 3896

// Finish writing bytes 72..95 and restore the stack.
Lend:
    stp x10, x14, [x0, #72]
    ldr x9, [sp, #88]
    str x9, [x0, #88]
Lunwind:
    add sp, sp, #112
    .rept 9
    nop
    .endr
    mov x0, x8
    ret
