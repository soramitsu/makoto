// Finite transport fixture. At the observed frame boundaries, publish
// recorded prefixes. This tests observations and mutations, not arithmetic.
// Assemble twice with GROUPED=0 and GROUPED=1. See README.md.
.text
.org 0x3080
closure:
    .incbin "closure"
.org 0x3628
thunk:
    sub sp, sp, #32
    str x30, [sp,#16]
    ldr x9, [x0]
    str x9, [sp,#8]
    nop
    add x0, sp, #8
    bl closure
    ldr x30, [sp,#16]
    add sp, sp, #32
    ret
.org 0x1098c
bridge:
    .incbin "bridge"

// Determine the current range from its descriptor. The first scheduled
// amount, first maintenance flag and last kind identify the three errors.
.org 0x449d0
batch:
.if GROUPED
    sub sp,sp,#448
    stp x19,x30,[sp,#320]
    stp x22,x24,[sp,#336]
.else
    sub sp,sp,#544
.endif
    b frame
.org 0x449d0+35*4
frame:
    ldp x9,x10,[x1]
    mov x11,#0xbdc0
    movk x11,#0x01f0,lsl #16
    movk x11,#2,lsl #32
    sub x11,x9,x11
    mov x12,#65535
    udiv x11,x11,x12
    mov x13,#96
    adr x14,ledgers
    madd x14,x11,x13,x14
    mov x15,#0
    cbnz x11,maintenance
    ldr x12,[x2]
    ldr x12,[x12]
    cmn x12,#1
    b.eq ready
    mov x10,#0
    mov x15,#1
    sub x14,x14,#96
    b ready
maintenance:
    cmp x11,#1
    b.ne last
    ldr x12,[x1,#112]
    ldrb w12,[x12]
    cbnz w12,ready
    mov x10,#0
    mov x15,#2
    sub x14,x14,#96
    b ready
last:
    cmp x11,#15
    b.ne ready
    sub x12,x10,#1
    ldrb w12,[x9,x12]
    cmp w12,#2
    b.ne ready
    add x14,x14,#96
    sub x10,x10,#1
    mov x15,#6
ready:
.if GROUPED
    mov x19,x0
    mov x22,#0
    mov x24,#0
    add x17,x22,#256
    b group
.org 0x449d0+83*4
group:
    cmp x17,x10
    b.hi failed
    mov x22,x17
    lsl x24,x22,#3
    add x17,x22,#256
    ldr x11,[x1,#8]
    cmp x17,x11
    b.ls group
    b suffix
failed:
    cmp x15,#0
    b decision
.org 0x449d0+277*4
decision:
    b.ne suffix
    add x22,x22,#256
    b suffix
.org 0x449d0+368*4
suffix:
    ldr x3,[x1,#8]
    sub x3,x3,x22
    mov x5,x3
    mov x7,x3
    ldr x2,[x1,#16]
    add x2,x2,x22,lsl #3
    ldr x4,[x1,#32]
    add x4,x4,x22,lsl #3
    ldr x6,[x1,#48]
    add x6,x6,x22,lsl #3
    ldr x9,[x1]
    add x9,x9,x22
    stp x9,x3,[sp,#160]
    ldr x9,[x1,#64]
    add x9,x9,x22,lsl #3
    stp x9,x3,[sp]
    ldr x9,[x1,#80]
    add x9,x9,x22,lsl #3
    stp x9,x3,[sp,#16]
    ldr x9,[x1,#96]
    add x9,x9,x22,lsl #3
    stp x9,x3,[sp,#32]
    ldr x9,[x1,#112]
    add x9,x9,x22
    stp x9,x3,[sp,#48]
    add x1,sp,#160
    add x0,sp,#176
    b invoke
restore:
    ldp x19,x30,[sp,#320]
    ldp x22,x24,[sp,#336]
    add sp,sp,#448
    ret
.org 0x449d0+411*4
invoke:
    bl tail
    add x0,x22,x0
    ldp q0,q1,[sp,#208]
    stp q0,q1,[x19,#32]
    ldp q0,q1,[sp,#240]
    stp q0,q1,[x19,#64]
    ldp q0,q1,[sp,#176]
    nop
    nop
    stp q0,q1,[x19]
    b restore
tail:
    sub sp,sp,#640
    str x27,[sp]
    mov x27,x0
    and x0,x10,#255
    mov x1,x15
    b inner
.org 0x45068+11*4
inner:
    ldp x10,x9,[x14]
    b private
    .space 96
ledgers:
    .incbin "records"
.org 0x45068+1418*4
private:
    stp x10,x9,[x27]
    ldp q0,q1,[x14,#16]
    stp q0,q1,[x27,#16]
    ldp q0,q1,[x14,#48]
    stp q0,q1,[x27,#48]
    ldp x5,x6,[x14,#80]
    str x5,[x27,#80]
    b done
.org 0x45068+1510*4
done:
    str x6,[x27,#88]
    ldr x27,[sp]
    add sp,sp,#640
    ret
.org 0x45068+6108
.else
    ldp q0,q1,[x14]
    stp q0,q1,[x0]
    ldp q0,q1,[x14,#32]
    stp q0,q1,[x0,#32]
    ldp q0,q1,[x14,#64]
    str q0,[x0,#64]
    ldp x11,x12,[x14,#80]
    str x11,[x0,#80]
    b finish
    .space 96
ledgers:
    .incbin "records"
.org 0x449d0+975*4
finish:
    str x12,[x0,#88]
    mov x0,x10
    mov x1,x15
    add sp,sp,#544
    ret
.org 0x449d0+3956
.endif
