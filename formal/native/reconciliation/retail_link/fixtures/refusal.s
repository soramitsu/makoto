.arch armv8.1-a+lse
.text
image:
.org 0x3628
    mov x21,x30
    ldr x20,[x0]
    sub sp,sp,#368
    mov x22,#0
    mov x23,#0
    add x0,sp,#160
    mov x9,#0
start:
    str xzr,[x0,x9]
    add x9,x9,#8
    cmp x9,#96
    b.ne start
next:
    mov x24,#65535
    cmp x22,#15
    b.ne setup
    mov x24,#16975
setup:
    add x0,sp,#160
    add x1,sp,#16
    add x2,x1,#16
    add x3,x1,#32
    add x4,x1,#48
    add x5,x1,#64
    add x6,x1,#80
    add x7,x1,#96
    add x9,x1,#112
    str x9,[sp]
    ldr x10,[x20,#8]
    add x10,x10,x23
    stp x10,x24,[x1,#0]
    ldr x10,[x20,#32]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#16]
    ldr x10,[x20,#56]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#32]
    ldr x10,[x20,#80]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#48]
    ldr x10,[x20,#104]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#64]
    ldr x10,[x20,#128]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#80]
    ldr x10,[x20,#152]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#96]
    ldr x10,[x20,#176]
    add x10,x10,x23
    stp x10,x24,[x1,#112]
    b invoke
.org 0x10aa8
invoke:
    bl batch
    add x23,x23,x0
    add x22,x22,#1
    cmp x22,#16
    b.ne next
    add x9,sp,#160
    ldr x10,[x9,#16]
    str x10,[x8,#0]
    ldr x10,[x9,#8]
    str x10,[x8,#8]
    ldr x10,[x9,#32]
    str x10,[x8,#16]
    ldr x10,[x9,#24]
    str x10,[x8,#24]
    ldr x10,[x9,#48]
    str x10,[x8,#32]
    ldr x10,[x9,#40]
    str x10,[x8,#40]
    ldr x10,[x9,#72]
    str x10,[x8,#48]
    ldr x10,[x9,#64]
    str x10,[x8,#56]
    ldr x10,[x9,#0]
    str x10,[x8,#64]
    ldr x10,[x9,#56]
    str x10,[x8,#72]
    ldr x10,[x9,#88]
    str x10,[x8,#80]
    ldr x10,[x9,#80]
    str x10,[x8,#88]
    add sp,sp,#368
    br x21
.org 0x449d0
batch:
    ldr x9,[x1]
    ldrb w9,[x9]
    cmp w9,#255
    b.eq failure
    adr x9,prefixes
    mov x10,#96
    madd x9,x22,x10,x9
    add x9,x9,x10
    ldp x11,x12,[x9,#0]
    stp x11,x12,[x0,#0]
    ldp x11,x12,[x9,#16]
    stp x11,x12,[x0,#16]
    ldp x11,x12,[x9,#32]
    stp x11,x12,[x0,#32]
    ldp x11,x12,[x9,#48]
    stp x11,x12,[x0,#48]
    ldp x11,x12,[x9,#64]
    stp x11,x12,[x0,#64]
    ldp x11,x12,[x9,#80]
    stp x11,x12,[x0,#80]
    mov x0,x24
    mov x1,#0
    ret
failure:
    adr x9,image
    add x10,x9,#0x60,lsl #12
    add x10,x10,#0xcd0
    mov x11,#1
    ldadd x11,x12,[x10]
    sub sp,sp,#448
    str xzr,[x0,#96]
    mov w13,#6
    strb w13,[x0,#104]
    str x24,[x0,#112]
    strb wzr,[x0,#120]
    add x30,x9,#0x21,lsl #12
    tbnz x12,#63,high
    add x30,x30,#0x4ec
    sub x10,x10,#0xd0
    ldr x10,[x10]
    br x10
high:
    add x30,x30,#0x934
    add x10,x9,#0x44,lsl #12
    add x10,x10,#0x5c0
    br x10
prefixes:
    .incbin "prefixes"
