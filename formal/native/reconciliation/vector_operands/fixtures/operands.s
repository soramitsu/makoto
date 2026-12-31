.text
.org 0
batch:
    sub sp, sp, #448
    adc x9, x10, x11
    adcs x9,x10,x11
    sbcs xzr,x10,x11
    add x9,x10,x11
    adds x9,x10,x11
    sub x9,x10,x11
    subs x9,x10,x11
    cmp x10,x11
    add x9,sp,#128
    cmn w1,#512
    cmp x19,#256
    and x10,x11,#0xff
    tst w10,#0xff
    mvn x7,x9
    mov w10,w19
    orr x10,x11,x12
    lsr x11,x9,#4
    lsl x20,x18,#3
    ccmp x13,x9,#3,eq
    ccmp x13,#17,#1,hi
    csel x21,x22,x23,ls
    cset w10,ne
    cinc x7,x2,eq
    csinc x19,x20,x21,lo
    msub x8,x10,x11,x24
    udiv x8,x9,x10
    mov x15,#4096
    ldp x10,x11,[sp,#16]
    stp x3,x4,[sp,#32]
    ldr x11,[sp,#64]
    str x16,[sp,#40]
    ldr q4,[sp,#80]
    str q5,[x9,#32]
    ldur q4,[x9,#-14]
    ldr d5,[x7,x6,lsl #3]
    ldrb w6,[x20,x22]
    ld1r {v1.16b},[x11], #1
    cbnz x12,batch
    cbz w11,batch
    tbnz x10,#48,batch
    b.ne batch
    b batch
    ret
    movi v2.2d,#0xff00ff00ff00ff
    addp d2,v1.2d
    fmov x3,d15
    add v5.2d,v3.2d,v4.2d
    sub v4.2d,v5.2d,v3.2d
    cmeq v5.2d,v6.2d,#0
    cmeq v7.2d,v3.2d,v4.2d
    cmtst v8.2d,v9.2d,v10.2d
    cmhi v5.2d,v3.2d,v4.2d
    and v6.16b,v7.16b,v8.16b
    bic v6.16b,v7.16b,v8.16b
    orr v6.16b,v7.16b,v8.16b
    mov v6.16b,v8.16b
    bsl v6.8b,v7.8b,v8.8b
    eor v6.16b,v7.16b,v8.16b
    mvn v6.16b,v7.16b
    dup v7.2d,x15
    umaxv b4,v8.8b
    uaddlv h5,v19.8b
    uaddw v3.2d,v5.2d,v7.2s
    uaddw2 v3.2d,v5.2d,v7.4s
    ushll v4.8h,v5.8b,#0
    ushll2 v4.8h,v5.16b,#0
    mov x5,v2.d[1]
    ldp q4,q5,[sp,#64]
    stp d8,d9,[sp,#32]
    add x0,x1,#18
    add x0,x1,#18
    movi v16.16b,#7
    .rept 10
    add x0,x1,#18
    .endr
    add v1.2d,v4.2d,v5.2d
    .rept 30
    add x0,x1,#18
    .endr
    ldr x1,[x2,x3,lsl #3]
    .rept 3
    add x0,x1,#18
    .endr
    ldp x5,x6,[x27,#64]
    .rept 22
    add x0,x1,#18
    .endr
    uaddw v3.2d,v4.2d,v8.2s
    .rept 113
    add x0,x1,#18
    .endr
    add x9,x10,x12
    .rept 13
    add x0,x1,#18
    .endr
    b.ne batch
    .rept 7
    add x0,x1,#18
    .endr
    b.hi batch
    .rept 12
    add x0,x1,#18
    .endr
    umov w5,v4.b[7]
    add x0,x1,#18
    cset w8,lo
    .rept 18
    add x0,x1,#18
    .endr
    tbz x20,#39,batch
    .rept 99
    add x0,x1,#18
    .endr
    bl scalar
    .rept 10
    add x0,x1,#18
    .endr
scalar:
    stp d15,d14,[sp,#-160]!
    .rept 51
    add x0,x1,#18
    .endr
    add x12,x10,#4095
    .rept 40
    add x0,x1,#18
    .endr
    ldr x1,[x2,x3,lsl #3]
    .rept 13
    add x0,x1,#18
    .endr
    ccmp x7,#3,#2,hi
    .rept 244
    add x0,x1,#18
    .endr
    ext v1.16b,v2.16b,v3.16b,#3
    .rept 1168
    add x0,x1,#18
    .endr
    ldp d15,d14,[sp],#160
    .rept 4
    add x0,x1,#18
    .endr
    ret
