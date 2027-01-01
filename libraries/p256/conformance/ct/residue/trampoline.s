    .text
    .globl _call_and_capture
    .p2align 2
_call_and_capture:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    blr x4
    adrp x16, _regdump@PAGE
    add x16, x16, _regdump@PAGEOFF
    stp x0, x1, [x16, #0]
    stp x2, x3, [x16, #16]
    stp x4, x5, [x16, #32]
    stp x6, x7, [x16, #48]
    stp x8, x9, [x16, #64]
    stp x10, x11, [x16, #80]
    stp x12, x13, [x16, #96]
    stp x14, x15, [x16, #112]
    stp x17, xzr, [x16, #128]
    stp q0, q1, [x16, #144]
    stp q2, q3, [x16, #176]
    stp q4, q5, [x16, #208]
    stp q6, q7, [x16, #240]
    stp q8, q9, [x16, #272]
    stp q10, q11, [x16, #304]
    stp q12, q13, [x16, #336]
    stp q14, q15, [x16, #368]
    stp q16, q17, [x16, #400]
    stp q18, q19, [x16, #432]
    stp q20, q21, [x16, #464]
    stp q22, q23, [x16, #496]
    stp q24, q25, [x16, #528]
    stp q26, q27, [x16, #560]
    stp q28, q29, [x16, #592]
    stp q30, q31, [x16, #624]
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x6, #0
    mov x7, #0
    mov x8, #0
    mov x9, #0
    mov x10, #0
    mov x11, #0
    mov x12, #0
    mov x13, #0
    mov x14, #0
    mov x15, #0
    mov x17, #0
    movi v0.2d, #0
    movi v1.2d, #0
    movi v2.2d, #0
    movi v3.2d, #0
    movi v4.2d, #0
    movi v5.2d, #0
    movi v6.2d, #0
    movi v7.2d, #0
    movi v8.2d, #0
    movi v9.2d, #0
    movi v10.2d, #0
    movi v11.2d, #0
    movi v12.2d, #0
    movi v13.2d, #0
    movi v14.2d, #0
    movi v15.2d, #0
    movi v16.2d, #0
    movi v17.2d, #0
    movi v18.2d, #0
    movi v19.2d, #0
    movi v20.2d, #0
    movi v21.2d, #0
    movi v22.2d, #0
    movi v23.2d, #0
    movi v24.2d, #0
    movi v25.2d, #0
    movi v26.2d, #0
    movi v27.2d, #0
    movi v28.2d, #0
    movi v29.2d, #0
    movi v30.2d, #0
    movi v31.2d, #0

    and x0, x0, #0xff
    ldp x29, x30, [sp], #16
    ret
