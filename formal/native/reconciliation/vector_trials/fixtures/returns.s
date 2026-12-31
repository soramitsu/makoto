// Transport fixture. The volatile x17 persists across emulator calls.
// Decode the previous model's 13-word replies (x0 and x1 share a word).
// The real image and arithmetic are checked separately.
.text
batch:
    mov x16, x30
    bl scalar
    ret x16
    .org 1688
scalar:
    adr x9, indexes
    adr x10, words
    ldrb w11, [x9, x17]
    add x17, x17, #1
    ldr x11, [x10, x11, lsl #3]
    mov x12, x0
    mov w0, w11
    lsr x1, x11, #32
    mov x13, #12
next:
    ldrb w11, [x9, x17]
    add x17, x17, #1
    ldr x11, [x10, x11, lsl #3]
    str x11, [x12], #8
    subs x13, x13, #1
    b.ne next
    ret
indexes:
    .incbin "indexes"
    .balign 8
words:
    .incbin "words"
    .org 7796
