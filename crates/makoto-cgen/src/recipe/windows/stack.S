// Probe each guard page before Clang's prologue allocates a large stack frame.
// The Win64 helper preserves the requested allocation size and the argument
// registers. It uses only the scratch registers of each stack-probe ABI.
.text
.globl __chkstk
.p2align 4
__chkstk:
#if defined(__aarch64__)
    sub x16, sp, x15, uxtx #4
    mov x17, sp
    and x17, x17, #0xfffffffffffff000
1:
    cmp x16, x17
    b.hs 2f
    sub x17, x17, #4096
    ldr wzr, [x17]
    b 1b
2:
    ret
#elif defined(__x86_64__)
    leaq 8(%rsp), %r11
    movq %r11, %r10
    subq %rax, %r10
    andq $-4096, %r11
1:
    cmpq %r11, %r10
    jae 2f
    subq $4096, %r11
    testb $0, (%r11)
    jmp 1b
2:
    retq
#else
#error unsupported Windows stack-probe ABI
#endif
