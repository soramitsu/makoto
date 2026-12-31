// A program object in the form that the native backend writes: every kind
// of section and relocation, and imports from the runtime and from libc.
// It counts to three in __bss and prints "one two three" from __const.
// program.flow is the same program for the backend.
.build_version macos, 11, 0
.text
.p2align 2
_mk_f0:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adrp x9, _mk_g0@PAGE
    add x9, x9, _mk_g0@PAGEOFF
    ldr x10, [x9, #8]
    add x10, x10, #1
    str x10, [x9, #8]
    bl _mk_print_bytes
    ldp x29, x30, [sp], #16
    ret
.globl _mk_entry
_mk_entry:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adrp x0, _mk_d0@PAGE
    add x0, x0, _mk_d0@PAGEOFF
    mov x1, #4
    bl _mk_f0
    adrp x0, _mk_d1@PAGE
    add x0, x0, _mk_d1@PAGEOFF
    mov x1, #4
    bl _mk_f0
    adrp x0, _mk_d2@PAGE+2
    add x0, x0, _mk_d2@PAGEOFF+2
    mov x1, #6
    bl _mk_f0
    mov x0, #0
    mov x1, #64
    bl _realloc
    cbz x0, 1f
    bl _free
    adrp x9, _mk_g0@PAGE
    add x9, x9, _mk_g0@PAGEOFF
    ldr x0, [x9, #8]
    add x0, x0, #39
    ldp x29, x30, [sp], #16
    ret
1:  mov w0, #1
    mov x1, #0
    bl _mk_fault
.section __TEXT,__const
.p2align 4
_mk_d0: .ascii "one "
_mk_d1: .ascii "two "
_mk_d2: .ascii "- three\n"
.zerofill __DATA,__bss,_mk_g0,32,4
.subsections_via_symbols
