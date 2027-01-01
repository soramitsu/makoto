// A program object with code that would run before main and fault there.
.build_version macos, 11, 0
.text
.p2align 2
_mk_f0:
    mov w0, #1
    mov x1, #0
    b _mk_fault
.globl _mk_entry
_mk_entry:
    mov w0, #0
    ret
.mod_init_func
.p2align 3
    .quad _mk_f0
.subsections_via_symbols
