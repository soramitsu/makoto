// Non-executable reservation test data for the Makoto interval interpreter.
// The JSON fixture is the little-endian words of __text at 0x100000300.
// Read 25 bounded instructions, skip the 1200-byte gap, then read the
// scratch instructions and one word at each of Lmalloc and Lfree.
// Assemble for Apple ARM64. External transfers use the modeled contracts.
.text
.globl _start
_start:
 stp x28,x27,[sp,#-96]!
 stp x26,x25,[sp,#16]
 stp x24,x23,[sp,#32]
 stp x22,x21,[sp,#48]
 stp x20,x19,[sp,#64]
 stp x29,x30,[sp,#80]
 add x29,sp,#80
 sub sp,sp,#672
 mov x25,x1
 mov x21,x0
 mov x20,x8
 movi v0.2d,#0
 stp q0,q0,[sp,#192]
 add x19,sp,#224
 stp q0,q0,[sp,#160]
 stp q0,q0,[sp,#128]
 mov w8,#65535
 cmp x1,x8
 csel x1,x1,x8,lo
 add x0,sp,#416
 bl Lscratch
 ldr x8,[sp,#416]
 ldur q0,[x19,#200]
 cmn x8,#1
 .long 0x54001ec0 // b.eq to bounded word 270
 .space 1200
Lscratch:
 sub sp,sp,#288
 stp x28,x27,[sp,#224]
 stp x22,x21,[sp,#240]
 stp x20,x19,[sp,#256]
 stp x29,x30,[sp,#272]
 mov x19,x0
 mov x21,x1
 mov w8,#1
 mov w9,#8
 mul x22,x21,x9
 stp xzr,x8,[sp,#8]
 str xzr,[sp,#24]
 stp xzr,x9,[sp,#32]
 str xzr,[sp,#48]
 stp xzr,x9,[sp,#56]
 str xzr,[sp,#72]
 stp xzr,x9,[sp,#80]
 str xzr,[sp,#96]
 stp xzr,x9,[sp,#104]
 str xzr,[sp,#120]
 stp xzr,x9,[sp,#128]
 str xzr,[sp,#144]
 stp xzr,x9,[sp,#152]
 str xzr,[sp,#168]
 stp xzr,x8,[sp,#176]
 str xzr,[sp,#192]
 cbz x1,Lsuccess
 mov x0,x21
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail1
 stp x21,x0,[sp,#8]
 mov x0,x22
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail8
 stp x21,x0,[sp,#32]
 mov x0,x22
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail8
 stp x21,x0,[sp,#56]
 mov x0,x22
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail8
 stp x21,x0,[sp,#80]
 mov x0,x22
 sub sp,sp,#144
 bl Lmalloc
 add sp,sp,#144
 cbz x0,Lfail8
 stp x21,x0,[sp,#104]
 mov x0,x22
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail8
 stp x21,x0,[sp,#128]
 mov x0,x22
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail8
 stp x21,x0,[sp,#152]
 mov x0,x21
 sub sp,sp,#80
 bl Lmalloc
 add sp,sp,#80
 cbz x0,Lfail1
 stp x21,x0,[sp,#176]
 Lsuccess:
 ldp x8,x9,[sp,#8]
 stp x8,x9,[x19,#0]
 ldp x8,x9,[sp,#24]
 stp x8,x9,[x19,#16]
 ldp x8,x9,[sp,#40]
 stp x8,x9,[x19,#32]
 ldp x8,x9,[sp,#56]
 stp x8,x9,[x19,#48]
 ldp x8,x9,[sp,#72]
 stp x8,x9,[x19,#64]
 ldp x8,x9,[sp,#88]
 stp x8,x9,[x19,#80]
 ldp x8,x9,[sp,#104]
 stp x8,x9,[x19,#96]
 ldp x8,x9,[sp,#120]
 stp x8,x9,[x19,#112]
 ldp x8,x9,[sp,#136]
 stp x8,x9,[x19,#128]
 ldp x8,x9,[sp,#152]
 stp x8,x9,[x19,#144]
 ldp x8,x9,[sp,#168]
 stp x8,x9,[x19,#160]
 ldp x8,x9,[sp,#184]
 stp x8,x9,[x19,#176]
 b Ldone
 Lfail1:
 mov x0,x19
 mov w8,#1
 fmov d0,x8
 ins v0.d[1],x21
 b Lerror
 Lfail8:
 mov x0,x19
 mov w8,#8
 fmov d0,x8
 ins v0.d[1],x22
 b Lerror
 // Unreached words up to scratch instruction 149.
 .space 156
Lerror:
 stur q0,[x0,#8]
 mov x8,#-1
 str x8,[x0]
 sub sp,sp,#32
 ldr x8,[sp,#40]
 cbz x8,Lreleased
 ldr x0,[sp,#48]
 bl Lfree
 ldr x8,[sp,#64]
 cbz x8,Lreleased
 ldr x0,[sp,#72]
 bl Lfree
 ldr x8,[sp,#88]
 cbz x8,Lreleased
 ldr x0,[sp,#96]
 bl Lfree
 ldr x8,[sp,#112]
 cbz x8,Lreleased
 ldr x0,[sp,#120]
 bl Lfree
 ldr x8,[sp,#136]
 cbz x8,Lreleased
 ldr x0,[sp,#144]
 bl Lfree
 ldr x8,[sp,#160]
 cbz x8,Lreleased
 ldr x0,[sp,#168]
 bl Lfree
 ldr x8,[sp,#184]
 cbz x8,Lreleased
 ldr x0,[sp,#192]
 bl Lfree
 ldr x8,[sp,#208]
 cbz x8,Lreleased
 ldr x0,[sp,#216]
 bl Lfree
 Lreleased:
 add sp,sp,#32
 Ldone:
 ldp x28,x27,[sp,#224]
 ldp x22,x21,[sp,#240]
 ldp x20,x19,[sp,#256]
 ldp x29,x30,[sp,#272]
 add sp,sp,#288
 ret
Lmalloc:
 ret
Lfree:
 ret
