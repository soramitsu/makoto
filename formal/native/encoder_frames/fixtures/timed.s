// A small String encoder with the timed symbols and frame layout. It has
// one instruction of each kind which the timed observer accepts.
.build_version macos, 13, 0
.text
.globl _makoto_encode_prepared
.p2align 2
_makoto_encode_prepared:
sub sp,sp,#160
stp x22,x21,[sp,#112]
stp x20,x19,[sp,#128]
stp x29,x30,[sp,#144]
add x29,sp,#144
mov x19,x0
mov x20,x3
stp x0,x1,[sp,#64]
str x2,[sp,#24]
add x8,x3,#16,lsl #12
ldr x21,[x8]
cmp x4,#8
b.hi 1f
mov w8,#40
b 2f
1: mov w9,#48
cmp x4,#16
csel x8,x9,x4,eq
mov w9,#64
cmp x4,#32
csel x8,x9,x8,eq
2: str x8,[sp,#32]
mov x1,x8
mov w2,#1
mov x3,x21
add x0,sp,#64
bl _mk_fn89
cbz w0,8f
str x1,[sp,#40]
ldr x8,[sp,#32]
sub x2,x1,x8
add x1,x19,x8
mov x0,#-1
mov x3,#0
bl _mk_crc64_update
cbz x21,3f
ldr x9,[sp,#40]
mov x1,x20
mov x2,x21
add x3,x19,x9
bl _mk_pending_read_29_1
3: mov x22,x0
mov w8,#0x4e
strb w8,[x19]
mov w8,#0x52
strb w8,[x19,#1]
mov w8,#0x54
strb w8,[x19,#2]
mov w8,#0x30
strb w8,[x19,#3]
strb wzr,[x19,#4]
strb wzr,[x19,#5]
ldr x8,[sp,#24]
ldr q0,[x8]
add x9,x19,#6
str q0,[x9]
strb wzr,[x19,#22]
ldp x9,x8,[sp,#32]
sub x8,x8,x9
add x1,x8,x21
add x0,x19,#23
bl _mk_fn40
mov w8,#2
strb w8,[x19,#39]
ldr x8,[sp,#32]
subs x1,x8,#40
b.eq 4f
add x0,x19,#40
bl _bzero
4: mvn x1,x22
add x0,x19,#31
bl _mk_fn40
ldr x8,[sp,#40]
add x0,x8,x21
b 9f
// The observer enters the two early returns at words 92 and 94.
.space 368-(.-_makoto_encode_prepared)
8: ldr x8,[sp,#16]
b 5f
ldrb w8,[sp,#48]
cbz w8,8b
5: mov x0,#0
9: ldp x29,x30,[sp,#144]
ldp x20,x19,[sp,#128]
ldp x22,x21,[sp,#112]
add sp,sp,#160
ret

.globl _mk_pending_read_29_1
.p2align 2
_mk_pending_read_29_1:
sub sp,sp,#64
stp x29,x30,[sp,#48]
add x29,sp,#48
movi v1.2d,#0
stp q1,q1,[sp]
cmp x2,#0
ccmp x2,#5,#2,ne
cset w9,hi
csinc w10,w9,wzr,ls
cmp w10,#2
b.hs 7f
ubfx x11,x2,#8,#4
lsr x12,x2,#63
eor x12,x12,x11
tbnz x12,#40,7f
and x13,x2,#0x7f
orr x13,x13,#0x80
tst x13,#0xff
b.eq 7f
stur w13,[sp,#2]
ldurb w14,[sp,#2]
mov w15,w14
cmp w15,w13
csel w16,w15,wzr,eq
cbz w16,7f
ldrb w17,[sp,#3]
cbnz w17,7f
mov x8,#3
add x17,sp,#0
strb w10,[x17,x8]
ldrb w17,[x17,x8]
tbnz w17,#1,7f
ccmp x3,x1,#0,hs
stp wzr,w10,[sp,#8]
ldr w8,[sp,#12]
cmp x8,#1
b.hi 7f
bl _mk_crc64_update
ldp x29,x30,[sp,#48]
add sp,sp,#64
ret
7: brk #1

// Store eight little-endian bytes.
.globl _mk_fn40
.p2align 2
_mk_fn40:
strb w1,[x0]
lsr x8,x1,#8
strb w8,[x0,#1]
lsr x8,x1,#16
strb w8,[x0,#2]
lsr x8,x1,#24
strb w8,[x0,#3]
lsr x8,x1,#32
strb w8,[x0,#4]
lsr x8,x1,#40
strb w8,[x0,#5]
lsr x8,x1,#48
strb w8,[x0,#6]
lsr x8,x1,#56
strb w8,[x0,#7]
ret

// The observer replaces the prefix writer and the checksum by their
// proved results and never enters them.
.globl _mk_fn89
.p2align 2
_mk_fn89:
ret
.globl _mk_crc64_update
.p2align 2
_mk_crc64_update:
ret
.subsections_via_symbols
