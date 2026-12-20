	.build_version macos, 14, 0	sdk_version 27, 2
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function mk_fn114
lCPI0_0:
	.quad	1                               ; 0x1
	.quad	-4294967296                     ; 0xffffffff00000000
lCPI0_1:
	.quad	-1                              ; 0xffffffffffffffff
	.quad	4294967294                      ; 0xfffffffe
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_mk_fn114
	.p2align	2
_mk_fn114:                              ; @mk_fn114
	.cfi_startproc
; %bb.0:
	stp	x24, x23, [sp, #-64]!           ; 16-byte Folded Spill
	stp	x22, x21, [sp, #16]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #32]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #48]             ; 16-byte Folded Spill
	add	x29, sp, #48
	sub	sp, sp, #2048
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	mov	x19, x0
	mov	x20, x8
	movi.2d	v0, #0000000000000000
	str	q0, [sp, #1664]
	str	q0, [sp, #1680]
	str	q0, [sp, #1728]
	str	q0, [sp, #1744]
Lloh0:
	adrp	x8, l_constinit.203@PAGE
Lloh1:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	str	q0, [sp, #1696]
	str	q1, [sp, #1712]
	stp	q0, q1, [x20, #32]
	ldr	q0, [sp, #1728]
	ldr	q1, [sp, #1744]
	stp	q0, q1, [x20, #64]
	ldr	q0, [sp, #1664]
	ldr	q1, [sp, #1680]
	stp	q0, q1, [x20]
	ldp	q1, q0, [x1]
	str	q1, [sp, #1552]                 ; 16-byte Folded Spill
	str	q0, [sp, #1536]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #32]
	str	q1, [sp, #1520]                 ; 16-byte Folded Spill
	str	q0, [sp, #1504]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #64]
	str	q1, [sp, #1488]                 ; 16-byte Folded Spill
	str	q0, [sp, #1472]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #96]
	str	q1, [sp, #1456]                 ; 16-byte Folded Spill
	str	q0, [sp, #1440]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #128]
	str	q1, [sp, #1424]                 ; 16-byte Folded Spill
	str	q0, [sp, #1408]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #160]
	str	q1, [sp, #1392]                 ; 16-byte Folded Spill
	str	q0, [sp, #1376]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #192]
	str	q1, [sp, #1360]                 ; 16-byte Folded Spill
	str	q0, [sp, #1344]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #224]
	str	q1, [sp, #1328]                 ; 16-byte Folded Spill
	str	q0, [sp, #1312]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #256]
	str	q1, [sp, #1296]                 ; 16-byte Folded Spill
	str	q0, [sp, #1280]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #288]
	str	q1, [sp, #1264]                 ; 16-byte Folded Spill
	str	q0, [sp, #1248]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #320]
	str	q1, [sp, #1232]                 ; 16-byte Folded Spill
	str	q0, [sp, #1216]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #352]
	str	q1, [sp, #1200]                 ; 16-byte Folded Spill
	str	q0, [sp, #1184]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #384]
	str	q1, [sp, #1168]                 ; 16-byte Folded Spill
	str	q0, [sp, #1152]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #416]
	str	q1, [sp, #1136]                 ; 16-byte Folded Spill
	str	q0, [sp, #1120]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #448]
	str	q1, [sp, #1104]                 ; 16-byte Folded Spill
	str	q0, [sp, #1088]                 ; 16-byte Folded Spill
	ldp	q1, q0, [x1, #480]
	str	q1, [sp, #1072]                 ; 16-byte Folded Spill
	str	q0, [sp, #1056]                 ; 16-byte Folded Spill
	mov	w21, #252                       ; =0xfc
	mov	w22, #63                        ; =0x3f
	add	x23, sp, #1568
Lloh2:
	adrp	x8, lCPI0_0@PAGE
Lloh3:
	adrp	x9, lCPI0_1@PAGE
	ldp	q1, q2, [x1, #512]
	str	q1, [sp, #1040]                 ; 16-byte Folded Spill
	ldp	q1, q3, [x1, #544]
	stp	q1, q2, [sp, #1008]             ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #576]
	stp	q1, q3, [sp, #976]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #608]
	stp	q1, q2, [sp, #944]              ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #640]
	stp	q1, q3, [sp, #912]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #672]
	stp	q1, q2, [sp, #880]              ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #704]
	stp	q1, q3, [sp, #848]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #736]
	stp	q1, q2, [sp, #816]              ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #768]
	stp	q1, q3, [sp, #784]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #800]
	stp	q1, q2, [sp, #752]              ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #832]
	stp	q1, q3, [sp, #720]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #864]
	stp	q1, q2, [sp, #688]              ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #896]
	stp	q1, q3, [sp, #656]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #928]
	stp	q1, q2, [sp, #624]              ; 32-byte Folded Spill
	ldp	q1, q2, [x1, #960]
	stp	q1, q3, [sp, #592]              ; 32-byte Folded Spill
	ldp	q1, q3, [x1, #992]
	stp	q1, q2, [sp, #560]              ; 32-byte Folded Spill
	ldr	q0, [x1, #1024]
	stp	q0, q3, [sp, #528]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1040]
	ldr	q0, [x1, #1056]
	stp	q0, q1, [sp, #496]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1072]
	ldr	q0, [x1, #1088]
	stp	q0, q1, [sp, #464]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1104]
	ldr	q0, [x1, #1120]
	stp	q0, q1, [sp, #432]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1136]
	ldr	q0, [x1, #1152]
	stp	q0, q1, [sp, #400]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1168]
	ldr	q0, [x1, #1184]
	stp	q0, q1, [sp, #368]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1200]
	ldr	q0, [x1, #1216]
	stp	q0, q1, [sp, #336]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1232]
	ldr	q0, [x1, #1248]
	stp	q0, q1, [sp, #304]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1264]
	ldr	q0, [x1, #1280]
	stp	q0, q1, [sp, #272]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1296]
	ldr	q0, [x1, #1312]
	stp	q0, q1, [sp, #240]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1328]
	ldr	q0, [x1, #1344]
	stp	q0, q1, [sp, #208]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1360]
	ldr	q0, [x1, #1376]
	stp	q0, q1, [sp, #176]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1392]
	ldr	q0, [x1, #1408]
	stp	q0, q1, [sp, #144]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1424]
	ldr	q0, [x1, #1440]
	stp	q0, q1, [sp, #112]              ; 32-byte Folded Spill
	ldr	q1, [x1, #1456]
	ldr	q0, [x1, #1472]
	stp	q0, q1, [sp, #80]               ; 32-byte Folded Spill
	ldr	q1, [x1, #1488]
	ldr	q0, [x1, #1504]
	stp	q0, q1, [sp, #48]               ; 32-byte Folded Spill
	ldr	q0, [x1, #1520]
	str	q0, [sp, #32]                   ; 16-byte Folded Spill
Lloh4:
	ldr	q0, [x8, lCPI0_0@PAGEOFF]
	str	q0, [sp, #16]                   ; 16-byte Folded Spill
Lloh5:
	ldr	q0, [x9, lCPI0_1@PAGEOFF]
	str	q0, [sp]                        ; 16-byte Folded Spill
LBB0_1:                                 ; =>This Inner Loop Header: Depth=1
	sub	x0, x29, #144
	mov	x1, x20
	bl	_mk_fn109
	sub	x1, x29, #144
	mov	x0, x20
	bl	_mk_fn109
	sub	x0, x29, #240
	mov	x1, x20
	bl	_mk_fn109
	sub	x1, x29, #240
	mov	x0, x20
	bl	_mk_fn109
	ldp	q0, q1, [x19]
	str	q0, [sp, #1568]
	str	q1, [sp, #1584]
	lsr	x8, x22, #4
	ldr	x8, [x23, x8, lsl #3]
	and	x9, x21, #0x3c
	lsr	x8, x8, x9
	ands	x8, x8, #0xf
	cset	w9, eq
	dup.2s	v0, w9
	ushll.2d	v0, v0, #0
	shl.2d	v0, v0, #63
	cmlt.2d	v0, v0, #0
	ldr	q1, [sp, #1552]                 ; 16-byte Folded Reload
	and.16b	v1, v0, v1
	ldr	q2, [sp, #1536]                 ; 16-byte Folded Reload
	and.16b	v2, v0, v2
	ldr	q3, [sp, #1520]                 ; 16-byte Folded Reload
	ldp	q5, q4, [sp]                    ; 32-byte Folded Reload
	bif.16b	v3, v4, v0
	ldr	q4, [sp, #1504]                 ; 16-byte Folded Reload
	bif.16b	v4, v5, v0
	ldr	q5, [sp, #1488]                 ; 16-byte Folded Reload
	and.16b	v5, v0, v5
	cmp	x8, #1
	cset	w9, eq
	dup.2s	v6, w9
	ldr	q7, [sp, #1472]                 ; 16-byte Folded Reload
	and.16b	v0, v0, v7
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #1456]                 ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #1440]                 ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #1424]                 ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #1408]                 ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #1392]                 ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #1376]                 ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #2
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #1360]                 ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #1344]                 ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #1328]                 ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #1312]                 ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #1296]                 ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #1280]                 ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #3
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #1264]                 ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #1248]                 ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #1232]                 ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #1216]                 ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #1200]                 ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #1184]                 ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #4
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #1168]                 ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #1152]                 ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #1136]                 ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #1120]                 ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #1104]                 ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #1088]                 ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #5
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #1072]                 ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #1056]                 ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #1040]                 ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #1024]                 ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #1008]                 ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #992]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #6
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #976]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #960]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #944]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #928]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldp	q16, q7, [sp, #896]             ; 32-byte Folded Reload
	bit.16b	v5, v7, v6
	cmp	x8, #7
	cset	w9, eq
	dup.2s	v7, w9
	bit.16b	v0, v16, v6
	ushll.2d	v6, v7, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #880]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #864]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #848]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #832]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #816]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #800]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #8
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #784]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #768]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #752]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #736]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #720]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #704]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #9
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #688]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #672]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #656]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #640]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #624]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #608]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #10
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #592]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #576]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #560]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #544]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #528]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #512]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #11
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #496]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #480]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #464]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #448]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #432]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #416]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #12
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #400]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #384]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #368]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #352]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldp	q16, q7, [sp, #320]             ; 32-byte Folded Reload
	bit.16b	v5, v7, v6
	cmp	x8, #13
	cset	w9, eq
	dup.2s	v7, w9
	bit.16b	v0, v16, v6
	ushll.2d	v6, v7, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #304]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #288]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #272]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #256]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #240]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #224]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #14
	cset	w9, eq
	dup.2s	v6, w9
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #208]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #192]                  ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	ldr	q7, [sp, #176]                  ; 16-byte Folded Reload
	bit.16b	v3, v7, v6
	ldr	q7, [sp, #160]                  ; 16-byte Folded Reload
	bit.16b	v4, v7, v6
	ldr	q7, [sp, #144]                  ; 16-byte Folded Reload
	bit.16b	v5, v7, v6
	ldr	q7, [sp, #128]                  ; 16-byte Folded Reload
	bit.16b	v0, v7, v6
	cmp	x8, #15
	cset	w8, eq
	dup.2s	v6, w8
	ushll.2d	v6, v6, #0
	shl.2d	v6, v6, #63
	cmlt.2d	v6, v6, #0
	ldr	q7, [sp, #112]                  ; 16-byte Folded Reload
	bit.16b	v1, v7, v6
	ldr	q7, [sp, #96]                   ; 16-byte Folded Reload
	bit.16b	v2, v7, v6
	str	q1, [sp, #1568]
	str	q2, [sp, #1584]
	ldp	q2, q1, [sp, #64]               ; 32-byte Folded Reload
	bif.16b	v1, v3, v6
	bif.16b	v2, v4, v6
	str	q1, [sp, #1600]
	str	q2, [sp, #1616]
	ldp	q2, q1, [sp, #32]               ; 32-byte Folded Reload
	bif.16b	v1, v5, v6
	bit.16b	v0, v2, v6
	str	q1, [sp, #1632]
	str	q0, [sp, #1648]
	add	x0, sp, #1760
	add	x2, sp, #1568
	mov	x1, x20
	bl	_mk_fn108
	ldr	q0, [sp, #1792]
	ldr	q1, [sp, #1808]
	stp	q0, q1, [x20, #32]
	ldr	q0, [sp, #1824]
	ldr	q1, [sp, #1840]
	stp	q0, q1, [x20, #64]
	ldr	q0, [sp, #1760]
	ldr	q1, [sp, #1776]
	sub	x21, x21, #4
	sub	x22, x22, #1
	stp	q0, q1, [x20]
	cmn	x22, #1
	b.ne	LBB0_1
; %bb.2:
	add	sp, sp, #2048
	ldp	x29, x30, [sp, #48]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #32]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #16]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp], #64             ; 16-byte Folded Reload
	ret
	.loh AdrpLdr	Lloh3, Lloh5
	.loh AdrpLdr	Lloh2, Lloh4
	.loh AdrpAdd	Lloh0, Lloh1
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn109
_mk_fn109:                              ; @mk_fn109
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #480
	stp	x28, x27, [sp, #384]            ; 16-byte Folded Spill
	stp	x26, x25, [sp, #400]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #416]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #432]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #448]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #464]            ; 16-byte Folded Spill
	add	x29, sp, #464
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	mov	x19, x1
	str	x0, [sp, #208]                  ; 8-byte Folded Spill
	sub	x0, x29, #120
	bl	_mk_fn96
	ldp	x9, x8, [x29, #-120]
	str	x9, [sp, #232]                  ; 8-byte Folded Spill
	stur	x8, [x29, #-192]                ; 8-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x8, x9, [sp, #216]              ; 16-byte Folded Spill
	sub	x0, x29, #120
	add	x1, x19, #32
	bl	_mk_fn96
	ldp	x9, x8, [x29, #-120]
	stp	x8, x9, [x29, #-208]            ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x8, x9, [x29, #-224]            ; 16-byte Folded Spill
	sub	x0, x29, #120
	add	x1, x19, #64
	bl	_mk_fn96
	ldp	x25, x24, [x29, #-120]
	ldp	x23, x21, [x29, #-104]
	sub	x0, x29, #120
	add	x2, x19, #32
	mov	x1, x19
	bl	_mk_fn92
	ldp	x9, x10, [x29, #-120]
	str	x9, [sp, #184]                  ; 8-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x10, x9, [sp, #136]             ; 16-byte Folded Spill
	str	x8, [sp, #168]                  ; 8-byte Folded Spill
	sub	x0, x29, #120
	str	x19, [sp, #200]                 ; 8-byte Folded Spill
	add	x2, x19, #64
	mov	x1, x19
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	extr	x12, x9, x8, #63
	extr	x9, x10, x9, #63
	extr	x10, x11, x10, #63
	mov	x13, #-4294967296               ; =0xffffffff00000000
	adds	x13, x12, x13
	mov	x26, #-1                        ; =0xffffffffffffffff
	adc	x14, xzr, x26
	asr	x14, x14, #63
	adds	x15, x14, x9
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x16, x10, x14
	cinc	x14, x14, hs
	mov	w17, #-1                        ; =0xffffffff
	adds	x16, x16, x17
	mov	w22, #-1                        ; =0xffffffff
	adc	x14, x14, x26
	asr	x14, x14, #63
	cmn	x14, x11, lsr #63
	cinc	x11, x14, hs
	asr	x14, x11, #63
	lsr	x11, x11, #63
	eor	w11, w11, #0x1
	orr	x19, x11, x8, lsl #1
	and	x8, x14, x12
	bic	x11, x13, x14
	orr	x20, x11, x8
	stp	x20, x19, [sp, #120]            ; 16-byte Folded Spill
	and	x8, x14, x9
	bic	x9, x15, x14
	orr	x27, x9, x8
	and	x8, x14, x10
	stp	x25, x24, [x29, #-152]
	bic	x9, x16, x14
	orr	x28, x9, x8
	stp	x28, x27, [sp, #104]            ; 16-byte Folded Spill
	stp	x23, x21, [x29, #-136]
Lloh6:
	adrp	x1, l_constinit.10@PAGE
Lloh7:
	add	x1, x1, l_constinit.10@PAGEOFF
	sub	x0, x29, #120
	sub	x2, x29, #152
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	subs	x8, x8, x19
	ngc	x12, xzr
	subs	x9, x9, x20
	ngc	x13, xzr
	adds	x9, x9, x12
	adc	x12, x13, x12
	asr	x12, x12, #63
	subs	x10, x10, x27
	ngc	x13, xzr
	adds	x10, x12, x10
	adc	x12, x12, x13
	asr	x12, x12, #63
	subs	x11, x11, x28
	ngc	x13, xzr
	adds	x11, x12, x11
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x13, x12, x8
	mov	w8, w12
	adcs	x9, x8, x9
	adcs	x14, x10, xzr
	and	x8, x12, #0xffffffff00000001
	adc	x16, x8, x11
	extr	x8, x9, x13, #63
	extr	x10, x14, x9, #63
	extr	x11, x16, x14, #63
	mov	x2, #-4294967296                ; =0xffffffff00000000
	adds	x12, x8, x2
	adc	x15, xzr, x26
	asr	x15, x15, #63
	adds	x17, x15, x10
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x0, x15, x11
	cinc	x15, x15, hs
	adds	x0, x0, x22
	adc	x15, x15, x26
	asr	x15, x15, #63
	cmn	x15, x16, lsr #63
	cinc	x15, x15, hs
	asr	x1, x15, #63
	lsr	x15, x15, #63
	eor	w15, w15, #0x1
	and	x8, x1, x8
	bic	x12, x12, x1
	orr	x12, x12, x8
	and	x8, x1, x10
	bic	x10, x17, x1
	orr	x17, x10, x8
	and	x8, x1, x11
	bic	x10, x0, x1
	orr	x1, x10, x8
	add	x8, x13, x13, lsl #1
	add	x8, x8, x15
	cmp	x8, x13
	cset	w11, lo
	adds	x12, x9, x12
	cset	w10, hs
	adds	x15, x14, x17
	cset	w0, hs
	adds	x1, x16, x1
	extr	x13, x24, x25, #63
	cset	w9, hs
	extr	x14, x23, x24, #63
	extr	x16, x21, x23, #63
	adds	x17, x13, x2
	mov	x30, #-4294967296               ; =0xffffffff00000000
	adc	x2, xzr, x26
	asr	x2, x2, #63
	adds	x3, x2, x14
	cinc	x2, x2, hs
	asr	x2, x2, #63
	adds	x4, x16, x2
	cinc	x2, x2, hs
	adds	x4, x4, x22
	adc	x2, x2, x26
	asr	x2, x2, #63
	cmn	x2, x21, lsr #63
	cinc	x2, x2, hs
	asr	x5, x2, #63
	lsr	x2, x2, #63
	eor	w2, w2, #0x1
	and	x13, x5, x13
	bic	x17, x17, x5
	orr	x17, x17, x13
	and	x13, x5, x14
	bic	x14, x3, x5
	orr	x14, x14, x13
	and	x13, x5, x16
	bic	x16, x4, x5
	orr	x16, x16, x13
	add	x13, x25, x25, lsl #1
	add	x13, x13, x2
	cmp	x13, x25
	cset	w2, lo
	adds	x17, x17, x24
	cset	w3, hs
	adds	x14, x14, x23
	cset	w4, hs
	adds	x5, x16, x21
	cset	w6, hs
	adds	x16, x13, #1
	adc	x7, xzr, x26
	adds	x2, x17, x2
	adcs	x17, x14, x3
	adcs	x14, x5, x4
	mrs	x21, NZCV
	asr	x3, x7, #63
	adds	x4, x3, x2
	cinc	x5, x3, hs
	mov	x3, #-4294967295                ; =0xffffffff00000001
	adds	x3, x4, x3
	mov	x25, #-4294967295               ; =0xffffffff00000001
	adc	x4, x5, x26
	asr	x5, x4, #63
	adds	x4, x5, x17
	cinc	x5, x5, hs
	asr	x5, x5, #63
	adds	x7, x5, x14
	cinc	x23, x5, hs
	adds	x5, x7, x22
	adc	x7, x23, x26
	adds	x11, x12, x11
	adcs	x10, x15, x10
	adcs	x12, x1, x0
	mrs	x15, NZCV
	asr	x0, x7, #63
	msr	NZCV, x21
	adcs	xzr, x0, x6
	cinc	x0, x0, hs
	adds	x1, x8, #1
	adc	x6, xzr, x26
	asr	x6, x6, #63
	adds	x7, x6, x11
	cinc	x6, x6, hs
	adds	x7, x7, x25
	adc	x6, x6, x26
	asr	x6, x6, #63
	adds	x21, x6, x10
	cinc	x6, x6, hs
	asr	x6, x6, #63
	adds	x23, x6, x12
	cinc	x6, x6, hs
	adds	x23, x23, x22
	adc	x6, x6, x26
	asr	x6, x6, #63
	msr	NZCV, x15
	adcs	xzr, x6, x9
	cinc	x15, x6, hs
	asr	x9, x15, #63
	and	x11, x9, x11
	bic	x6, x7, x9
	orr	x7, x6, x11
	and	x10, x9, x10
	bic	x6, x21, x9
	orr	x19, x6, x10
	and	x12, x9, x12
	bic	x9, x23, x9
	orr	x23, x9, x12
	cmp	x15, #0
	csel	x12, x8, x1, lt
	asr	x8, x0, #63
	cmp	x0, #0
	csel	x16, x13, x16, lt
	and	x13, x8, x2
	bic	x15, x3, x8
	orr	x0, x15, x13
	stp	x16, x0, [sp, #152]             ; 16-byte Folded Spill
	and	x13, x8, x17
	bic	x15, x4, x8
	orr	x10, x15, x13
	str	x10, [sp, #176]                 ; 8-byte Folded Spill
	and	x13, x8, x14
	bic	x8, x5, x8
	orr	x9, x8, x13
	str	x9, [sp, #192]                  ; 8-byte Folded Spill
	ldr	x8, [sp, #232]                  ; 8-byte Folded Reload
	adds	x11, x16, x8
	str	x11, [sp, #56]                  ; 8-byte Folded Spill
	ldur	x8, [x29, #-192]                ; 8-byte Folded Reload
	adcs	x13, x0, x8
	str	x13, [sp, #48]                  ; 8-byte Folded Spill
	ldr	x8, [sp, #224]                  ; 8-byte Folded Reload
	adcs	x10, x10, x8
	ldr	x8, [sp, #216]                  ; 8-byte Folded Reload
	adcs	x9, x9, x8
	stp	x10, x9, [sp, #16]              ; 16-byte Folded Spill
	mrs	x16, NZCV
	adds	x8, x11, #1
	str	x8, [sp, #64]                   ; 8-byte Folded Spill
	adc	x8, xzr, x26
	asr	x8, x8, #63
	adds	x13, x8, x13
	cinc	x8, x8, hs
	adds	x11, x13, x25
	str	x11, [sp, #40]                  ; 8-byte Folded Spill
	adc	x8, x8, x26
	asr	x8, x8, #63
	adds	x11, x8, x10
	str	x11, [sp, #32]                  ; 8-byte Folded Spill
	cinc	x8, x8, hs
	asr	x8, x8, #63
	adds	x13, x8, x9
	cinc	x8, x8, hs
	adds	x9, x13, x22
	str	x9, [sp, #8]                    ; 8-byte Folded Spill
	adc	x17, x8, x26
	ldp	x20, x9, [x29, #-208]           ; 16-byte Folded Reload
	adds	x15, x12, x9
	adcs	x14, x7, x20
	ldp	x22, x21, [x29, #-224]          ; 16-byte Folded Reload
	adcs	x13, x19, x21
	adcs	x2, x23, x22
	mrs	x5, NZCV
	asr	x17, x17, #63
	msr	NZCV, x16
	adcs	xzr, x17, xzr
	cinc	x8, x17, hs
	str	x8, [sp]                        ; 8-byte Folded Spill
	adds	x24, x15, #1
	adc	x16, xzr, x26
	asr	x16, x16, #63
	adds	x17, x16, x14
	cinc	x16, x16, hs
	adds	x3, x17, x25
	adc	x16, x16, x26
	asr	x16, x16, #63
	adds	x4, x16, x13
	cinc	x16, x16, hs
	asr	x16, x16, #63
	adds	x17, x16, x2
	cinc	x16, x16, hs
	mov	w11, #-1                        ; =0xffffffff
	adds	x28, x17, x11
	ldr	x27, [sp, #184]                 ; 8-byte Folded Reload
	ldp	x8, x10, [sp, #136]             ; 16-byte Folded Reload
	extr	x0, x8, x27, #63
	adc	x6, x16, x26
	extr	x17, x10, x8, #63
	ldr	x8, [sp, #168]                  ; 8-byte Folded Reload
	extr	x16, x8, x10, #63
	asr	x6, x6, #63
	msr	NZCV, x5
	adcs	xzr, x6, xzr
	cinc	x10, x6, hs
	adds	x5, x0, x30
	adc	x1, xzr, x26
	asr	x1, x1, #63
	adds	x6, x1, x17
	cinc	x1, x1, hs
	asr	x1, x1, #63
	adds	x25, x16, x1
	cinc	x30, x1, hs
	adds	x1, x25, x11
	adc	x25, x30, x26
	asr	x25, x25, #63
	cmn	x25, x8, lsr #63
	cinc	x30, x25, hs
	lsr	x25, x30, #63
	eor	w25, w25, #0x1
	orr	x27, x25, x27, lsl #1
	subs	x12, x9, x12
	ngc	x8, xzr
	subs	x11, x20, x7
	ngc	x9, xzr
	adds	x11, x11, x8
	adc	x8, x9, x8
	asr	x8, x8, #63
	subs	x9, x21, x19
	ngc	x7, xzr
	adds	x9, x8, x9
	adc	x8, x8, x7
	asr	x8, x8, #63
	subs	x7, x22, x23
	ngc	x19, xzr
	adds	x7, x8, x7
	adc	x8, x8, x19
	asr	x8, x8, #63
	adds	x22, x8, x12
	mov	w12, w8
	adcs	x21, x12, x11
	adcs	x20, x9, xzr
	and	x8, x8, #0xffffffff00000001
	adc	x19, x8, x7
	cmp	x10, #0
	csel	x8, x15, x24, lt
	asr	x9, x10, #63
	and	x10, x9, x14
	bic	x11, x3, x9
	orr	x10, x11, x10
	and	x11, x9, x13
	bic	x12, x4, x9
	orr	x11, x12, x11
	stp	x8, x10, [x29, #-152]
	and	x8, x9, x2
	bic	x9, x28, x9
	orr	x8, x9, x8
	stp	x11, x8, [x29, #-136]
	asr	x8, x30, #63
	and	x9, x8, x0
	bic	x10, x5, x8
	orr	x25, x10, x9
	and	x9, x8, x17
	bic	x10, x6, x8
	orr	x24, x10, x9
	and	x9, x8, x16
	bic	x8, x1, x8
	orr	x23, x8, x9
	stp	x22, x21, [x29, #-184]
	stp	x20, x19, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x8, x9, [sp, #88]               ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x8, x9, [sp, #72]               ; 16-byte Folded Spill
	stp	x22, x21, [x29, #-152]
	stp	x20, x19, [x29, #-136]
	stp	x27, x25, [x29, #-184]
	stp	x24, x23, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x9, x8, [sp, #136]              ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	str	x9, [sp, #168]                  ; 8-byte Folded Spill
	str	x8, [sp, #184]                  ; 8-byte Folded Spill
	ldp	x8, x9, [sp, #120]              ; 16-byte Folded Reload
	stp	x9, x8, [x29, #-152]
	ldp	x8, x9, [sp, #104]              ; 16-byte Folded Reload
	stp	x9, x8, [x29, #-136]
	sub	x0, x29, #120
	sub	x2, x29, #152
Lloh8:
	adrp	x1, l_constinit.10@PAGE
Lloh9:
	add	x1, x1, l_constinit.10@PAGEOFF
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	ldp	x13, x17, [sp]                  ; 16-byte Folded Reload
	asr	x12, x13, #63
	cmp	x13, #0
	ldp	x14, x13, [sp, #56]             ; 16-byte Folded Reload
	csel	x13, x14, x13, lt
	ldp	x15, x14, [sp, #40]             ; 16-byte Folded Reload
	and	x14, x12, x14
	bic	x15, x15, x12
	orr	x14, x15, x14
	ldr	x15, [sp, #16]                  ; 8-byte Folded Reload
	and	x15, x12, x15
	ldr	x16, [sp, #32]                  ; 8-byte Folded Reload
	bic	x16, x16, x12
	orr	x15, x16, x15
	ldr	x16, [sp, #24]                  ; 8-byte Folded Reload
	and	x16, x12, x16
	bic	x12, x17, x12
	orr	x12, x12, x16
	subs	x8, x8, x13
	ngc	x13, xzr
	subs	x9, x9, x14
	ngc	x14, xzr
	adds	x9, x9, x13
	adc	x13, x14, x13
	asr	x13, x13, #63
	subs	x10, x10, x15
	ngc	x14, xzr
	adds	x10, x13, x10
	adc	x13, x13, x14
	asr	x13, x13, #63
	subs	x11, x11, x12
	ngc	x12, xzr
	adds	x11, x13, x11
	adc	x12, x13, x12
	asr	x12, x12, #63
	adds	x13, x12, x8
	mov	w8, w12
	adcs	x9, x8, x9
	adcs	x14, x10, xzr
	and	x8, x12, #0xffffffff00000001
	extr	x10, x9, x13, #63
	extr	x12, x14, x9, #63
	adc	x16, x8, x11
	extr	x8, x16, x14, #63
	mov	x2, #-4294967296                ; =0xffffffff00000000
	adds	x11, x10, x2
	adc	x15, xzr, x26
	asr	x15, x15, #63
	adds	x17, x15, x12
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x0, x15, x8
	cinc	x15, x15, hs
	mov	w6, #-1                         ; =0xffffffff
	adds	x0, x0, x6
	adc	x15, x15, x26
	asr	x15, x15, #63
	cmn	x15, x16, lsr #63
	cinc	x15, x15, hs
	asr	x1, x15, #63
	lsr	x15, x15, #63
	eor	w15, w15, #0x1
	and	x10, x1, x10
	bic	x11, x11, x1
	orr	x10, x11, x10
	and	x11, x1, x12
	bic	x12, x17, x1
	orr	x17, x12, x11
	and	x8, x1, x8
	bic	x11, x0, x1
	orr	x1, x11, x8
	add	x8, x13, x13, lsl #1
	add	x8, x8, x15
	cmp	x8, x13
	cset	w11, lo
	adds	x12, x9, x10
	cset	w10, hs
	adds	x15, x14, x17
	cset	w0, hs
	adds	x1, x16, x1
	cset	w9, hs
	ldur	x19, [x29, #-192]               ; 8-byte Folded Reload
	ldp	x7, x20, [sp, #224]             ; 16-byte Folded Reload
	extr	x13, x19, x20, #63
	extr	x14, x7, x19, #63
	ldr	x5, [sp, #216]                  ; 8-byte Folded Reload
	extr	x16, x5, x7, #63
	adds	x17, x13, x2
	adc	x2, xzr, x26
	asr	x2, x2, #63
	adds	x3, x2, x14
	cinc	x2, x2, hs
	asr	x2, x2, #63
	adds	x4, x16, x2
	cinc	x2, x2, hs
	adds	x4, x4, x6
	mov	w23, #-1                        ; =0xffffffff
	adc	x2, x2, x26
	asr	x2, x2, #63
	cmn	x2, x5, lsr #63
	mov	x6, x5
	cinc	x2, x2, hs
	asr	x5, x2, #63
	lsr	x2, x2, #63
	eor	w2, w2, #0x1
	and	x13, x5, x13
	bic	x17, x17, x5
	orr	x17, x17, x13
	and	x13, x5, x14
	bic	x14, x3, x5
	orr	x14, x14, x13
	and	x13, x5, x16
	bic	x16, x4, x5
	orr	x16, x16, x13
	add	x13, x20, x20, lsl #1
	add	x13, x13, x2
	cmp	x13, x20
	cset	w2, lo
	adds	x17, x17, x19
	cset	w3, hs
	adds	x14, x14, x7
	cset	w4, hs
	adds	x5, x16, x6
	cset	w6, hs
	adds	x16, x13, #1
	adc	x7, xzr, x26
	adds	x2, x17, x2
	adcs	x17, x14, x3
	adcs	x14, x5, x4
	mrs	x5, NZCV
	asr	x3, x7, #63
	adds	x4, x3, x2
	cinc	x7, x3, hs
	mov	x21, #-4294967295               ; =0xffffffff00000001
	adds	x3, x4, x21
	adc	x4, x7, x26
	asr	x7, x4, #63
	adds	x4, x7, x17
	cinc	x7, x7, hs
	asr	x7, x7, #63
	adds	x19, x7, x14
	cinc	x7, x7, hs
	adds	x19, x19, x23
	adc	x7, x7, x26
	adds	x12, x12, x11
	adcs	x11, x15, x10
	adcs	x10, x1, x0
	mrs	x20, NZCV
	asr	x15, x7, #63
	msr	NZCV, x5
	adcs	xzr, x15, x6
	cinc	x5, x15, hs
	adds	x6, x8, #1
	adc	x15, xzr, x26
	asr	x15, x15, #63
	adds	x0, x15, x12
	cinc	x15, x15, hs
	adds	x0, x0, x21
	mov	x22, #-4294967295               ; =0xffffffff00000001
	adc	x15, x15, x26
	asr	x15, x15, #63
	adds	x1, x15, x11
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x7, x15, x10
	cinc	x21, x15, hs
	adds	x15, x7, x23
	adc	x7, x21, x26
	asr	x7, x7, #63
	msr	NZCV, x20
	adcs	xzr, x7, x9
	cinc	x7, x7, hs
	asr	x9, x7, #63
	cmp	x7, #0
	csel	x24, x8, x6, lt
	asr	x8, x5, #63
	cmp	x5, #0
	csel	x13, x13, x16, lt
	and	x16, x8, x2
	bic	x2, x3, x8
	orr	x16, x2, x16
	and	x17, x8, x17
	bic	x2, x4, x8
	orr	x17, x2, x17
	and	x14, x8, x14
	bic	x8, x19, x8
	orr	x8, x8, x14
	ldp	x14, x2, [sp, #152]             ; 16-byte Folded Reload
	subs	x13, x13, x14
	ngc	x14, xzr
	subs	x16, x16, x2
	ngc	x2, xzr
	adds	x16, x16, x14
	adc	x14, x2, x14
	asr	x14, x14, #63
	ldr	x2, [sp, #176]                  ; 8-byte Folded Reload
	subs	x17, x17, x2
	ngc	x2, xzr
	adds	x17, x14, x17
	adc	x14, x14, x2
	asr	x14, x14, #63
	ldr	x2, [sp, #192]                  ; 8-byte Folded Reload
	subs	x8, x8, x2
	ngc	x2, xzr
	adds	x8, x14, x8
	adc	x14, x14, x2
	asr	x14, x14, #63
	adds	x13, x14, x13
	mov	w2, w14
	adcs	x16, x2, x16
	stp	x13, x16, [x29, #-152]
	and	x12, x9, x12
	bic	x13, x0, x9
	orr	x28, x13, x12
	and	x11, x9, x11
	bic	x12, x1, x9
	orr	x27, x12, x11
	and	x10, x9, x10
	adcs	x11, x17, xzr
	and	x12, x14, #0xffffffff00000001
	adc	x8, x12, x8
	stp	x11, x8, [x29, #-136]
	bic	x8, x15, x9
	stp	x24, x28, [x29, #-184]
	orr	x21, x8, x10
	stp	x27, x21, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	ldp	x12, x13, [sp, #88]             ; 16-byte Folded Reload
	adds	x8, x8, x13
	adcs	x9, x9, x12
	ldp	x12, x13, [sp, #72]             ; 16-byte Folded Reload
	adcs	x10, x10, x13
	adcs	x11, x11, x12
	mrs	x12, NZCV
	adds	x13, x8, #1
	adc	x14, xzr, x26
	asr	x14, x14, #63
	adds	x15, x14, x9
	cinc	x14, x14, hs
	adds	x15, x15, x22
	adc	x14, x14, x26
	asr	x14, x14, #63
	adds	x16, x14, x10
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x17, x14, x11
	cinc	x14, x14, hs
	adds	x17, x17, x23
	adc	x14, x14, x26
	asr	x14, x14, #63
	msr	NZCV, x12
	adcs	xzr, x14, xzr
	cinc	x12, x14, hs
	asr	x14, x12, #63
	cmp	x12, #0
	csel	x25, x8, x13, lt
	and	x8, x14, x9
	bic	x9, x15, x14
	orr	x19, x9, x8
	and	x8, x14, x10
	bic	x9, x16, x14
	orr	x8, x9, x8
	stur	x8, [x29, #-192]                ; 8-byte Folded Spill
	and	x8, x14, x11
	bic	x9, x17, x14
	orr	x8, x9, x8
	str	x8, [sp, #232]                  ; 8-byte Folded Spill
	sub	x0, x29, #120
	ldr	x8, [sp, #200]                  ; 8-byte Folded Reload
	add	x1, x8, #32
	add	x2, x8, #64
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	extr	x12, x9, x8, #63
	extr	x9, x10, x9, #63
	extr	x10, x11, x10, #63
	mov	x13, #-4294967296               ; =0xffffffff00000000
	adds	x13, x12, x13
	adc	x14, xzr, x26
	asr	x14, x14, #63
	adds	x15, x14, x9
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x16, x10, x14
	cinc	x14, x14, hs
	adds	x16, x16, x23
	adc	x14, x14, x26
	asr	x14, x14, #63
	cmn	x14, x11, lsr #63
	cinc	x11, x14, hs
	asr	x14, x11, #63
	lsr	x11, x11, #63
	stp	x24, x28, [x29, #-152]
	eor	w11, w11, #0x1
	orr	x22, x11, x8, lsl #1
	and	x8, x14, x12
	bic	x11, x13, x14
	orr	x24, x11, x8
	and	x8, x14, x9
	bic	x9, x15, x14
	orr	x28, x9, x8
	and	x8, x14, x10
	stp	x27, x21, [x29, #-136]
	bic	x9, x16, x14
	stp	x22, x24, [x29, #-184]
	orr	x21, x9, x8
	stp	x28, x21, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	ldp	x12, x13, [sp, #136]            ; 16-byte Folded Reload
	subs	x8, x12, x8
	ngc	x12, xzr
	subs	x9, x13, x9
	ngc	x13, xzr
	adds	x9, x9, x12
	adc	x12, x13, x12
	asr	x12, x12, #63
	ldr	x13, [sp, #168]                 ; 8-byte Folded Reload
	subs	x10, x13, x10
	ngc	x13, xzr
	adds	x10, x12, x10
	adc	x12, x12, x13
	asr	x12, x12, #63
	ldr	x13, [sp, #184]                 ; 8-byte Folded Reload
	subs	x11, x13, x11
	ngc	x13, xzr
	adds	x11, x12, x11
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x20, x12, x8
	stp	x22, x24, [x29, #-152]
	mov	w8, w12
	stp	x28, x21, [x29, #-136]
	adcs	x24, x8, x9
	adcs	x21, x10, xzr
	ldp	x8, x9, [x29, #-208]            ; 16-byte Folded Reload
	stp	x9, x8, [x29, #-184]
	and	x8, x12, #0xffffffff00000001
	adc	x27, x8, x11
	ldp	x8, x9, [x29, #-224]            ; 16-byte Folded Reload
	stp	x9, x8, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	lsl	x12, x8, #1
	extr	x13, x9, x8, #63
	extr	x9, x10, x9, #63
	extr	x10, x11, x10, #63
	mov	x0, #-4294967296                ; =0xffffffff00000000
	adds	x14, x13, x0
	adc	x15, xzr, x26
	asr	x15, x15, #63
	adds	x16, x15, x9
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x17, x10, x15
	cinc	x15, x15, hs
	adds	x17, x17, x23
	adc	x15, x15, x26
	asr	x15, x15, #63
	cmn	x15, x11, lsr #63
	cinc	x11, x15, hs
	asr	x15, x11, #63
	lsr	x11, x11, #63
	eor	w11, w11, #0x1
	bfi	x11, x8, #1, #63
	and	x8, x15, x13
	bic	x13, x14, x15
	orr	x8, x13, x8
	and	x9, x15, x9
	bic	x13, x16, x15
	orr	x9, x13, x9
	and	x10, x15, x10
	bic	x13, x17, x15
	orr	x10, x13, x10
	extr	x12, x8, x12, #63
	extr	x8, x9, x8, #63
	extr	x9, x10, x9, #63
	adds	x13, x12, x0
	adc	x14, xzr, x26
	asr	x14, x14, #63
	adds	x15, x14, x8
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x16, x9, x14
	cinc	x14, x14, hs
	adds	x16, x16, x23
	adc	x14, x14, x26
	asr	x14, x14, #63
	cmn	x14, x10, lsr #63
	ldr	x17, [sp, #208]                 ; 8-byte Folded Reload
	stp	x20, x24, [x17]
	cinc	x10, x14, hs
	asr	x14, x10, #63
	stp	x21, x27, [x17, #16]
	lsr	x10, x10, #63
	stp	x25, x19, [x17, #32]
	eor	w10, w10, #0x1
	orr	x10, x10, x11, lsl #1
	and	x11, x14, x12
	bic	x12, x13, x14
	orr	x11, x12, x11
	and	x8, x14, x8
	bic	x12, x15, x14
	orr	x8, x12, x8
	and	x9, x14, x9
	ldur	x13, [x29, #-192]               ; 8-byte Folded Reload
	ldr	x12, [sp, #232]                 ; 8-byte Folded Reload
	stp	x13, x12, [x17, #48]
	bic	x12, x16, x14
	stp	x10, x11, [x17, #64]
	orr	x9, x12, x9
	stp	x8, x9, [x17, #80]
	ldp	x29, x30, [sp, #464]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #448]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #432]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #416]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #400]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #384]            ; 16-byte Folded Reload
	add	sp, sp, #480
	ret
	.loh AdrpAdd	Lloh8, Lloh9
	.loh AdrpAdd	Lloh6, Lloh7
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn108
_mk_fn108:                              ; @mk_fn108
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-96]!           ; 16-byte Folded Spill
	stp	x26, x25, [sp, #16]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #32]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #48]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #64]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	sub	sp, sp, #544
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	mov	x21, x2
	mov	x20, x1
	stur	x0, [x29, #-240]                ; 8-byte Folded Spill
	sub	x0, x29, #120
	bl	_mk_fn92
	ldp	x19, x26, [x29, #-120]
	ldp	x24, x23, [x29, #-104]
	sub	x0, x29, #120
	add	x1, x20, #32
	add	x2, x21, #32
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x9, x8, [sp, #320]              ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x9, x8, [sp, #336]              ; 16-byte Folded Spill
	sub	x0, x29, #120
	add	x1, x20, #64
	add	x2, x21, #64
	bl	_mk_fn92
	ldp	x4, x0, [x29, #-120]
	extr	x8, x0, x4, #63
	ldp	x27, x7, [x29, #-104]
	extr	x9, x27, x0, #63
	stur	x0, [x29, #-192]                ; 8-byte Folded Spill
	extr	x10, x7, x27, #63
	mov	x11, #-4294967296               ; =0xffffffff00000000
	adds	x11, x8, x11
	mov	x2, #-1                         ; =0xffffffffffffffff
	adc	x12, xzr, x2
	asr	x12, x12, #63
	adds	x13, x12, x9
	cinc	x12, x12, hs
	asr	x12, x12, #63
	adds	x14, x10, x12
	cinc	x12, x12, hs
	mov	w15, #-1                        ; =0xffffffff
	adds	x14, x14, x15
	mov	w3, #-1                         ; =0xffffffff
	adc	x12, x12, x2
	asr	x12, x12, #63
	cmn	x12, x7, lsr #63
	cinc	x12, x12, hs
	asr	x15, x12, #63
	lsr	x12, x12, #63
	eor	w12, w12, #0x1
	and	x8, x15, x8
	bic	x11, x11, x15
	orr	x8, x11, x8
	and	x9, x15, x9
	bic	x11, x13, x15
	orr	x9, x11, x9
	and	x10, x15, x10
	bic	x11, x14, x15
	orr	x10, x11, x10
	add	x11, x4, x4, lsl #1
	add	x11, x11, x12
	cmp	x11, x4
	stp	x27, x4, [x29, #-208]           ; 16-byte Folded Spill
	cset	w12, lo
	adds	x8, x8, x0
	cset	w13, hs
	adds	x9, x9, x27
	cset	w14, hs
	adds	x10, x10, x7
	stur	x7, [x29, #-216]                ; 8-byte Folded Spill
	cset	w15, hs
	adds	x16, x11, #1
	adc	x17, xzr, x2
	adds	x8, x8, x12
	adcs	x9, x9, x13
	adcs	x10, x10, x14
	mrs	x12, NZCV
	asr	x13, x17, #63
	adds	x14, x13, x8
	cinc	x13, x13, hs
	mov	x17, #-4294967295               ; =0xffffffff00000001
	adds	x14, x14, x17
	adc	x13, x13, x2
	asr	x13, x13, #63
	adds	x17, x13, x9
	cinc	x13, x13, hs
	asr	x13, x13, #63
	adds	x0, x13, x10
	cinc	x13, x13, hs
	adds	x0, x0, x3
	mov	w22, #-1                        ; =0xffffffff
	adc	x13, x13, x2
	ldp	x30, x3, [x21]
	str	x30, [sp, #88]                  ; 8-byte Folded Spill
	ldp	x1, x2, [x21, #16]
	stp	x1, x3, [sp, #64]               ; 16-byte Folded Spill
	str	x2, [sp, #56]                   ; 8-byte Folded Spill
	ldp	x5, x6, [x21, #32]
	stp	x6, x5, [sp, #280]              ; 16-byte Folded Spill
	ldp	x25, x28, [x21, #48]
	stp	x28, x25, [sp, #264]            ; 16-byte Folded Spill
	asr	x13, x13, #63
	msr	NZCV, x12
	adcs	xzr, x13, x15
	cinc	x12, x13, hs
	asr	x13, x12, #63
	cmp	x12, #0
	csel	x12, x11, x16, lt
	and	x8, x13, x8
	bic	x11, x14, x13
	orr	x14, x11, x8
	stp	x12, x14, [sp, #352]            ; 16-byte Folded Spill
	and	x8, x13, x9
	bic	x9, x17, x13
	orr	x11, x9, x8
	and	x8, x13, x10
	bic	x9, x0, x13
	orr	x8, x9, x8
	stp	x11, x8, [x29, #-256]           ; 16-byte Folded Spill
	stur	x19, [x29, #-224]               ; 8-byte Folded Spill
	adds	x9, x12, x19
	stp	x26, x24, [sp, #296]            ; 16-byte Folded Spill
	adcs	x13, x14, x26
	stp	x9, x13, [sp, #240]             ; 16-byte Folded Spill
	adcs	x11, x11, x24
	str	x23, [sp, #312]                 ; 8-byte Folded Spill
	adcs	x10, x8, x23
	stp	x11, x10, [sp, #208]            ; 16-byte Folded Spill
	mrs	x12, NZCV
	adds	x8, x9, #1
	str	x8, [sp, #256]                  ; 8-byte Folded Spill
	mov	x14, #-1                        ; =0xffffffffffffffff
	adc	x8, xzr, x14
	asr	x8, x8, #63
	adds	x9, x8, x13
	cinc	x8, x8, hs
	mov	x17, #-4294967295               ; =0xffffffff00000001
	adds	x9, x9, x17
	str	x9, [sp, #232]                  ; 8-byte Folded Spill
	adc	x8, x8, x14
	asr	x8, x8, #63
	adds	x9, x8, x11
	str	x9, [sp, #224]                  ; 8-byte Folded Spill
	cinc	x8, x8, hs
	asr	x8, x8, #63
	adds	x9, x8, x10
	cinc	x8, x8, hs
	adds	x9, x9, x22
	str	x9, [sp, #200]                  ; 8-byte Folded Spill
	adc	x8, x8, x14
	mov	x22, #-1                        ; =0xffffffffffffffff
	adds	x9, x4, x19
	stur	x9, [x29, #-232]                ; 8-byte Folded Spill
	asr	x13, x8, #63
	ldur	x8, [x29, #-192]                ; 8-byte Folded Reload
	adcs	x19, x8, x26
	str	x19, [sp, #144]                 ; 8-byte Folded Spill
	adcs	x27, x27, x24
	adcs	x24, x7, x23
	str	x24, [sp, #120]                 ; 8-byte Folded Spill
	mrs	x8, NZCV
	stp	x8, x27, [sp, #96]              ; 16-byte Folded Spill
	adds	x11, x5, x30
	adcs	x10, x6, x3
	adcs	x9, x25, x1
	adcs	x8, x28, x2
	mrs	x16, NZCV
	msr	NZCV, x12
	adcs	xzr, x13, xzr
	cinc	x12, x13, hs
	str	x12, [sp, #160]                 ; 8-byte Folded Spill
	adds	x15, x11, #1
	adc	x12, xzr, x22
	asr	x12, x12, #63
	adds	x13, x12, x10
	cinc	x14, x12, hs
	adds	x23, x13, x17
	mov	x7, #-4294967295                ; =0xffffffff00000001
	adc	x13, x14, x22
	asr	x14, x13, #63
	adds	x13, x14, x9
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x17, x14, x8
	cinc	x0, x14, hs
	mov	w12, #-1                        ; =0xffffffff
	adds	x14, x17, x12
	adc	x17, x0, x22
	asr	x17, x17, #63
	ldp	x4, x28, [x20]
	str	x4, [sp, #32]                   ; 8-byte Folded Spill
	ldp	x25, x26, [x20, #16]
	ldp	x0, x1, [x20, #32]
	stp	x1, x0, [sp, #184]              ; 16-byte Folded Spill
	ldp	x2, x3, [x20, #48]
	stp	x3, x2, [sp, #168]              ; 16-byte Folded Spill
	adds	x0, x0, x4
	adcs	x1, x1, x28
	adcs	x2, x2, x25
	adcs	x3, x3, x26
	mrs	x4, NZCV
	msr	NZCV, x16
	adcs	xzr, x17, xzr
	cinc	x16, x17, hs
	adds	x17, x0, #1
	adc	x5, xzr, x22
	asr	x5, x5, #63
	adds	x6, x5, x1
	cinc	x5, x5, hs
	adds	x6, x6, x7
	adc	x5, x5, x22
	asr	x5, x5, #63
	adds	x7, x5, x2
	cinc	x5, x5, hs
	asr	x5, x5, #63
	adds	x30, x5, x3
	cinc	x5, x5, hs
	adds	x30, x30, x12
	adc	x5, x5, x22
	asr	x5, x5, #63
	msr	NZCV, x4
	adcs	xzr, x5, xzr
	cinc	x4, x5, hs
	asr	x5, x4, #63
	and	x1, x5, x1
	bic	x6, x6, x5
	orr	x1, x6, x1
	and	x2, x5, x2
	bic	x6, x7, x5
	orr	x2, x6, x2
	and	x3, x5, x3
	bic	x5, x30, x5
	orr	x3, x5, x3
	cmp	x4, #0
	csel	x17, x0, x17, lt
	cmp	x16, #0
	csel	x11, x11, x15, lt
	stp	x17, x1, [x29, #-152]
	asr	x15, x16, #63
	and	x10, x15, x10
	bic	x12, x23, x15
	orr	x10, x12, x10
	and	x9, x15, x9
	bic	x12, x13, x15
	orr	x9, x12, x9
	stp	x2, x3, [x29, #-136]
	and	x8, x15, x8
	bic	x12, x14, x15
	stp	x11, x10, [x29, #-184]
	orr	x8, x12, x8
	stp	x9, x8, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x8, x9, [x21, #64]
	ldp	x12, x13, [x21, #80]
	ldur	x10, [x29, #-232]               ; 8-byte Folded Reload
	adds	x10, x10, #1
	str	x10, [sp, #152]                 ; 8-byte Folded Spill
	adc	x10, xzr, x22
	asr	x10, x10, #63
	adds	x11, x10, x19
	cinc	x10, x10, hs
	mov	x2, #-4294967295                ; =0xffffffff00000001
	adds	x11, x11, x2
	str	x11, [sp, #136]                 ; 8-byte Folded Spill
	adc	x10, x10, x22
	asr	x10, x10, #63
	adds	x11, x10, x27
	str	x11, [sp, #128]                 ; 8-byte Folded Spill
	cinc	x10, x10, hs
	asr	x10, x10, #63
	adds	x11, x10, x24
	cinc	x10, x10, hs
	mov	w15, #-1                        ; =0xffffffff
	adds	x11, x11, x15
	str	x11, [sp, #112]                 ; 8-byte Folded Spill
	adc	x10, x10, x22
	ldp	x11, x5, [sp, #88]              ; 16-byte Folded Reload
	adds	x14, x8, x11
	ldr	x11, [sp, #72]                  ; 8-byte Folded Reload
	adcs	x4, x9, x11
	ldr	x11, [sp, #64]                  ; 8-byte Folded Reload
	adcs	x3, x12, x11
	stp	x4, x3, [sp, #40]               ; 16-byte Folded Spill
	ldr	x11, [sp, #56]                  ; 8-byte Folded Reload
	adcs	x27, x13, x11
	mrs	x11, NZCV
	ldp	x16, x17, [x20, #64]
	ldp	x0, x1, [x20, #80]
	asr	x10, x10, #63
	msr	NZCV, x5
	adcs	xzr, x10, xzr
	cinc	x10, x10, hs
	str	x10, [sp, #96]                  ; 8-byte Folded Spill
	adds	x10, x14, #1
	stp	x14, x10, [sp, #80]             ; 16-byte Folded Spill
	adc	x10, xzr, x22
	asr	x10, x10, #63
	adds	x14, x10, x4
	cinc	x10, x10, hs
	adds	x14, x14, x2
	str	x14, [sp, #72]                  ; 8-byte Folded Spill
	adc	x10, x10, x22
	asr	x10, x10, #63
	adds	x14, x10, x3
	str	x14, [sp, #64]                  ; 8-byte Folded Spill
	cinc	x10, x10, hs
	asr	x10, x10, #63
	adds	x14, x10, x27
	cinc	x10, x10, hs
	adds	x14, x14, x15
	str	x14, [sp, #56]                  ; 8-byte Folded Spill
	mov	w15, #-1                        ; =0xffffffff
	adc	x10, x10, x22
	ldr	x14, [sp, #32]                  ; 8-byte Folded Reload
	adds	x20, x16, x14
	adcs	x28, x17, x28
	adcs	x21, x0, x25
	adcs	x24, x1, x26
	mrs	x14, NZCV
	asr	x10, x10, #63
	msr	NZCV, x11
	adcs	xzr, x10, xzr
	cinc	x25, x10, hs
	adds	x10, x20, #1
	str	x10, [sp, #32]                  ; 8-byte Folded Spill
	adc	x10, xzr, x22
	asr	x10, x10, #63
	adds	x11, x10, x28
	cinc	x10, x10, hs
	adds	x23, x11, x2
	mov	x3, #-4294967295                ; =0xffffffff00000001
	adc	x10, x10, x22
	asr	x10, x10, #63
	adds	x11, x10, x21
	str	x11, [sp, #24]                  ; 8-byte Folded Spill
	cinc	x10, x10, hs
	asr	x10, x10, #63
	adds	x11, x10, x24
	cinc	x10, x10, hs
	adds	x11, x11, x15
	str	x11, [sp, #16]                  ; 8-byte Folded Spill
	mov	w5, #-1                         ; =0xffffffff
	adc	x15, x10, x22
	ldr	x10, [sp, #288]                 ; 8-byte Folded Reload
	adds	x11, x8, x10
	ldr	x8, [sp, #280]                  ; 8-byte Folded Reload
	adcs	x10, x9, x8
	ldr	x8, [sp, #272]                  ; 8-byte Folded Reload
	adcs	x9, x12, x8
	ldr	x8, [sp, #264]                  ; 8-byte Folded Reload
	adcs	x8, x13, x8
	mrs	x2, NZCV
	asr	x12, x15, #63
	msr	NZCV, x14
	adcs	xzr, x12, xzr
	cinc	x19, x12, hs
	adds	x12, x11, #1
	adc	x13, xzr, x22
	asr	x13, x13, #63
	adds	x14, x13, x10
	cinc	x15, x13, hs
	adds	x13, x14, x3
	mov	x7, #-4294967295                ; =0xffffffff00000001
	adc	x14, x15, x22
	asr	x15, x14, #63
	adds	x14, x15, x9
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x3, x15, x8
	cinc	x4, x15, hs
	adds	x15, x3, x5
	mov	w30, #-1                        ; =0xffffffff
	adc	x3, x4, x22
	ldr	x4, [sp, #192]                  ; 8-byte Folded Reload
	adds	x4, x16, x4
	ldr	x16, [sp, #184]                 ; 8-byte Folded Reload
	adcs	x17, x17, x16
	ldr	x16, [sp, #176]                 ; 8-byte Folded Reload
	adcs	x0, x0, x16
	ldr	x16, [sp, #168]                 ; 8-byte Folded Reload
	adcs	x16, x1, x16
	mrs	x1, NZCV
	asr	x3, x3, #63
	msr	NZCV, x2
	adcs	xzr, x3, xzr
	cinc	x2, x3, hs
	adds	x3, x4, #1
	adc	x5, xzr, x22
	asr	x5, x5, #63
	adds	x6, x5, x17
	cinc	x5, x5, hs
	adds	x6, x6, x7
	adc	x5, x5, x22
	asr	x5, x5, #63
	adds	x7, x5, x0
	cinc	x5, x5, hs
	asr	x5, x5, #63
	adds	x26, x5, x16
	cinc	x5, x5, hs
	adds	x26, x26, x30
	adc	x5, x5, x22
	asr	x5, x5, #63
	msr	NZCV, x1
	adcs	xzr, x5, xzr
	cinc	x1, x5, hs
	asr	x5, x1, #63
	and	x17, x5, x17
	bic	x6, x6, x5
	orr	x17, x6, x17
	cmp	x1, #0
	csel	x1, x4, x3, lt
	stp	x1, x17, [x29, #-152]
	and	x17, x5, x0
	bic	x0, x7, x5
	orr	x17, x0, x17
	and	x16, x5, x16
	bic	x0, x26, x5
	orr	x16, x0, x16
	stp	x17, x16, [x29, #-136]
	cmp	x2, #0
	csel	x11, x11, x12, lt
	asr	x12, x2, #63
	and	x10, x12, x10
	bic	x13, x13, x12
	orr	x10, x13, x10
	and	x9, x12, x9
	bic	x13, x14, x12
	orr	x9, x13, x9
	and	x8, x12, x8
	bic	x12, x15, x12
	orr	x8, x12, x8
	stp	x11, x10, [x29, #-184]
	ldp	x11, x10, [x29, #-120]
	stp	x11, x10, [sp, #168]            ; 16-byte Folded Spill
	stp	x9, x8, [x29, #-168]
	ldp	x9, x8, [x29, #-104]
	stp	x9, x8, [sp, #184]              ; 16-byte Folded Spill
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x9, x8, [sp, #272]              ; 16-byte Folded Spill
	asr	x8, x19, #63
	and	x9, x8, x28
	bic	x10, x23, x8
	orr	x9, x10, x9
	ldp	x11, x10, [x29, #-104]
	str	x11, [sp, #264]                 ; 8-byte Folded Spill
	str	x10, [sp, #288]                 ; 8-byte Folded Spill
	and	x10, x8, x21
	ldp	x12, x11, [sp, #16]             ; 16-byte Folded Reload
	bic	x11, x11, x8
	orr	x10, x11, x10
	and	x11, x8, x24
	bic	x8, x12, x8
	orr	x8, x8, x11
	cmp	x19, #0
	ldr	x11, [sp, #32]                  ; 8-byte Folded Reload
	csel	x11, x20, x11, lt
	stp	x11, x9, [x29, #-152]
	asr	x9, x25, #63
	cmp	x25, #0
	ldp	x12, x11, [sp, #80]             ; 16-byte Folded Reload
	csel	x11, x12, x11, lt
	ldr	x12, [sp, #40]                  ; 8-byte Folded Reload
	and	x12, x9, x12
	stp	x10, x8, [x29, #-136]
	ldr	x8, [sp, #72]                   ; 8-byte Folded Reload
	bic	x8, x8, x9
	orr	x8, x8, x12
	ldr	x10, [sp, #48]                  ; 8-byte Folded Reload
	and	x10, x9, x10
	ldr	x12, [sp, #64]                  ; 8-byte Folded Reload
	bic	x12, x12, x9
	stp	x11, x8, [x29, #-184]
	orr	x8, x12, x10
	and	x10, x9, x27
	ldr	x11, [sp, #56]                  ; 8-byte Folded Reload
	bic	x9, x11, x9
	orr	x9, x9, x10
	stp	x8, x9, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	ldr	x27, [sp, #96]                  ; 8-byte Folded Reload
	asr	x12, x27, #63
	ldp	x14, x13, [sp, #136]            ; 16-byte Folded Reload
	and	x13, x12, x13
	bic	x14, x14, x12
	orr	x13, x14, x13
	ldp	x14, x16, [sp, #104]            ; 16-byte Folded Reload
	and	x14, x12, x14
	ldr	x15, [sp, #128]                 ; 8-byte Folded Reload
	bic	x15, x15, x12
	orr	x14, x15, x14
	ldr	x15, [sp, #120]                 ; 8-byte Folded Reload
	and	x15, x12, x15
	bic	x12, x16, x12
	orr	x12, x12, x15
	cmp	x27, #0
	ldur	x15, [x29, #-232]               ; 8-byte Folded Reload
	ldr	x16, [sp, #152]                 ; 8-byte Folded Reload
	csel	x15, x15, x16, lt
	subs	x8, x8, x15
	ngc	x15, xzr
	subs	x9, x9, x13
	ngc	x13, xzr
	adds	x9, x9, x15
	adc	x13, x13, x15
	asr	x13, x13, #63
	subs	x10, x10, x14
	ngc	x14, xzr
	adds	x10, x13, x10
	adc	x13, x13, x14
	asr	x13, x13, #63
	subs	x11, x11, x12
	ngc	x12, xzr
	adds	x11, x13, x11
	adc	x12, x13, x12
	asr	x12, x12, #63
	adds	x19, x12, x8
	mov	w8, w12
	ldp	x14, x13, [x29, #-200]          ; 16-byte Folded Reload
	stp	x14, x13, [x29, #-152]
	adcs	x26, x8, x9
	adcs	x23, x10, xzr
	and	x8, x12, #0xffffffff00000001
	ldp	x9, x10, [x29, #-216]           ; 16-byte Folded Reload
	stp	x10, x9, [x29, #-136]
Lloh10:
	adrp	x20, l_constinit.10@PAGE
Lloh11:
	add	x20, x20, l_constinit.10@PAGEOFF
	adc	x24, x8, x11
	sub	x0, x29, #120
	sub	x2, x29, #152
	mov	x1, x20
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	subs	x8, x19, x8
	ngc	x12, xzr
	subs	x9, x26, x9
	ngc	x13, xzr
	adds	x9, x9, x12
	adc	x12, x13, x12
	asr	x12, x12, #63
	subs	x10, x23, x10
	ngc	x13, xzr
	adds	x10, x12, x10
	adc	x12, x12, x13
	asr	x12, x12, #63
	subs	x11, x24, x11
	ngc	x13, xzr
	adds	x11, x12, x11
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x8, x12, x8
	mov	w13, w12
	adcs	x9, x13, x9
	adcs	x10, x10, xzr
	and	x12, x12, #0xffffffff00000001
	adc	x11, x12, x11
	extr	x12, x9, x8, #63
	extr	x13, x10, x9, #63
	extr	x14, x11, x10, #63
	mov	x15, #-4294967296               ; =0xffffffff00000000
	adds	x15, x12, x15
	adc	x16, xzr, x22
	asr	x16, x16, #63
	adds	x17, x16, x13
	cinc	x16, x16, hs
	asr	x16, x16, #63
	adds	x0, x16, x14
	cinc	x16, x16, hs
	mov	w1, #-1                         ; =0xffffffff
	adds	x0, x0, x1
	adc	x16, x16, x22
	asr	x16, x16, #63
	cmn	x16, x11, lsr #63
	cinc	x16, x16, hs
	asr	x1, x16, #63
	lsr	x16, x16, #63
	eor	w16, w16, #0x1
	and	x12, x1, x12
	bic	x15, x15, x1
	orr	x12, x15, x12
	and	x13, x1, x13
	bic	x15, x17, x1
	orr	x13, x15, x13
	and	x14, x1, x14
	bic	x15, x0, x1
	orr	x14, x15, x14
	add	x15, x8, x8, lsl #1
	add	x21, x15, x16
	cmp	x21, x8
	cset	w8, lo
	str	x8, [sp, #104]                  ; 8-byte Folded Spill
	adds	x8, x9, x12
	str	x8, [sp, #96]                   ; 8-byte Folded Spill
	cset	w8, hs
	str	x8, [sp, #128]                  ; 8-byte Folded Spill
	stp	x19, x26, [x29, #-152]
	adds	x19, x10, x13
	cset	w25, hs
	adds	x28, x11, x14
	stp	x23, x24, [x29, #-136]
	cset	w8, hs
	str	x8, [sp, #136]                  ; 8-byte Folded Spill
	sub	x0, x29, #120
	sub	x2, x29, #152
	mov	x1, x20
	bl	_mk_fn92
	ldr	x10, [sp, #160]                 ; 8-byte Folded Reload
	cmp	x10, #0
	ldr	x8, [sp, #256]                  ; 8-byte Folded Reload
	ldp	x11, x9, [sp, #232]             ; 16-byte Folded Reload
	csel	x8, x9, x8, lt
	asr	x9, x10, #63
	ldr	x10, [sp, #248]                 ; 8-byte Folded Reload
	and	x10, x9, x10
	bic	x11, x11, x9
	orr	x10, x11, x10
	ldp	x13, x11, [sp, #200]            ; 16-byte Folded Reload
	and	x11, x9, x11
	ldr	x12, [sp, #224]                 ; 8-byte Folded Reload
	bic	x12, x12, x9
	orr	x11, x12, x11
	ldr	x12, [sp, #216]                 ; 8-byte Folded Reload
	and	x12, x9, x12
	bic	x9, x13, x9
	orr	x9, x9, x12
	ldp	x12, x13, [x29, #-120]
	subs	x8, x12, x8
	ngc	x12, xzr
	subs	x10, x13, x10
	ngc	x13, xzr
	adds	x10, x10, x12
	adc	x12, x13, x12
	ldp	x13, x14, [x29, #-104]
	subs	x11, x13, x11
	asr	x12, x12, #63
	ngc	x13, xzr
	adds	x11, x12, x11
	adc	x12, x12, x13
	subs	x9, x14, x9
	asr	x12, x12, #63
	ngc	x13, xzr
	adds	x9, x12, x9
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x8, x12, x8
	mov	w13, w12
	adcs	x13, x13, x10
	adcs	x14, x11, xzr
	and	x10, x12, #0xffffffff00000001
	adc	x15, x10, x9
	extr	x9, x13, x8, #63
	mov	x2, #-4294967296                ; =0xffffffff00000000
	adds	x10, x9, x2
	adc	x11, xzr, x22
	asr	x11, x11, #63
	extr	x12, x14, x13, #63
	adds	x16, x11, x12
	cinc	x11, x11, hs
	extr	x17, x15, x14, #63
	asr	x11, x11, #63
	adds	x0, x11, x17
	cinc	x11, x11, hs
	mov	w5, #-1                         ; =0xffffffff
	adds	x0, x0, x5
	adc	x11, x11, x22
	asr	x11, x11, #63
	cmn	x11, x15, lsr #63
	cinc	x11, x11, hs
	asr	x1, x11, #63
	and	x9, x1, x9
	bic	x10, x10, x1
	orr	x9, x10, x9
	and	x10, x1, x12
	bic	x12, x16, x1
	orr	x12, x12, x10
	and	x10, x1, x17
	bic	x16, x0, x1
	orr	x16, x16, x10
	lsr	x10, x11, #63
	eor	w10, w10, #0x1
	add	x11, x8, x8, lsl #1
	add	x24, x11, x10
	cmp	x24, x8
	str	x24, [sp, #152]                 ; 8-byte Folded Spill
	cset	w10, lo
	adds	x11, x13, x9
	cset	w9, hs
	adds	x12, x14, x12
	cset	w13, hs
	adds	x14, x15, x16
	cset	w8, hs
	ldp	x7, x27, [sp, #296]             ; 16-byte Folded Reload
	ldur	x17, [x29, #-224]               ; 8-byte Folded Reload
	extr	x15, x7, x17, #63
	adds	x16, x15, x2
	extr	x0, x27, x7, #63
	adc	x1, xzr, x22
	asr	x1, x1, #63
	adds	x2, x1, x0
	cinc	x1, x1, hs
	asr	x1, x1, #63
	ldr	x26, [sp, #312]                 ; 8-byte Folded Reload
	extr	x3, x26, x27, #63
	adds	x4, x3, x1
	cinc	x1, x1, hs
	adds	x4, x4, x5
	mov	w20, #-1                        ; =0xffffffff
	adc	x1, x1, x22
	asr	x1, x1, #63
	cmn	x1, x26, lsr #63
	cinc	x1, x1, hs
	asr	x5, x1, #63
	and	x15, x5, x15
	bic	x16, x16, x5
	orr	x15, x16, x15
	and	x16, x5, x0
	bic	x0, x2, x5
	orr	x0, x0, x16
	and	x16, x5, x3
	bic	x2, x4, x5
	orr	x2, x2, x16
	lsr	x16, x1, #63
	eor	w16, w16, #0x1
	add	x1, x17, x17, lsl #1
	add	x5, x1, x16
	cmp	x5, x17
	str	x5, [sp, #256]                  ; 8-byte Folded Spill
	cset	w1, lo
	adds	x15, x15, x7
	mov	x16, x7
	cset	w3, hs
	adds	x0, x0, x27
	cset	w4, hs
	adds	x2, x2, x26
	cset	w7, hs
	adds	x17, x5, #1
	stur	x17, [x29, #-232]               ; 8-byte Folded Spill
	adc	x5, xzr, x22
	adds	x17, x15, x1
	str	x17, [sp, #248]                 ; 8-byte Folded Spill
	adcs	x3, x0, x3
	adcs	x2, x2, x4
	stp	x3, x2, [sp, #216]              ; 16-byte Folded Spill
	mrs	x15, NZCV
	asr	x0, x5, #63
	adds	x1, x0, x17
	cinc	x0, x0, hs
	mov	x17, #-4294967295               ; =0xffffffff00000001
	adds	x1, x1, x17
	str	x1, [sp, #240]                  ; 8-byte Folded Spill
	adc	x0, x0, x22
	asr	x0, x0, #63
	adds	x1, x0, x3
	str	x1, [sp, #232]                  ; 8-byte Folded Spill
	cinc	x0, x0, hs
	asr	x0, x0, #63
	adds	x1, x0, x2
	cinc	x0, x0, hs
	adds	x1, x1, x20
	str	x1, [sp, #208]                  ; 8-byte Folded Spill
	adc	x0, x0, x22
	adds	x5, x11, x10
	str	x5, [sp, #144]                  ; 8-byte Folded Spill
	adcs	x2, x12, x9
	adcs	x1, x14, x13
	stp	x2, x1, [sp, #112]              ; 16-byte Folded Spill
	mrs	x9, NZCV
	ldp	x11, x10, [sp, #96]             ; 16-byte Folded Reload
	adds	x10, x11, x10
	ldr	x11, [sp, #128]                 ; 8-byte Folded Reload
	adcs	x11, x19, x11
	adcs	x12, x28, x25
	mrs	x13, NZCV
	asr	x14, x0, #63
	msr	NZCV, x15
	adcs	xzr, x14, x7
	cinc	x14, x14, hs
	str	x14, [sp, #200]                 ; 8-byte Folded Spill
	adds	x15, x21, #1
	adc	x14, xzr, x22
	asr	x14, x14, #63
	adds	x0, x14, x10
	cinc	x14, x14, hs
	adds	x0, x0, x17
	adc	x14, x14, x22
	asr	x14, x14, #63
	adds	x3, x14, x11
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x4, x14, x12
	cinc	x14, x14, hs
	adds	x4, x4, x20
	adc	x14, x14, x22
	asr	x14, x14, #63
	msr	NZCV, x13
	ldr	x13, [sp, #136]                 ; 8-byte Folded Reload
	adcs	xzr, x14, x13
	cinc	x13, x14, hs
	asr	x14, x13, #63
	and	x10, x14, x10
	bic	x0, x0, x14
	orr	x6, x0, x10
	and	x10, x14, x11
	bic	x11, x3, x14
	orr	x17, x11, x10
	stp	x6, x17, [sp, #8]               ; 16-byte Folded Spill
	and	x10, x14, x12
	bic	x11, x4, x14
	orr	x14, x11, x10
	str	x14, [sp, #24]                  ; 8-byte Folded Spill
	cmp	x13, #0
	csel	x30, x21, x15, lt
	adds	x10, x24, #1
	str	x10, [sp, #160]                 ; 8-byte Folded Spill
	adc	x10, xzr, x22
	asr	x10, x10, #63
	adds	x11, x10, x5
	cinc	x10, x10, hs
	mov	x13, #-4294967295               ; =0xffffffff00000001
	adds	x11, x11, x13
	str	x11, [sp, #136]                 ; 8-byte Folded Spill
	adc	x10, x10, x22
	asr	x10, x10, #63
	adds	x11, x10, x2
	str	x11, [sp, #128]                 ; 8-byte Folded Spill
	cinc	x10, x10, hs
	asr	x10, x10, #63
	adds	x11, x10, x1
	cinc	x10, x10, hs
	mov	w12, #-1                        ; =0xffffffff
	adds	x11, x11, x12
	str	x11, [sp, #104]                 ; 8-byte Folded Spill
	adc	x10, x10, x22
	asr	x10, x10, #63
	ldp	x0, x1, [sp, #320]              ; 16-byte Folded Reload
	adds	x15, x30, x0
	adcs	x5, x6, x1
	stp	x5, x15, [sp, #72]              ; 16-byte Folded Spill
	ldp	x3, x7, [sp, #336]              ; 16-byte Folded Reload
	adcs	x4, x17, x3
	adcs	x17, x14, x7
	stp	x4, x17, [sp, #40]              ; 16-byte Folded Spill
	mrs	x11, NZCV
	msr	NZCV, x9
	adcs	xzr, x10, x8
	cinc	x9, x10, hs
	adds	x8, x15, #1
	stp	x8, x9, [sp, #88]               ; 16-byte Folded Spill
	adc	x8, xzr, x22
	asr	x8, x8, #63
	adds	x9, x8, x5
	cinc	x8, x8, hs
	adds	x9, x9, x13
	str	x9, [sp, #64]                   ; 8-byte Folded Spill
	adc	x8, x8, x22
	asr	x8, x8, #63
	adds	x9, x8, x4
	str	x9, [sp, #56]                   ; 8-byte Folded Spill
	cinc	x8, x8, hs
	asr	x8, x8, #63
	adds	x9, x8, x17
	cinc	x8, x8, hs
	adds	x9, x9, x12
	str	x9, [sp, #32]                   ; 8-byte Folded Spill
	mov	w5, #-1                         ; =0xffffffff
	adc	x8, x8, x22
	ldur	x9, [x29, #-200]                ; 8-byte Folded Reload
	adds	x19, x9, x0
	ldur	x9, [x29, #-192]                ; 8-byte Folded Reload
	adcs	x24, x9, x1
	mov	x6, x1
	ldur	x9, [x29, #-208]                ; 8-byte Folded Reload
	adcs	x21, x9, x3
	ldur	x9, [x29, #-216]                ; 8-byte Folded Reload
	adcs	x20, x9, x7
	mrs	x12, NZCV
	asr	x8, x8, #63
	msr	NZCV, x11
	adcs	xzr, x8, xzr
	cinc	x23, x8, hs
	adds	x25, x19, #1
	adc	x8, xzr, x22
	asr	x8, x8, #63
	adds	x10, x8, x24
	cinc	x8, x8, hs
	adds	x28, x10, x13
	adc	x8, x8, x22
	asr	x8, x8, #63
	adds	x2, x8, x21
	cinc	x8, x8, hs
	asr	x8, x8, #63
	adds	x10, x8, x20
	cinc	x8, x8, hs
	adds	x1, x10, x5
	adc	x8, x8, x22
	ldur	x9, [x29, #-224]                ; 8-byte Folded Reload
	adds	x14, x0, x9
	adcs	x9, x6, x16
	adcs	x10, x3, x27
	adcs	x11, x7, x26
	mrs	x15, NZCV
	asr	x8, x8, #63
	msr	NZCV, x12
	adcs	xzr, x8, xzr
	cinc	x17, x8, hs
	adds	x16, x14, #1
	adc	x4, xzr, x22
	asr	x4, x4, #63
	adds	x8, x4, x9
	cinc	x4, x4, hs
	adds	x13, x8, x13
	adc	x4, x4, x22
	asr	x4, x4, #63
	adds	x12, x4, x10
	cinc	x4, x4, hs
	asr	x4, x4, #63
	adds	x8, x4, x11
	cinc	x4, x4, hs
	adds	x8, x8, x5
	adc	x4, x4, x22
	asr	x4, x4, #63
	msr	NZCV, x15
	adcs	xzr, x4, xzr
	cinc	x15, x4, hs
	asr	x4, x15, #63
	and	x9, x4, x9
	bic	x13, x13, x4
	orr	x9, x13, x9
	and	x10, x4, x10
	bic	x12, x12, x4
	orr	x10, x12, x10
	and	x11, x4, x11
	bic	x8, x8, x4
	orr	x8, x8, x11
	cmp	x15, #0
	csel	x11, x14, x16, lt
	ldp	x12, x13, [sp, #168]            ; 16-byte Folded Reload
	subs	x11, x12, x11
	ngc	x12, xzr
	subs	x9, x13, x9
	ngc	x13, xzr
	adds	x9, x9, x12
	adc	x12, x13, x12
	ldr	x13, [sp, #184]                 ; 8-byte Folded Reload
	subs	x10, x13, x10
	asr	x12, x12, #63
	ngc	x13, xzr
	adds	x10, x12, x10
	adc	x12, x12, x13
	ldr	x13, [sp, #192]                 ; 8-byte Folded Reload
	subs	x8, x13, x8
	asr	x12, x12, #63
	ngc	x13, xzr
	adds	x8, x12, x8
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x14, x12, x11
	mov	w11, w12
	adcs	x15, x11, x9
	stp	x15, x14, [sp, #304]            ; 16-byte Folded Spill
	adcs	x16, x10, xzr
	str	x16, [sp, #296]                 ; 8-byte Folded Spill
	and	x9, x12, #0xffffffff00000001
	adc	x4, x9, x8
	str	x4, [sp, #192]                  ; 8-byte Folded Spill
	asr	x8, x17, #63
	and	x9, x8, x24
	bic	x10, x28, x8
	orr	x9, x10, x9
	and	x10, x8, x21
	bic	x11, x2, x8
	orr	x10, x11, x10
	and	x11, x8, x20
	bic	x8, x1, x8
	orr	x8, x8, x11
	cmp	x17, #0
	csel	x11, x19, x25, lt
	ldp	x12, x13, [sp, #272]            ; 16-byte Folded Reload
	subs	x11, x12, x11
	ngc	x12, xzr
	subs	x9, x13, x9
	ngc	x13, xzr
	adds	x9, x9, x12
	adc	x12, x13, x12
	ldr	x13, [sp, #264]                 ; 8-byte Folded Reload
	subs	x10, x13, x10
	asr	x12, x12, #63
	ngc	x13, xzr
	adds	x10, x12, x10
	adc	x12, x12, x13
	ldr	x13, [sp, #288]                 ; 8-byte Folded Reload
	subs	x8, x13, x8
	asr	x12, x12, #63
	ngc	x13, xzr
	adds	x8, x12, x8
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x11, x12, x11
	stur	x11, [x29, #-200]               ; 8-byte Folded Spill
	mov	w11, w12
	adcs	x22, x11, x9
	adcs	x9, x10, xzr
	stur	x9, [x29, #-192]                ; 8-byte Folded Spill
	and	x9, x12, #0xffffffff00000001
	adc	x25, x9, x8
	subs	x8, x0, x30
	ngc	x9, xzr
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	subs	x10, x6, x10
	ngc	x11, xzr
	adds	x10, x10, x9
	adc	x9, x11, x9
	ldr	x11, [sp, #16]                  ; 8-byte Folded Reload
	subs	x11, x3, x11
	asr	x9, x9, #63
	ngc	x12, xzr
	adds	x11, x9, x11
	adc	x9, x9, x12
	ldr	x12, [sp, #24]                  ; 8-byte Folded Reload
	subs	x12, x7, x12
	asr	x9, x9, #63
	ngc	x13, xzr
	adds	x12, x9, x12
	adc	x9, x9, x13
	asr	x9, x9, #63
	adds	x8, x9, x8
	str	x8, [sp, #344]                  ; 8-byte Folded Spill
	mov	w8, w9
	adcs	x8, x8, x10
	str	x8, [sp, #336]                  ; 8-byte Folded Spill
	adcs	x10, x11, xzr
	and	x8, x9, #0xffffffff00000001
	adc	x8, x8, x12
	stp	x8, x10, [sp, #320]             ; 16-byte Folded Spill
	asr	x8, x23, #63
	ldp	x10, x9, [sp, #64]              ; 16-byte Folded Reload
	and	x9, x8, x9
	bic	x10, x10, x8
	orr	x27, x10, x9
	ldr	x9, [sp, #40]                   ; 8-byte Folded Reload
	and	x9, x8, x9
	ldr	x10, [sp, #56]                  ; 8-byte Folded Reload
	bic	x10, x10, x8
	orr	x28, x10, x9
	ldr	x9, [sp, #48]                   ; 8-byte Folded Reload
	and	x9, x8, x9
	ldr	x10, [sp, #32]                  ; 8-byte Folded Reload
	bic	x8, x10, x8
	orr	x20, x8, x9
	cmp	x23, #0
	ldp	x9, x8, [sp, #80]               ; 16-byte Folded Reload
	csel	x21, x9, x8, lt
	ldr	x11, [sp, #96]                  ; 8-byte Folded Reload
	asr	x8, x11, #63
	ldp	x10, x9, [sp, #136]             ; 16-byte Folded Reload
	and	x9, x8, x9
	bic	x10, x10, x8
	orr	x19, x10, x9
	ldr	x9, [sp, #112]                  ; 8-byte Folded Reload
	and	x9, x8, x9
	ldr	x10, [sp, #128]                 ; 8-byte Folded Reload
	bic	x10, x10, x8
	orr	x24, x10, x9
	stp	x24, x19, [sp, #176]            ; 16-byte Folded Spill
	ldr	x9, [sp, #120]                  ; 8-byte Folded Reload
	and	x9, x8, x9
	ldr	x10, [sp, #104]                 ; 8-byte Folded Reload
	bic	x8, x10, x8
	orr	x23, x8, x9
	cmp	x11, #0
	ldp	x9, x8, [sp, #152]              ; 16-byte Folded Reload
	csel	x26, x9, x8, lt
	stp	x26, x23, [sp, #160]            ; 16-byte Folded Spill
	ldp	x10, x13, [sp, #200]            ; 16-byte Folded Reload
	cmp	x10, #0
	ldur	x8, [x29, #-232]                ; 8-byte Folded Reload
	ldr	x9, [sp, #256]                  ; 8-byte Folded Reload
	csel	x8, x9, x8, lt
	asr	x9, x10, #63
	ldp	x11, x10, [sp, #240]            ; 16-byte Folded Reload
	and	x10, x9, x10
	bic	x11, x11, x9
	orr	x10, x11, x10
	ldr	x11, [sp, #216]                 ; 8-byte Folded Reload
	and	x11, x9, x11
	ldr	x12, [sp, #232]                 ; 8-byte Folded Reload
	bic	x12, x12, x9
	orr	x11, x12, x11
	ldr	x12, [sp, #224]                 ; 8-byte Folded Reload
	and	x12, x9, x12
	bic	x9, x13, x9
	orr	x9, x9, x12
	ldp	x12, x13, [sp, #352]            ; 16-byte Folded Reload
	subs	x8, x8, x12
	ngc	x12, xzr
	subs	x10, x10, x13
	ngc	x13, xzr
	adds	x10, x10, x12
	adc	x12, x13, x12
	asr	x12, x12, #63
	ldur	x13, [x29, #-256]               ; 8-byte Folded Reload
	subs	x11, x11, x13
	ngc	x13, xzr
	adds	x11, x12, x11
	adc	x12, x12, x13
	asr	x12, x12, #63
	ldur	x13, [x29, #-248]               ; 8-byte Folded Reload
	subs	x9, x9, x13
	ngc	x13, xzr
	adds	x9, x12, x9
	adc	x12, x12, x13
	asr	x12, x12, #63
	adds	x8, x12, x8
	str	x8, [sp, #256]                  ; 8-byte Folded Spill
	mov	w8, w12
	adcs	x8, x8, x10
	str	x8, [sp, #248]                  ; 8-byte Folded Spill
	adcs	x8, x11, xzr
	str	x8, [sp, #240]                  ; 8-byte Folded Spill
	and	x8, x12, #0xffffffff00000001
	adc	x8, x8, x9
	str	x8, [sp, #200]                  ; 8-byte Folded Spill
	stp	x21, x27, [x29, #-152]
	stp	x28, x20, [x29, #-136]
	stp	x14, x15, [x29, #-184]
	stp	x16, x4, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x9, x8, [x29, #-232]            ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x9, x8, [x29, #-216]            ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-200]            ; 16-byte Folded Reload
	stp	x9, x22, [x29, #-152]
	stp	x8, x25, [x29, #-136]
	stp	x26, x19, [x29, #-184]
	stp	x24, x23, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x9, x8, [sp, #352]              ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x9, x8, [x29, #-256]            ; 16-byte Folded Spill
	stp	x21, x27, [x29, #-152]
	stp	x28, x20, [x29, #-136]
	ldp	x27, x21, [sp, #336]            ; 16-byte Folded Reload
	stp	x21, x27, [x29, #-184]
	ldp	x20, x28, [sp, #320]            ; 16-byte Folded Reload
	stp	x28, x20, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x8, x9, [sp, #280]              ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x8, x9, [sp, #264]              ; 16-byte Folded Spill
	ldp	x26, x19, [sp, #248]            ; 16-byte Folded Reload
	stp	x19, x26, [x29, #-152]
	ldr	x24, [sp, #240]                 ; 8-byte Folded Reload
	ldr	x23, [sp, #200]                 ; 8-byte Folded Reload
	stp	x24, x23, [x29, #-136]
	ldp	x9, x8, [sp, #160]              ; 16-byte Folded Reload
	ldp	x11, x10, [sp, #176]            ; 16-byte Folded Reload
	stp	x9, x10, [x29, #-184]
	stp	x11, x8, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x9, x8, [x29, #-120]
	stp	x8, x9, [sp, #224]              ; 16-byte Folded Spill
	ldp	x9, x8, [x29, #-104]
	stp	x8, x9, [sp, #208]              ; 16-byte Folded Spill
	stp	x21, x27, [x29, #-152]
	stp	x28, x20, [x29, #-136]
	ldp	x9, x8, [x29, #-200]            ; 16-byte Folded Reload
	stp	x9, x22, [x29, #-184]
	stp	x8, x25, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x21, x27, [x29, #-120]
	ldp	x28, x20, [x29, #-104]
	ldp	x8, x9, [sp, #304]              ; 16-byte Folded Reload
	stp	x9, x8, [x29, #-152]
	ldr	x9, [sp, #296]                  ; 8-byte Folded Reload
	ldr	x8, [sp, #192]                  ; 8-byte Folded Reload
	stp	x9, x8, [x29, #-136]
	stp	x19, x26, [x29, #-184]
	stp	x24, x23, [x29, #-168]
	sub	x0, x29, #120
	sub	x1, x29, #152
	sub	x2, x29, #184
	bl	_mk_fn92
	ldp	x8, x9, [x29, #-120]
	ldp	x12, x13, [x29, #-104]
	adds	x10, x8, x21
	adcs	x11, x9, x27
	adcs	x9, x12, x28
	adcs	x8, x13, x20
	mrs	x17, NZCV
	adds	x12, x10, #1
	mov	x1, #-1                         ; =0xffffffffffffffff
	adc	x13, xzr, x1
	asr	x13, x13, #63
	adds	x14, x13, x11
	cinc	x15, x13, hs
	mov	x7, #-4294967295                ; =0xffffffff00000001
	adds	x13, x14, x7
	adc	x14, x15, x1
	asr	x15, x14, #63
	adds	x14, x15, x9
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x16, x15, x8
	cinc	x0, x15, hs
	mov	w21, #-1                        ; =0xffffffff
	adds	x15, x16, x21
	adc	x2, x0, x1
	mov	x22, #-1                        ; =0xffffffffffffffff
	ldr	x16, [sp, #288]                 ; 8-byte Folded Reload
	ldp	x1, x0, [sp, #224]              ; 16-byte Folded Reload
	adds	x16, x0, x16
	ldp	x0, x3, [sp, #272]              ; 16-byte Folded Reload
	adcs	x6, x1, x3
	ldp	x3, x1, [sp, #208]              ; 16-byte Folded Reload
	adcs	x1, x1, x0
	ldr	x0, [sp, #264]                  ; 8-byte Folded Reload
	adcs	x0, x3, x0
	mrs	x5, NZCV
	asr	x2, x2, #63
	msr	NZCV, x17
	adcs	xzr, x2, xzr
	cinc	x17, x2, hs
	adds	x2, x16, #1
	adc	x3, xzr, x22
	asr	x3, x3, #63
	adds	x4, x3, x6
	cinc	x3, x3, hs
	adds	x7, x4, x7
	adc	x3, x3, x22
	asr	x4, x3, #63
	adds	x3, x4, x1
	cinc	x4, x4, hs
	asr	x4, x4, #63
	adds	x19, x4, x0
	cinc	x20, x4, hs
	adds	x4, x19, x21
	adc	x19, x20, x22
	asr	x19, x19, #63
	msr	NZCV, x5
	adcs	xzr, x19, xzr
	cinc	x5, x19, hs
	ldp	x19, x21, [x29, #-232]          ; 16-byte Folded Reload
	ldp	x20, x22, [sp, #352]            ; 16-byte Folded Reload
	subs	x19, x19, x20
	ngc	x20, xzr
	subs	x21, x21, x22
	ngc	x22, xzr
	adds	x21, x21, x20
	adc	x20, x22, x20
	asr	x20, x20, #63
	ldur	x22, [x29, #-216]               ; 8-byte Folded Reload
	ldp	x23, x24, [x29, #-256]          ; 16-byte Folded Reload
	subs	x22, x22, x23
	ngc	x23, xzr
	adds	x22, x20, x22
	adc	x20, x20, x23
	asr	x20, x20, #63
	ldur	x23, [x29, #-208]               ; 8-byte Folded Reload
	subs	x23, x23, x24
	ngc	x24, xzr
	adds	x23, x20, x23
	adc	x20, x20, x24
	asr	x20, x20, #63
	adds	x19, x20, x19
	mov	w24, w20
	adcs	x21, x24, x21
	adcs	x22, x22, xzr
	and	x20, x20, #0xffffffff00000001
	adc	x20, x20, x23
	asr	x23, x5, #63
	and	x6, x23, x6
	bic	x7, x7, x23
	orr	x6, x7, x6
	ldur	x7, [x29, #-240]                ; 8-byte Folded Reload
	stp	x19, x21, [x7]
	and	x1, x23, x1
	bic	x3, x3, x23
	orr	x1, x3, x1
	and	x0, x23, x0
	stp	x22, x20, [x7, #16]
	bic	x3, x4, x23
	orr	x0, x3, x0
	cmp	x5, #0
	csel	x16, x16, x2, lt
	stp	x16, x6, [x7, #32]
	asr	x16, x17, #63
	cmp	x17, #0
	csel	x10, x10, x12, lt
	and	x11, x16, x11
	bic	x12, x13, x16
	orr	x11, x12, x11
	and	x9, x16, x9
	bic	x12, x14, x16
	orr	x9, x12, x9
	and	x8, x16, x8
	stp	x1, x0, [x7, #48]
	bic	x12, x15, x16
	stp	x10, x11, [x7, #64]
	orr	x8, x12, x8
	stp	x9, x8, [x7, #80]
	add	sp, sp, #544
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #48]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #32]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #96             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh10, Lloh11
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_public_key_valid ; -- Begin function makoto_4p256_4p256_public_key_valid
	.p2align	2
_makoto_4p256_4p256_public_key_valid:   ; @makoto_4p256_4p256_public_key_valid
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #128
	stp	x29, x30, [sp, #112]            ; 16-byte Folded Spill
	add	x29, sp, #112
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldr	q0, [x0]
	stur	q0, [x29, #-16]
	sub	x0, x29, #16
	mov	x1, sp
	bl	_mk_fn117
	ldp	x29, x30, [sp, #112]            ; 16-byte Folded Reload
	add	sp, sp, #128
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_public_key_uncompressed ; -- Begin function makoto_4p256_4p256_public_key_uncompressed
	.p2align	2
_makoto_4p256_4p256_public_key_uncompressed: ; @makoto_4p256_4p256_public_key_uncompressed
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #320
	stp	x28, x27, [sp, #256]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #272]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #288]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #304]            ; 16-byte Folded Spill
	add	x29, sp, #304
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w27, -56
	.cfi_offset w28, -64
	mov	x19, x1
	ldr	q0, [x0]
	stur	q0, [x29, #-64]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #64]
	stp	q0, q0, [sp, #128]
	add	x21, sp, #64
Lloh12:
	adrp	x8, l_constinit.203@PAGE
Lloh13:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #96]
	sub	x0, x29, #64
	add	x1, sp, #64
	bl	_mk_fn117
	cbz	w0, LBB4_5
; %bb.1:
	ldur	x8, [x29, #-56]
	cmp	x8, #65
	b.ne	LBB4_3
; %bb.2:
	ldur	x8, [x29, #-64]
	ldrb	w9, [x8, #64]
	ldp	q0, q1, [x8]
	ldp	q2, q3, [x8, #32]
	stp	q0, q1, [x19]
	stp	q2, q3, [x19, #32]
	strb	w9, [x19, #64]
	b	LBB4_4
LBB4_3:
	sub	x22, x29, #129
Lloh14:
	adrp	x20, l_constinit.25@PAGE
Lloh15:
	add	x20, x20, l_constinit.25@PAGEOFF
	add	x0, sp, #32
	add	x1, sp, #64
	mov	x2, x20
	bl	_mk_fn92
	mov	x0, sp
	add	x1, x21, #32
	mov	x2, x20
	bl	_mk_fn92
	sub	x0, x29, #129
	add	x1, sp, #32
	mov	x2, sp
	bl	_mk_fn118
	ldp	q0, q1, [x22, #32]
	stp	q0, q1, [x19, #32]
	ldurb	w8, [x29, #-65]
	strb	w8, [x19, #64]
	ldp	q1, q0, [x22]
	stp	q1, q0, [x19]
LBB4_4:
	mov	w0, #1                          ; =0x1
LBB4_5:
	ldp	x29, x30, [sp, #304]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #288]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #272]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #256]            ; 16-byte Folded Reload
	add	sp, sp, #320
	ret
	.loh AdrpAdd	Lloh12, Lloh13
	.loh AdrpAdd	Lloh14, Lloh15
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_public_key_compressed ; -- Begin function makoto_4p256_4p256_public_key_compressed
	.p2align	2
_makoto_4p256_4p256_public_key_compressed: ; @makoto_4p256_4p256_public_key_compressed
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #224
	stp	x26, x25, [sp, #144]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #160]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #176]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #192]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #208]            ; 16-byte Folded Spill
	add	x29, sp, #208
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	mov	x19, x1
	ldr	q1, [x0]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	str	q0, [sp, #64]
	stp	q0, q1, [sp, #80]
	mov	x25, sp
Lloh16:
	adrp	x8, l_constinit.203@PAGE
Lloh17:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #32]
	add	x0, sp, #96
	mov	x1, sp
	bl	_mk_fn117
	cbz	w0, LBB5_2
; %bb.1:
Lloh18:
	adrp	x20, l_constinit.25@PAGE
Lloh19:
	add	x20, x20, l_constinit.25@PAGEOFF
	sub	x0, x29, #96
	mov	x1, sp
	mov	x2, x20
	bl	_mk_fn92
	ldp	x21, x22, [x29, #-96]
	ldp	x23, x24, [x29, #-80]
	sub	x0, x29, #96
	add	x1, x25, #32
	mov	x2, x20
	bl	_mk_fn92
	ldur	x8, [x29, #-96]
	tst	x8, #0x1
	mov	w8, #2                          ; =0x2
	cinc	w8, w8, ne
	strb	w8, [x19]
	lsr	x8, x24, #56
	strb	w8, [x19, #1]
	lsr	x8, x24, #48
	strb	w8, [x19, #2]
	lsr	x8, x24, #40
	strb	w8, [x19, #3]
	lsr	x8, x24, #32
	strb	w8, [x19, #4]
	lsr	x8, x24, #24
	strb	w8, [x19, #5]
	lsr	x8, x24, #16
	strb	w8, [x19, #6]
	lsr	x8, x24, #8
	strb	w8, [x19, #7]
	strb	w24, [x19, #8]
	lsr	x8, x23, #56
	strb	w8, [x19, #9]
	lsr	x8, x23, #48
	strb	w8, [x19, #10]
	lsr	x8, x23, #40
	strb	w8, [x19, #11]
	lsr	x8, x23, #32
	strb	w8, [x19, #12]
	lsr	x8, x23, #24
	strb	w8, [x19, #13]
	lsr	x8, x23, #16
	strb	w8, [x19, #14]
	lsr	x8, x23, #8
	strb	w8, [x19, #15]
	strb	w23, [x19, #16]
	lsr	x8, x22, #56
	strb	w8, [x19, #17]
	lsr	x8, x22, #48
	strb	w8, [x19, #18]
	lsr	x8, x22, #40
	strb	w8, [x19, #19]
	lsr	x8, x22, #32
	strb	w8, [x19, #20]
	lsr	x8, x22, #24
	strb	w8, [x19, #21]
	lsr	x8, x22, #16
	strb	w8, [x19, #22]
	lsr	x8, x22, #8
	strb	w8, [x19, #23]
	strb	w22, [x19, #24]
	lsr	x8, x21, #56
	strb	w8, [x19, #25]
	lsr	x8, x21, #48
	strb	w8, [x19, #26]
	lsr	x8, x21, #40
	strb	w8, [x19, #27]
	lsr	x8, x21, #32
	strb	w8, [x19, #28]
	lsr	x8, x21, #24
	strb	w8, [x19, #29]
	lsr	x8, x21, #16
	strb	w8, [x19, #30]
	lsr	x8, x21, #8
	strb	w8, [x19, #31]
	strb	w21, [x19, #32]
	mov	w0, #1                          ; =0x1
LBB5_2:
	ldp	x29, x30, [sp, #208]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #192]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #176]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #160]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #144]            ; 16-byte Folded Reload
	add	sp, sp, #224
	ret
	.loh AdrpAdd	Lloh16, Lloh17
	.loh AdrpAdd	Lloh18, Lloh19
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_public_key_from_coordinates ; -- Begin function makoto_4p256_4p256_public_key_from_coordinates
	.p2align	2
_makoto_4p256_4p256_public_key_from_coordinates: ; @makoto_4p256_4p256_public_key_from_coordinates
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #224
	stp	x20, x19, [sp, #192]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #208]            ; 16-byte Folded Spill
	add	x29, sp, #208
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x19, x2
	sub	x20, x29, #81
	ldp	q0, q1, [x0]
	stur	q0, [x29, #-80]
	stur	q1, [x20, #17]
	ldp	q0, q1, [x1]
	stur	q0, [x20, #33]
	stur	q1, [x20, #49]
	mov	w8, #4                          ; =0x4
	sturb	w8, [x29, #-81]
	mov	w8, #65                         ; =0x41
	stp	x20, x8, [sp, #8]
	add	x0, sp, #8
	add	x1, sp, #24
	bl	_mk_fn117
	cbz	w0, LBB6_2
; %bb.1:
	ldp	q0, q1, [x20, #16]
	ldr	q2, [x20, #48]
	stp	q1, q2, [x19, #32]
	ldurb	w8, [x29, #-17]
	strb	w8, [x19, #64]
	ldur	q1, [x29, #-81]
	stp	q1, q0, [x19]
	mov	w0, #1                          ; =0x1
LBB6_2:
	ldp	x29, x30, [sp, #208]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #192]            ; 16-byte Folded Reload
	add	sp, sp, #224
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_secret_key_valid ; -- Begin function makoto_4p256_4p256_secret_key_valid
	.p2align	2
_makoto_4p256_4p256_secret_key_valid:   ; @makoto_4p256_4p256_secret_key_valid
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #48
	stp	x29, x30, [sp, #32]             ; 16-byte Folded Spill
	add	x29, sp, #32
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	mov	x1, sp
	bl	_mk_fn120
	ldp	x29, x30, [sp, #32]             ; 16-byte Folded Reload
	add	sp, sp, #48
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_public_key_from_secret ; -- Begin function makoto_4p256_4p256_public_key_from_secret
	.p2align	2
_makoto_4p256_4p256_public_key_from_secret: ; @makoto_4p256_4p256_public_key_from_secret
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-48]!           ; 16-byte Folded Spill
	stp	x20, x19, [sp, #16]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #32]             ; 16-byte Folded Spill
	add	x29, sp, #32
	sub	sp, sp, #3264
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w27, -40
	.cfi_offset w28, -48
	mov	x19, x1
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-64]
	sub	x1, x29, #64
	bl	_mk_fn120
	cbz	w0, LBB8_2
; %bb.1:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-224]
	stp	q0, q0, [x29, #-160]
Lloh20:
	adrp	x8, l_constinit.203@PAGE
Lloh21:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [x29, #-192]
Lloh22:
	adrp	x8, l_constinit.159@PAGE
Lloh23:
	add	x8, x8, l_constinit.159@PAGEOFF
	ldp	q2, q3, [x8]
	str	q2, [sp, #2976]
	str	q3, [sp, #2992]
Lloh24:
	adrp	x8, l_constinit.160@PAGE
Lloh25:
	add	x8, x8, l_constinit.160@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #3024]
	str	q3, [sp, #3008]
	str	q0, [sp, #3040]
	str	q1, [sp, #3056]
Lloh26:
	adrp	x8, l_constinit.162@PAGE
Lloh27:
	add	x8, x8, l_constinit.162@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #2896]
	str	q3, [sp, #2880]
Lloh28:
	adrp	x8, l_constinit.163@PAGE
Lloh29:
	add	x8, x8, l_constinit.163@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #2928]
	str	q3, [sp, #2912]
	str	q1, [sp, #2960]
	str	q0, [sp, #2944]
Lloh30:
	adrp	x8, l_constinit.165@PAGE
Lloh31:
	add	x8, x8, l_constinit.165@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #2800]
	str	q3, [sp, #2784]
Lloh32:
	adrp	x8, l_constinit.166@PAGE
Lloh33:
	add	x8, x8, l_constinit.166@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2832]
	str	q2, [sp, #2816]
	str	q1, [sp, #2864]
	str	q0, [sp, #2848]
Lloh34:
	adrp	x8, l_constinit.168@PAGE
Lloh35:
	add	x8, x8, l_constinit.168@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2704]
	str	q2, [sp, #2688]
Lloh36:
	adrp	x8, l_constinit.169@PAGE
Lloh37:
	add	x8, x8, l_constinit.169@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2736]
	str	q2, [sp, #2720]
	str	q1, [sp, #2768]
	str	q0, [sp, #2752]
Lloh38:
	adrp	x8, l_constinit.171@PAGE
Lloh39:
	add	x8, x8, l_constinit.171@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2608]
	str	q2, [sp, #2592]
Lloh40:
	adrp	x8, l_constinit.172@PAGE
Lloh41:
	add	x8, x8, l_constinit.172@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2640]
	str	q2, [sp, #2624]
	str	q1, [sp, #2672]
	str	q0, [sp, #2656]
Lloh42:
	adrp	x8, l_constinit.174@PAGE
Lloh43:
	add	x8, x8, l_constinit.174@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2512]
	str	q2, [sp, #2496]
Lloh44:
	adrp	x8, l_constinit.175@PAGE
Lloh45:
	add	x8, x8, l_constinit.175@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2544]
	str	q2, [sp, #2528]
	str	q1, [sp, #2576]
	str	q0, [sp, #2560]
Lloh46:
	adrp	x8, l_constinit.177@PAGE
Lloh47:
	add	x8, x8, l_constinit.177@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2416]
	str	q2, [sp, #2400]
Lloh48:
	adrp	x8, l_constinit.178@PAGE
Lloh49:
	add	x8, x8, l_constinit.178@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2448]
	str	q2, [sp, #2432]
	str	q1, [sp, #2480]
	str	q0, [sp, #2464]
Lloh50:
	adrp	x8, l_constinit.180@PAGE
Lloh51:
	add	x8, x8, l_constinit.180@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2320]
	str	q2, [sp, #2304]
Lloh52:
	adrp	x8, l_constinit.181@PAGE
Lloh53:
	add	x8, x8, l_constinit.181@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2352]
	str	q2, [sp, #2336]
	str	q1, [sp, #2384]
	str	q0, [sp, #2368]
Lloh54:
	adrp	x8, l_constinit.183@PAGE
Lloh55:
	add	x8, x8, l_constinit.183@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2224]
	str	q2, [sp, #2208]
Lloh56:
	adrp	x8, l_constinit.184@PAGE
Lloh57:
	add	x8, x8, l_constinit.184@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2256]
	str	q2, [sp, #2240]
	str	q1, [sp, #2288]
	str	q0, [sp, #2272]
Lloh58:
	adrp	x8, l_constinit.186@PAGE
Lloh59:
	add	x8, x8, l_constinit.186@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2128]
	str	q2, [sp, #2112]
Lloh60:
	adrp	x8, l_constinit.187@PAGE
Lloh61:
	add	x8, x8, l_constinit.187@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2160]
	str	q2, [sp, #2144]
	str	q1, [sp, #2192]
	str	q0, [sp, #2176]
Lloh62:
	adrp	x8, l_constinit.189@PAGE
Lloh63:
	add	x8, x8, l_constinit.189@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2032]
	str	q2, [sp, #2016]
Lloh64:
	adrp	x8, l_constinit.190@PAGE
Lloh65:
	add	x8, x8, l_constinit.190@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2064]
	str	q2, [sp, #2048]
	str	q1, [sp, #2096]
	str	q0, [sp, #2080]
Lloh66:
	adrp	x8, l_constinit.192@PAGE
Lloh67:
	add	x8, x8, l_constinit.192@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1936]
	str	q2, [sp, #1920]
Lloh68:
	adrp	x8, l_constinit.193@PAGE
Lloh69:
	add	x8, x8, l_constinit.193@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1968]
	str	q2, [sp, #1952]
	str	q1, [sp, #2000]
	str	q0, [sp, #1984]
Lloh70:
	adrp	x8, l_constinit.195@PAGE
Lloh71:
	add	x8, x8, l_constinit.195@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1840]
	str	q2, [sp, #1824]
Lloh72:
	adrp	x8, l_constinit.196@PAGE
Lloh73:
	add	x8, x8, l_constinit.196@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1872]
	str	q2, [sp, #1856]
	str	q1, [sp, #1904]
	str	q0, [sp, #1888]
Lloh74:
	adrp	x8, l_constinit.198@PAGE
Lloh75:
	add	x8, x8, l_constinit.198@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1744]
	str	q2, [sp, #1728]
Lloh76:
	adrp	x8, l_constinit.199@PAGE
Lloh77:
	add	x8, x8, l_constinit.199@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1776]
	str	q2, [sp, #1760]
	str	q1, [sp, #1808]
	str	q0, [sp, #1792]
Lloh78:
	adrp	x8, l_constinit.201@PAGE
Lloh79:
	add	x8, x8, l_constinit.201@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1648]
	str	q2, [sp, #1632]
Lloh80:
	adrp	x8, l_constinit.202@PAGE
Lloh81:
	add	x8, x8, l_constinit.202@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1680]
	str	q2, [sp, #1664]
	str	q1, [sp, #1712]
	str	q0, [sp, #1696]
	ldp	q0, q1, [x29, #-224]
	stp	q0, q1, [sp, #96]
	ldp	q0, q1, [x29, #-192]
	ldp	q2, q3, [x29, #-160]
	stp	q2, q3, [sp, #160]
	stp	q0, q1, [sp, #128]
	ldr	q0, [sp, #2976]
	ldr	q1, [sp, #2992]
	stp	q0, q1, [sp, #192]
	ldr	q0, [sp, #3008]
	ldr	q1, [sp, #3024]
	ldr	q2, [sp, #3040]
	ldr	q3, [sp, #3056]
	stp	q2, q3, [sp, #256]
	stp	q0, q1, [sp, #224]
	ldr	q0, [sp, #2880]
	ldr	q1, [sp, #2896]
	stp	q0, q1, [sp, #288]
	ldr	q0, [sp, #2912]
	ldr	q1, [sp, #2928]
	ldr	q2, [sp, #2944]
	ldr	q3, [sp, #2960]
	stp	q2, q3, [sp, #352]
	stp	q0, q1, [sp, #320]
	ldr	q0, [sp, #2784]
	ldr	q1, [sp, #2800]
	stp	q0, q1, [sp, #384]
	ldr	q0, [sp, #2816]
	ldr	q1, [sp, #2832]
	ldr	q2, [sp, #2848]
	ldr	q3, [sp, #2864]
	stp	q2, q3, [sp, #448]
	stp	q0, q1, [sp, #416]
	ldr	q0, [sp, #2688]
	ldr	q1, [sp, #2704]
	stp	q0, q1, [sp, #480]
	ldr	q0, [sp, #2720]
	ldr	q1, [sp, #2736]
	ldr	q2, [sp, #2752]
	ldr	q3, [sp, #2768]
	stp	q2, q3, [sp, #544]
	stp	q0, q1, [sp, #512]
	ldr	q0, [sp, #2592]
	ldr	q1, [sp, #2608]
	stp	q0, q1, [sp, #576]
	ldr	q0, [sp, #2624]
	ldr	q1, [sp, #2640]
	ldr	q2, [sp, #2656]
	ldr	q3, [sp, #2672]
	stp	q2, q3, [sp, #640]
	stp	q0, q1, [sp, #608]
	ldr	q0, [sp, #2496]
	ldr	q1, [sp, #2512]
	stp	q0, q1, [sp, #672]
	ldr	q0, [sp, #2528]
	ldr	q1, [sp, #2544]
	ldr	q2, [sp, #2560]
	ldr	q3, [sp, #2576]
	stp	q2, q3, [sp, #736]
	stp	q0, q1, [sp, #704]
	ldr	q0, [sp, #2400]
	ldr	q1, [sp, #2416]
	stp	q0, q1, [sp, #768]
	ldr	q0, [sp, #2432]
	ldr	q1, [sp, #2448]
	ldr	q2, [sp, #2464]
	ldr	q3, [sp, #2480]
	stp	q2, q3, [sp, #832]
	stp	q0, q1, [sp, #800]
	ldr	q0, [sp, #2304]
	ldr	q1, [sp, #2320]
	stp	q0, q1, [sp, #864]
	ldr	q0, [sp, #2336]
	ldr	q1, [sp, #2352]
	ldr	q2, [sp, #2368]
	ldr	q3, [sp, #2384]
	stp	q2, q3, [sp, #928]
	stp	q0, q1, [sp, #896]
	ldr	q0, [sp, #2208]
	ldr	q1, [sp, #2224]
	stp	q0, q1, [sp, #960]
	ldr	q0, [sp, #2240]
	ldr	q1, [sp, #2256]
	ldr	q2, [sp, #2272]
	ldr	q3, [sp, #2288]
	str	q3, [sp, #1040]
	stp	q1, q2, [sp, #1008]
	str	q0, [sp, #992]
	ldr	q0, [sp, #2112]
	ldr	q1, [sp, #2128]
	str	q1, [sp, #1072]
	str	q0, [sp, #1056]
	ldr	q0, [sp, #2144]
	ldr	q1, [sp, #2160]
	ldr	q2, [sp, #2176]
	ldr	q3, [sp, #2192]
	str	q3, [sp, #1136]
	str	q2, [sp, #1120]
	str	q1, [sp, #1104]
	str	q0, [sp, #1088]
	ldr	q0, [sp, #2016]
	ldr	q1, [sp, #2032]
	str	q1, [sp, #1168]
	str	q0, [sp, #1152]
	ldr	q0, [sp, #2048]
	ldr	q1, [sp, #2064]
	ldr	q2, [sp, #2080]
	ldr	q3, [sp, #2096]
	str	q3, [sp, #1232]
	str	q2, [sp, #1216]
	str	q1, [sp, #1200]
	str	q0, [sp, #1184]
	ldr	q0, [sp, #1920]
	ldr	q1, [sp, #1936]
	str	q1, [sp, #1264]
	str	q0, [sp, #1248]
	ldr	q0, [sp, #1952]
	ldr	q1, [sp, #1968]
	ldr	q2, [sp, #1984]
	ldr	q3, [sp, #2000]
	str	q3, [sp, #1328]
	str	q2, [sp, #1312]
	str	q1, [sp, #1296]
	str	q0, [sp, #1280]
	ldr	q0, [sp, #1824]
	ldr	q1, [sp, #1840]
	str	q1, [sp, #1360]
	str	q0, [sp, #1344]
	ldr	q0, [sp, #1856]
	ldr	q1, [sp, #1872]
	ldr	q2, [sp, #1888]
	ldr	q3, [sp, #1904]
	str	q3, [sp, #1424]
	str	q2, [sp, #1408]
	str	q1, [sp, #1392]
	str	q0, [sp, #1376]
	ldr	q0, [sp, #1728]
	ldr	q1, [sp, #1744]
	str	q1, [sp, #1456]
	str	q0, [sp, #1440]
	ldr	q0, [sp, #1760]
	ldr	q1, [sp, #1776]
	ldr	q2, [sp, #1792]
	ldr	q3, [sp, #1808]
	str	q3, [sp, #1520]
	str	q2, [sp, #1504]
	str	q1, [sp, #1488]
	str	q0, [sp, #1472]
	ldr	q0, [sp, #1632]
	ldr	q1, [sp, #1648]
	str	q1, [sp, #1552]
	str	q0, [sp, #1536]
	ldr	q0, [sp, #1664]
	ldr	q1, [sp, #1680]
	ldr	q2, [sp, #1696]
	ldr	q3, [sp, #1712]
	str	q3, [sp, #1616]
	str	q2, [sp, #1600]
	str	q1, [sp, #1584]
	str	q0, [sp, #1568]
	mov	x8, sp
	sub	x0, x29, #64
	add	x1, sp, #96
	bl	_mk_fn114
	sub	x20, x29, #128
	sub	x0, x29, #128
	mov	x1, sp
	bl	_mk_fn116
	mov	x0, sp
	sub	x1, x29, #128
	add	x2, x20, #32
	bl	_mk_fn118
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [x19, #32]
	ldrb	w8, [sp, #64]
	strb	w8, [x19, #64]
	ldp	q1, q0, [sp]
	stp	q1, q0, [x19]
	mov	w0, #1                          ; =0x1
LBB8_2:
	add	sp, sp, #3264
	ldp	x29, x30, [sp, #32]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #48             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh80, Lloh81
	.loh AdrpAdd	Lloh78, Lloh79
	.loh AdrpAdd	Lloh76, Lloh77
	.loh AdrpAdd	Lloh74, Lloh75
	.loh AdrpAdd	Lloh72, Lloh73
	.loh AdrpAdd	Lloh70, Lloh71
	.loh AdrpAdd	Lloh68, Lloh69
	.loh AdrpAdd	Lloh66, Lloh67
	.loh AdrpAdd	Lloh64, Lloh65
	.loh AdrpAdd	Lloh62, Lloh63
	.loh AdrpAdd	Lloh60, Lloh61
	.loh AdrpAdd	Lloh58, Lloh59
	.loh AdrpAdd	Lloh56, Lloh57
	.loh AdrpAdd	Lloh54, Lloh55
	.loh AdrpAdd	Lloh52, Lloh53
	.loh AdrpAdd	Lloh50, Lloh51
	.loh AdrpAdd	Lloh48, Lloh49
	.loh AdrpAdd	Lloh46, Lloh47
	.loh AdrpAdd	Lloh44, Lloh45
	.loh AdrpAdd	Lloh42, Lloh43
	.loh AdrpAdd	Lloh40, Lloh41
	.loh AdrpAdd	Lloh38, Lloh39
	.loh AdrpAdd	Lloh36, Lloh37
	.loh AdrpAdd	Lloh34, Lloh35
	.loh AdrpAdd	Lloh32, Lloh33
	.loh AdrpAdd	Lloh30, Lloh31
	.loh AdrpAdd	Lloh28, Lloh29
	.loh AdrpAdd	Lloh26, Lloh27
	.loh AdrpAdd	Lloh24, Lloh25
	.loh AdrpAdd	Lloh22, Lloh23
	.loh AdrpAdd	Lloh20, Lloh21
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed ; -- Begin function makoto_4p256_4p256_verify_prehashed
	.p2align	2
_makoto_4p256_4p256_verify_prehashed:   ; @makoto_4p256_4p256_verify_prehashed
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #32
	stp	x29, x30, [sp, #16]             ; 16-byte Folded Spill
	add	x29, sp, #16
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldr	q0, [x0]
	str	q0, [sp]
	mov	x0, sp
	mov	w4, #0                          ; =0x0
	bl	_mk_fn121
	ldp	x29, x30, [sp, #16]             ; 16-byte Folded Reload
	add	sp, sp, #32
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed_low_s ; -- Begin function makoto_4p256_4p256_verify_prehashed_low_s
	.p2align	2
_makoto_4p256_4p256_verify_prehashed_low_s: ; @makoto_4p256_4p256_verify_prehashed_low_s
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #32
	stp	x29, x30, [sp, #16]             ; 16-byte Folded Spill
	add	x29, sp, #16
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldr	q0, [x0]
	str	q0, [sp]
	mov	x0, sp
	mov	w4, #1                          ; =0x1
	bl	_mk_fn121
	ldp	x29, x30, [sp, #16]             ; 16-byte Folded Reload
	add	sp, sp, #32
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed_raw ; -- Begin function makoto_4p256_4p256_verify_prehashed_raw
	.p2align	2
_makoto_4p256_4p256_verify_prehashed_raw: ; @makoto_4p256_4p256_verify_prehashed_raw
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #96
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldr	q0, [x0]
	stur	q0, [x29, #-16]
	ldr	x8, [x2, #8]
	cmp	x8, #64
	b.ne	LBB11_2
; %bb.1:
	ldr	x8, [x2]
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #32]
	ldp	q0, q1, [x8, #32]
	stp	q0, q1, [sp]
	sub	x0, x29, #16
	add	x2, sp, #32
	mov	x3, sp
	mov	w4, #0                          ; =0x0
	bl	_mk_fn121
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB11_2:
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed_der ; -- Begin function makoto_4p256_4p256_verify_prehashed_der
	.p2align	2
_makoto_4p256_4p256_verify_prehashed_der: ; @makoto_4p256_4p256_verify_prehashed_der
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #176
	stp	x20, x19, [sp, #144]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #160]            ; 16-byte Folded Spill
	add	x29, sp, #160
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x19, x1
	ldr	q0, [x0]
	stur	q0, [x29, #-32]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	stp	q0, q0, [sp, #32]
	mov	x1, sp
	mov	x0, x2
	bl	_mk_fn76
	cbz	w0, LBB12_2
; %bb.1:
	ldp	q0, q1, [sp]
	stp	q0, q1, [x29, #-64]
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [sp, #64]
	sub	x0, x29, #32
	sub	x2, x29, #64
	add	x3, sp, #64
	mov	x1, x19
	mov	w4, #0                          ; =0x0
	bl	_mk_fn121
LBB12_2:
	ldp	x29, x30, [sp, #160]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #144]            ; 16-byte Folded Reload
	add	sp, sp, #176
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_der_to_raw  ; -- Begin function makoto_4p256_4p256_der_to_raw
	.p2align	2
_makoto_4p256_4p256_der_to_raw:         ; @makoto_4p256_4p256_der_to_raw
	.cfi_startproc
; %bb.0:
	b	_mk_fn76
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn76
_mk_fn76:                               ; @mk_fn76
	.cfi_startproc
; %bb.0:
	ldr	x8, [x0, #8]
	sub	x9, x8, #8
	cmp	x9, #64
	b.hi	LBB14_8
; %bb.1:
	sub	sp, sp, #64
	.cfi_def_cfa_offset 64
	ldr	x9, [x0]
	ldrb	w10, [x9]
	cmp	w10, #48
	b.ne	LBB14_35
; %bb.2:
	ldrb	w10, [x9, #1]
	add	x10, x10, #2
	cmp	x10, x8
	b.ne	LBB14_35
; %bb.3:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	stp	q0, q0, [sp, #32]
	ldrb	w10, [x9, #2]
	cmp	w10, #2
	b.ne	LBB14_35
; %bb.4:
	ldrb	w10, [x9, #3]
	sub	w11, w10, #1
	sub	x12, x8, #4
	cmp	w11, #32
	ccmp	x12, x10, #0, ls
	b.lo	LBB14_35
; %bb.5:
	ldrsb	w11, [x9, #4]
	tbnz	w11, #31, LBB14_35
; %bb.6:
	and	w11, w11, #0xff
	cmp	w10, #2
	ccmp	w11, #0, #0, hs
	b.eq	LBB14_9
; %bb.7:
	cmp	w10, #33
	cset	w12, ne
	ccmp	w11, #0, #4, eq
	b.ne	LBB14_35
	b	LBB14_11
LBB14_8:
	mov	w0, #0                          ; =0x0
	ret
LBB14_9:
	ldrsb	w11, [x9, #5]
	tbz	w11, #31, LBB14_35
; %bb.10:
	cmp	w10, #33
	cset	w12, ne
LBB14_11:
	eor	w11, w12, #0x1
	subs	x11, x11, x10
	b.ne	LBB14_24
LBB14_12:
	add	x11, x10, #4
	subs	x13, x8, x11
	b.ls	LBB14_30
; %bb.13:
	cmp	x13, #3
	b.lo	LBB14_30
; %bb.14:
	add	x11, x9, x11
	ldrb	w12, [x11]
	cmp	w12, #2
	b.ne	LBB14_30
; %bb.15:
	mov	x12, #0                         ; =0x0
	ldrb	w11, [x11, #1]
	sub	w14, w11, #1
	cmp	w14, #32
	b.hi	LBB14_31
; %bb.16:
	sub	x13, x13, #2
	cmp	x13, x11
	b.lo	LBB14_31
; %bb.17:
	add	x12, x10, #6
	ldrsb	w13, [x9, x12]
	tbnz	w13, #31, LBB14_30
; %bb.18:
	and	w13, w13, #0xff
	cmp	w11, #2
	b.lo	LBB14_28
; %bb.19:
	cbnz	w13, LBB14_28
; %bb.20:
	add	x13, x10, #7
	cmp	x13, x8
	b.lo	LBB14_22
; %bb.21:
	udiv	x14, x13, x8
	msub	x13, x14, x8, x13
LBB14_22:
	ldrsb	w13, [x9, x13]
	tbz	w13, #31, LBB14_30
; %bb.23:
	cmp	w11, #33
	cset	w14, ne
	b	LBB14_33
LBB14_24:
	cmp	w12, #0
	mov	w12, #4                         ; =0x4
	cinc	x12, x12, eq
	mov	x13, sp
	b	LBB14_26
LBB14_25:                               ;   in Loop: Header=BB14_26 Depth=1
	and	x15, x11, #0x3f
	eor	x15, x15, #0x20
	ldrb	w14, [x9, x14]
	strb	w14, [x13, x15]
	add	x12, x12, #1
	adds	x11, x11, #1
	b.hs	LBB14_12
LBB14_26:                               ; =>This Inner Loop Header: Depth=1
	mov	x14, x12
	cmp	x12, x8
	b.lo	LBB14_25
; %bb.27:                               ;   in Loop: Header=BB14_26 Depth=1
	udiv	x14, x12, x8
	msub	x14, x14, x8, x12
	b	LBB14_25
LBB14_28:
	cmp	w11, #33
	cset	w14, ne
	b.ne	LBB14_33
; %bb.29:
	cbz	w13, LBB14_33
LBB14_30:
	mov	x12, #0                         ; =0x0
LBB14_31:
	cmp	x12, x8
	b.ne	LBB14_35
LBB14_32:
	ldp	q0, q1, [sp]
	stp	q0, q1, [x1]
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [x1, #32]
	mov	w0, #1                          ; =0x1
	add	sp, sp, #64
	ret
LBB14_33:
	eor	w14, w14, #0x1
	subs	x13, x14, x11
	b.ne	LBB14_36
LBB14_34:
	add	x12, x12, x11
	cmp	x12, x8
	b.eq	LBB14_32
LBB14_35:
	mov	w0, #0                          ; =0x0
	add	sp, sp, #64
	ret
LBB14_36:
	add	x10, x10, x14
	add	x10, x10, #6
	mov	x14, sp
	b	LBB14_38
LBB14_37:                               ;   in Loop: Header=BB14_38 Depth=1
	and	x16, x13, #0x3f
	ldrb	w15, [x9, x15]
	strb	w15, [x14, x16]
	add	x10, x10, #1
	adds	x13, x13, #1
	b.hs	LBB14_34
LBB14_38:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x10
	cmp	x10, x8
	b.lo	LBB14_37
; %bb.39:                               ;   in Loop: Header=BB14_38 Depth=1
	udiv	x15, x10, x8
	msub	x15, x15, x8, x10
	b	LBB14_37
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_raw_to_der  ; -- Begin function makoto_4p256_4p256_raw_to_der
	.p2align	2
_makoto_4p256_4p256_raw_to_der:         ; @makoto_4p256_4p256_raw_to_der
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #112
	stp	x20, x19, [sp, #80]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #96]             ; 16-byte Folded Spill
	add	x29, sp, #96
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x19, x1
	mov	x20, x0
	movi.2d	v0, #0000000000000000
	stur	q0, [sp, #10]
	stur	q0, [sp, #26]
	stur	q0, [sp, #42]
	stur	q0, [sp, #58]
	stur	wzr, [sp, #74]
	strh	wzr, [sp, #78]
	mov	w8, #48                         ; =0x30
	strb	w8, [sp, #8]
	add	x2, sp, #8
	mov	x1, #0                          ; =0x0
	mov	w3, #2                          ; =0x2
	bl	_mk_fn124
	mov	x3, x0
	add	x2, sp, #8
	mov	x0, x20
	mov	w1, #32                         ; =0x20
	bl	_mk_fn124
	sub	w8, w0, #2
	strb	w8, [sp, #9]
	ldur	q0, [sp, #40]
	ldur	q1, [sp, #56]
	stp	q0, q1, [x19, #32]
	ldr	x8, [sp, #72]
	str	x8, [x19, #64]
	ldur	q0, [sp, #24]
	ldur	q1, [sp, #8]
	stp	q1, q0, [x19]
	ldp	x29, x30, [sp, #96]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #80]             ; 16-byte Folded Reload
	add	sp, sp, #112
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_sign_prehashed ; -- Begin function makoto_4p256_4p256_sign_prehashed
	.p2align	2
_makoto_4p256_4p256_sign_prehashed:     ; @makoto_4p256_4p256_sign_prehashed
	.cfi_startproc
; %bb.0:
	b	_mk_fn125
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_rfc6979_nonce ; -- Begin function makoto_4p256_4p256_rfc6979_nonce
	.p2align	2
_makoto_4p256_4p256_rfc6979_nonce:      ; @makoto_4p256_4p256_rfc6979_nonce
	.cfi_startproc
; %bb.0:
	b	_mk_fn127
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_sign_prehashed_rfc6979 ; -- Begin function makoto_4p256_4p256_sign_prehashed_rfc6979
	.p2align	2
_makoto_4p256_4p256_sign_prehashed_rfc6979: ; @makoto_4p256_4p256_sign_prehashed_rfc6979
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #80
	stp	x22, x21, [sp, #32]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #48]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #64]             ; 16-byte Folded Spill
	add	x29, sp, #64
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	mov	x19, x2
	mov	x20, x1
	mov	x21, x0
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	mov	x2, sp
	bl	_mk_fn127
	cbz	w0, LBB18_2
; %bb.1:
	mov	x2, sp
	mov	x0, x21
	mov	x1, x20
	mov	x3, x19
	bl	_mk_fn125
LBB18_2:
	ldp	x29, x30, [sp, #64]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #48]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #32]             ; 16-byte Folded Reload
	add	sp, sp, #80
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_verify_sha256 ; -- Begin function makoto_4p256_4p256_verify_sha256
	.p2align	2
_makoto_4p256_4p256_verify_sha256:      ; @makoto_4p256_4p256_verify_sha256
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #304
	stp	x28, x27, [sp, #224]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #240]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #256]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #272]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #288]            ; 16-byte Folded Spill
	add	x29, sp, #288
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w27, -72
	.cfi_offset w28, -80
	mov	x19, x3
	mov	x20, x2
	ldr	q0, [x0]
	str	q0, [sp]
	ldp	x22, x21, [x1]
Lloh82:
	adrp	x8, l_constinit.214@PAGE
Lloh83:
	add	x8, x8, l_constinit.214@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #128]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-128]
	stp	q0, q0, [x29, #-96]
	cbz	x21, LBB19_5
; %bb.1:
	mov	x8, #0                          ; =0x0
	sub	x23, x29, #128
	mov	x24, x21
	b	LBB19_3
LBB19_2:                                ;   in Loop: Header=BB19_3 Depth=1
	subs	x24, x24, #1
	b.eq	LBB19_5
LBB19_3:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22], #1
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB19_2
; %bb.4:                                ;   in Loop: Header=BB19_3 Depth=1
	add	x0, sp, #128
	sub	x1, x29, #128
	bl	_mk_fn42
	mov	x8, #0                          ; =0x0
	b	LBB19_2
LBB19_5:
	ldp	q0, q1, [sp, #128]
	stp	q0, q1, [sp, #16]
	ldp	q0, q1, [x29, #-128]
	stp	q0, q1, [sp, #48]
	ldp	q0, q1, [x29, #-96]
	stp	q0, q1, [sp, #80]
	str	x21, [sp, #112]
	sub	x0, x29, #128
	add	x1, sp, #16
	bl	_mk_fn44
	mov	x0, sp
	sub	x1, x29, #128
	mov	x2, x20
	mov	x3, x19
	mov	w4, #0                          ; =0x0
	bl	_mk_fn121
	ldp	x29, x30, [sp, #288]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #272]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #256]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #240]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #224]            ; 16-byte Folded Reload
	add	sp, sp, #304
	ret
	.loh AdrpAdd	Lloh82, Lloh83
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4p256_4p256_sign_sha256 ; -- Begin function makoto_4p256_4p256_sign_sha256
	.p2align	2
_makoto_4p256_4p256_sign_sha256:        ; @makoto_4p256_4p256_sign_sha256
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #288
	stp	x28, x27, [sp, #208]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #224]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #240]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #256]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #272]            ; 16-byte Folded Spill
	add	x29, sp, #272
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w27, -72
	.cfi_offset w28, -80
	mov	x19, x2
	mov	x20, x0
	ldp	x22, x21, [x1]
Lloh84:
	adrp	x8, l_constinit.214@PAGE
Lloh85:
	add	x8, x8, l_constinit.214@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #112]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-128]
	stp	q0, q0, [x29, #-96]
	cbz	x21, LBB20_5
; %bb.1:
	mov	x8, #0                          ; =0x0
	sub	x23, x29, #128
	mov	x24, x21
	b	LBB20_3
LBB20_2:                                ;   in Loop: Header=BB20_3 Depth=1
	subs	x24, x24, #1
	b.eq	LBB20_5
LBB20_3:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22], #1
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB20_2
; %bb.4:                                ;   in Loop: Header=BB20_3 Depth=1
	add	x0, sp, #112
	sub	x1, x29, #128
	bl	_mk_fn42
	mov	x8, #0                          ; =0x0
	b	LBB20_2
LBB20_5:
	ldp	q0, q1, [sp, #112]
	stp	q0, q1, [sp]
	ldp	q0, q1, [x29, #-128]
	stp	q0, q1, [sp, #32]
	ldp	q0, q1, [x29, #-96]
	stp	q0, q1, [sp, #64]
	str	x21, [sp, #96]
	sub	x0, x29, #128
	mov	x1, sp
	bl	_mk_fn44
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	sub	x1, x29, #128
	mov	x2, sp
	mov	x0, x20
	bl	_mk_fn127
	cbz	w0, LBB20_7
; %bb.6:
	sub	x1, x29, #128
	mov	x2, sp
	mov	x0, x20
	mov	x3, x19
	bl	_mk_fn125
LBB20_7:
	ldp	x29, x30, [sp, #272]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #256]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #240]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #224]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #208]            ; 16-byte Folded Reload
	add	sp, sp, #288
	ret
	.loh AdrpAdd	Lloh84, Lloh85
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn96
_mk_fn96:                               ; @mk_fn96
	.cfi_startproc
; %bb.0:
	ldp	x8, x9, [x1]
	ldp	x10, x11, [x1, #16]
	umulh	x12, x9, x8
	umulh	x13, x10, x8
	mul	x14, x10, x8
	adds	x12, x14, x12
	cinc	x13, x13, hs
	umulh	x14, x11, x8
	mul	x15, x11, x8
	adds	x13, x13, x15
	cinc	x14, x14, hs
	umulh	x15, x10, x9
	mul	x16, x10, x9
	adds	x13, x13, x16
	cinc	x15, x15, hs
	umulh	x16, x11, x9
	mul	x17, x11, x9
	adds	x14, x14, x17
	cinc	x16, x16, hs
	adds	x14, x14, x15
	cinc	x15, x16, hs
	umulh	x16, x11, x10
	mul	x17, x11, x10
	adds	x15, x15, x17
	cinc	x16, x16, hs
	extr	x17, x16, x15, #63
	extr	x15, x15, x14, #63
	extr	x14, x14, x13, #63
	mul	x1, x9, x8
	extr	x13, x13, x12, #63
	extr	x12, x12, x1, #63
	mul	x2, x8, x8
	umulh	x8, x8, x8
	adds	x8, x8, x1, lsl #1
	umulh	x1, x9, x9
	mul	x9, x9, x9
	adcs	x9, x9, x12
	adcs	x12, x1, xzr
	cset	w1, hs
	umulh	x3, x10, x10
	mul	x10, x10, x10
	adds	x10, x10, x14
	cset	w14, hs
	adds	x15, x3, x15
	cset	w3, hs
	mul	x4, x11, x11
	adds	x17, x4, x17
	cset	w4, hs
	adds	x12, x12, x13
	adcs	x10, x10, x1
	adcs	x13, x15, x14
	umulh	x11, x11, x11
	adcs	x14, x17, x3
	add	x11, x11, x16, lsr #63
	adc	x11, x11, x4
	lsr	x15, x2, #32
	lsl	x16, x2, #32
	sub	x17, x2, x16
	adds	x16, x16, x8
	lsl	x1, x16, #32
	sub	x3, x16, x1
	adcs	x9, x9, x15
	mov	x8, #-4294967295                ; =0xffffffff00000001
	umulh	x15, x2, x8
	adcs	x17, x17, xzr
	cinc	x15, x15, hs
	adds	x12, x17, x12
	cinc	x15, x15, hs
	adds	x10, x15, x10
	adcs	x13, x13, xzr
	adcs	x14, x14, xzr
	adcs	x11, x11, xzr
	cset	w15, hs
	lsr	x17, x16, #32
	umulh	x16, x16, x8
	adds	x10, x10, x3
	cinc	x16, x16, hs
	adds	x9, x1, x9
	lsl	x1, x9, #32
	sub	x2, x9, x1
	adcs	x12, x12, x17
	adcs	x10, x10, xzr
	cinc	x16, x16, hs
	adds	x13, x16, x13
	adcs	x14, x14, xzr
	adcs	x11, x11, xzr
	cset	w16, hs
	lsr	x17, x9, #32
	umulh	x9, x9, x8
	adds	x13, x13, x2
	cinc	x9, x9, hs
	adds	x12, x1, x12
	lsl	x1, x12, #32
	sub	x2, x12, x1
	adcs	x10, x10, x17
	adcs	x13, x13, xzr
	cinc	x9, x9, hs
	adds	x17, x9, x14
	lsr	x3, x12, #32
	umulh	x12, x12, x8
	adds	x17, x17, x2
	cinc	x12, x12, hs
	adds	x10, x1, x10
	adcs	x13, x13, x3
	adcs	x17, x17, xzr
	cinc	x12, x12, hs
	cmn	x9, x14
	adcs	x9, x12, x11
	adc	x11, x16, x15
	adds	x12, x10, #1
	mov	x14, #-1                        ; =0xffffffffffffffff
	adc	x15, xzr, x14
	asr	x15, x15, #63
	adds	x16, x15, x13
	cinc	x15, x15, hs
	adds	x8, x16, x8
	adc	x15, x15, x14
	asr	x15, x15, #63
	adds	x16, x15, x17
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x1, x15, x9
	cinc	x15, x15, hs
	mov	w2, #-1                         ; =0xffffffff
	adds	x1, x1, x2
	adc	x14, x15, x14
	asr	x14, x14, #63
	cmn	x14, x11
	cinc	x11, x14, hs
	asr	x11, x11, #63
	and	x10, x11, x10
	bic	x12, x12, x11
	orr	x10, x12, x10
	and	x12, x11, x13
	bic	x8, x8, x11
	orr	x8, x8, x12
	and	x12, x11, x17
	bic	x13, x16, x11
	orr	x12, x13, x12
	and	x9, x11, x9
	bic	x11, x1, x11
	stp	x10, x8, [x0]
	orr	x8, x11, x9
	stp	x12, x8, [x0, #16]
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn92
_mk_fn92:                               ; @mk_fn92
	.cfi_startproc
; %bb.0:
	ldp	x12, x11, [x1]
	ldp	x10, x9, [x1, #16]
	ldp	x8, x13, [x2]
	mul	x15, x8, x12
	umulh	x14, x8, x12
	umulh	x16, x8, x11
	mul	x17, x8, x11
	adds	x17, x14, x17
	cinc	x14, x16, hs
	umulh	x16, x8, x10
	mul	x1, x8, x10
	adds	x1, x14, x1
	cinc	x14, x16, hs
	umulh	x16, x8, x9
	mul	x8, x8, x9
	adds	x3, x14, x8
	cinc	x14, x16, hs
	lsr	x16, x15, #32
	lsl	x4, x15, #32
	mov	x8, #-4294967295                ; =0xffffffff00000001
	umulh	x5, x15, x8
	sub	x15, x15, x4
	adds	x15, x3, x15
	cinc	x3, x5, hs
	adds	x17, x4, x17
	adcs	x16, x1, x16
	adcs	x15, x15, xzr
	cinc	x1, x3, hs
	adds	x3, x1, x14
	umulh	x4, x13, x12
	mul	x5, x13, x12
	adds	x17, x17, x5
	lsl	x5, x17, #32
	sub	x6, x17, x5
	cinc	x4, x4, hs
	mul	x7, x13, x11
	adds	x16, x16, x7
	umulh	x7, x13, x11
	cinc	x7, x7, hs
	adds	x16, x16, x4
	cinc	x4, x7, hs
	mul	x7, x13, x10
	adds	x15, x15, x7
	umulh	x7, x13, x10
	cinc	x7, x7, hs
	adds	x15, x15, x4
	cinc	x4, x7, hs
	mul	x7, x13, x9
	adds	x3, x3, x7
	umulh	x13, x13, x9
	cinc	x13, x13, hs
	adds	x3, x3, x4
	cinc	x13, x13, hs
	lsr	x4, x17, #32
	umulh	x17, x17, x8
	adds	x3, x3, x6
	cinc	x17, x17, hs
	adds	x16, x5, x16
	adcs	x4, x15, x4
	adcs	x3, x3, xzr
	cinc	x15, x17, hs
	cmn	x1, x14
	adcs	x15, x15, x13
	mrs	x14, NZCV
	ldp	x17, x13, [x2, #16]
	umulh	x1, x17, x12
	mul	x2, x17, x12
	adds	x16, x16, x2
	mul	x2, x17, x11
	lsl	x5, x16, #32
	sub	x6, x16, x5
	cinc	x1, x1, hs
	adds	x2, x4, x2
	umulh	x4, x17, x11
	cinc	x4, x4, hs
	adds	x1, x2, x1
	mul	x2, x17, x10
	cinc	x4, x4, hs
	adds	x2, x3, x2
	umulh	x3, x17, x10
	cinc	x3, x3, hs
	adds	x2, x2, x4
	umulh	x4, x17, x9
	mul	x17, x17, x9
	cinc	x3, x3, hs
	adds	x15, x15, x17
	cinc	x17, x4, hs
	adds	x15, x15, x3
	cinc	x17, x17, hs
	lsr	x3, x16, #32
	umulh	x16, x16, x8
	adds	x15, x15, x6
	cinc	x16, x16, hs
	adds	x1, x5, x1
	adcs	x2, x2, x3
	adcs	x15, x15, xzr
	cinc	x16, x16, hs
	umulh	x3, x13, x12
	mul	x12, x13, x12
	msr	NZCV, x14
	adcs	x14, x16, x17
	mrs	x16, NZCV
	adds	x12, x1, x12
	umulh	x17, x13, x11
	mul	x11, x13, x11
	lsl	x1, x12, #32
	sub	x4, x12, x1
	cinc	x3, x3, hs
	adds	x11, x2, x11
	cinc	x17, x17, hs
	adds	x11, x11, x3
	umulh	x2, x13, x10
	mul	x10, x13, x10
	cinc	x17, x17, hs
	adds	x10, x15, x10
	cinc	x15, x2, hs
	adds	x10, x10, x17
	umulh	x17, x13, x9
	mul	x9, x13, x9
	cinc	x13, x15, hs
	adds	x9, x14, x9
	cinc	x14, x17, hs
	adds	x9, x9, x13
	cinc	x13, x14, hs
	lsr	x14, x12, #32
	umulh	x12, x12, x8
	adds	x9, x9, x4
	cinc	x12, x12, hs
	adds	x11, x1, x11
	adcs	x10, x10, x14
	adcs	x9, x9, xzr
	cinc	x12, x12, hs
	msr	NZCV, x16
	adcs	x12, x12, x13
	mrs	x13, NZCV
	adds	x14, x11, #1
	mov	x15, #-1                        ; =0xffffffffffffffff
	adc	x16, xzr, x15
	asr	x16, x16, #63
	adds	x17, x16, x10
	cinc	x16, x16, hs
	adds	x8, x17, x8
	adc	x16, x16, x15
	asr	x16, x16, #63
	adds	x17, x16, x9
	cinc	x16, x16, hs
	asr	x16, x16, #63
	adds	x1, x12, x16
	cinc	x16, x16, hs
	mov	w2, #-1                         ; =0xffffffff
	adds	x1, x1, x2
	adc	x15, x16, x15
	asr	x15, x15, #63
	msr	NZCV, x13
	adcs	xzr, x15, xzr
	cinc	x13, x15, hs
	asr	x13, x13, #63
	and	x11, x13, x11
	bic	x14, x14, x13
	orr	x11, x14, x11
	and	x10, x13, x10
	bic	x8, x8, x13
	orr	x8, x8, x10
	and	x9, x13, x9
	bic	x10, x17, x13
	orr	x9, x10, x9
	and	x10, x13, x12
	bic	x12, x1, x13
	stp	x11, x8, [x0]
	orr	x8, x12, x10
	stp	x9, x8, [x0, #16]
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn94
_mk_fn94:                               ; @mk_fn94
	.cfi_startproc
; %bb.0:
	ldp	x8, x9, [x1]
	ldp	x10, x11, [x2]
	adds	x8, x10, x8
	adcs	x9, x11, x9
	ldp	x10, x11, [x1, #16]
	ldp	x12, x13, [x2, #16]
	adcs	x10, x12, x10
	adcs	x11, x13, x11
	mrs	x12, NZCV
	adds	x13, x8, #1
	mov	x14, #-1                        ; =0xffffffffffffffff
	adc	x15, xzr, x14
	asr	x15, x15, #63
	adds	x16, x15, x9
	cinc	x15, x15, hs
	mov	x17, #-4294967295               ; =0xffffffff00000001
	adds	x16, x16, x17
	adc	x15, x15, x14
	asr	x15, x15, #63
	adds	x17, x15, x10
	cinc	x15, x15, hs
	asr	x15, x15, #63
	adds	x1, x15, x11
	cinc	x15, x15, hs
	mov	w2, #-1                         ; =0xffffffff
	adds	x1, x1, x2
	adc	x14, x15, x14
	asr	x14, x14, #63
	msr	NZCV, x12
	adcs	xzr, x14, xzr
	cinc	x12, x14, hs
	asr	x14, x12, #63
	cmp	x12, #0
	csel	x8, x8, x13, lt
	and	x9, x14, x9
	bic	x12, x16, x14
	orr	x9, x12, x9
	and	x10, x14, x10
	bic	x12, x17, x14
	orr	x10, x12, x10
	and	x11, x14, x11
	bic	x12, x1, x14
	stp	x8, x9, [x0]
	orr	x8, x12, x11
	stp	x10, x8, [x0, #16]
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn117
_mk_fn117:                              ; @mk_fn117
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #432
	stp	x28, x27, [sp, #336]            ; 16-byte Folded Spill
	stp	x26, x25, [sp, #352]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #368]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #384]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #400]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #416]            ; 16-byte Folded Spill
	add	x29, sp, #416
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	mov	x8, x1
	ldp	x1, x9, [x0]
	cmp	x9, #33
	b.eq	LBB24_10
; %bb.1:
	cmp	x9, #65
	b.ne	LBB24_16
; %bb.2:
	ldrb	w9, [x1]
	cmp	w9, #4
	b.ne	LBB24_16
; %bb.3:
	mov	x20, x8
	sub	x0, x29, #120
	mov	x19, x1
	mov	w2, #65                         ; =0x41
	mov	w3, #1                          ; =0x1
	bl	_mk_fn105
	ldp	x21, x22, [x29, #-120]
	ldp	x23, x24, [x29, #-104]
	sub	x0, x29, #120
	mov	x1, x19
	mov	w2, #65                         ; =0x41
	mov	w3, #33                         ; =0x21
	bl	_mk_fn105
	cmn	x21, #1
	mov	w8, #-1                         ; =0xffffffff
	cinc	x8, x8, ne
	cmp	x8, x22
	cset	w8, hi
	cmp	x23, #0
	cset	w9, eq
	tst	w9, w8
	cneg	x9, xzr, eq
	mov	x8, #-4294967295                ; =0xffffffff00000001
	cinc	x10, x8, ne
	cmp	x24, x10
	ngcs	xzr, x9
	b.hs	LBB24_16
; %bb.4:
	mov	x9, #-65534                     ; =0xffffffffffff0002
	movk	x9, #0, lsl #16
	ldp	x25, x26, [x29, #-120]
	ldp	x27, x28, [x29, #-104]
	cmn	x25, #1
	mov	w10, #-1                        ; =0xffffffff
	cinc	x10, x10, ne
	cmp	x10, x26
	ccmp	x27, #0, #0, hi
	csel	x8, x9, x8, eq
	cmp	x8, x28
	b.ls	LBB24_16
; %bb.5:
	stp	x21, x22, [x29, #-120]
	stp	x23, x24, [x29, #-104]
Lloh86:
	adrp	x19, l_constinit.22@PAGE
Lloh87:
	add	x19, x19, l_constinit.22@PAGEOFF
	sub	x0, x29, #152
	sub	x1, x29, #120
	mov	x2, x19
	bl	_mk_fn92
	stp	x25, x26, [x29, #-120]
	stp	x27, x28, [x29, #-104]
	sub	x0, x29, #184
	sub	x1, x29, #120
	mov	x2, x19
	bl	_mk_fn92
	sub	x0, x29, #120
	sub	x1, x29, #184
	bl	_mk_fn96
	ldp	x23, x22, [x29, #-120]
	ldp	x21, x19, [x29, #-104]
	sub	x0, x29, #120
	sub	x1, x29, #152
	bl	_mk_fn101
	mov	w0, #0                          ; =0x0
	ldur	x8, [x29, #-120]
	cmp	x8, x23
	b.ne	LBB24_17
; %bb.6:
	ldur	x8, [x29, #-112]
	cmp	x8, x22
	b.ne	LBB24_17
; %bb.7:
	mov	w0, #0                          ; =0x0
	ldur	x8, [x29, #-104]
	cmp	x8, x21
	b.ne	LBB24_17
; %bb.8:
	ldur	x8, [x29, #-96]
	cmp	x8, x19
	b.ne	LBB24_17
; %bb.9:
	ldur	q0, [x29, #-152]
	ldur	q1, [x29, #-136]
	stp	q0, q1, [sp, #96]
	ldur	q2, [x29, #-184]
	ldur	q3, [x29, #-168]
Lloh88:
	adrp	x8, l_constinit.203@PAGE
Lloh89:
	add	x8, x8, l_constinit.203@PAGEOFF
	stp	q2, q3, [sp, #128]
	ldp	q4, q5, [x8]
	stp	q4, q5, [sp, #160]
	stp	q0, q1, [x20]
	stp	q2, q3, [x20, #32]
	mov	w0, #1                          ; =0x1
	stp	q4, q5, [x20, #64]
	b	LBB24_17
LBB24_10:
	ldrb	w20, [x1]
	and	w9, w20, #0xfe
	cmp	w9, #2
	b.ne	LBB24_16
; %bb.11:
	mov	x19, x8
	sub	x0, x29, #120
	mov	w2, #33                         ; =0x21
	mov	w3, #1                          ; =0x1
	bl	_mk_fn105
	ldp	x8, x9, [x29, #-120]
	ldp	x10, x11, [x29, #-104]
	cmn	x8, #1
	mov	w12, #-1                        ; =0xffffffff
	cinc	x12, x12, ne
	cmp	x12, x9
	cset	w12, hi
	cmp	x10, #0
	cset	w13, eq
	tst	w13, w12
	cneg	x12, xzr, eq
	mov	x13, #-4294967295               ; =0xffffffff00000001
	cinc	x13, x13, ne
	cmp	x11, x13
	ngcs	xzr, x12
	b.hs	LBB24_16
; %bb.12:
	stp	x8, x9, [x29, #-120]
	stp	x10, x11, [x29, #-104]
Lloh90:
	adrp	x2, l_constinit.22@PAGE
Lloh91:
	add	x2, x2, l_constinit.22@PAGEOFF
	add	x0, sp, #200
	sub	x1, x29, #120
	bl	_mk_fn92
	sub	x0, x29, #120
	add	x1, sp, #200
	bl	_mk_fn101
	ldp	x28, x27, [x29, #-120]
	ldp	x26, x25, [x29, #-104]
	stp	x28, x27, [sp, #32]
	stp	x26, x25, [sp, #48]
Lloh92:
	adrp	x8, l_constinit.203@PAGE
Lloh93:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q1, q0, [sp]                    ; 32-byte Folded Spill
	stp	q0, q1, [sp, #64]
	mov	w21, #255                       ; =0xff
Lloh94:
	adrp	x22, l_constinit.18@PAGE
Lloh95:
	add	x22, x22, l_constinit.18@PAGEOFF
	b	LBB24_14
LBB24_13:                               ;   in Loop: Header=BB24_14 Depth=1
	sub	x21, x21, #1
	cmn	x21, #1
	b.eq	LBB24_18
LBB24_14:                               ; =>This Inner Loop Header: Depth=1
	sub	x0, x29, #120
	add	x1, sp, #64
	bl	_mk_fn96
	ldur	q0, [x29, #-120]
	ldur	q1, [x29, #-104]
	stp	q0, q1, [sp, #64]
	lsr	x8, x21, #6
	ldr	x8, [x22, x8, lsl #3]
	lsr	x8, x8, x21
	tbz	w8, #0, LBB24_13
; %bb.15:                               ;   in Loop: Header=BB24_14 Depth=1
	add	x0, sp, #64
	sub	x1, x29, #120
	add	x2, sp, #32
	bl	_mk_fn92
	b	LBB24_13
LBB24_16:
	mov	w0, #0                          ; =0x0
LBB24_17:
	ldp	x29, x30, [sp, #416]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #400]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #384]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #368]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #352]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #336]            ; 16-byte Folded Reload
	add	sp, sp, #432
	ret
LBB24_18:
	ldp	x23, x24, [sp, #64]
	ldp	x21, x22, [sp, #80]
	stp	x23, x24, [sp, #64]
	stp	x21, x22, [sp, #80]
	sub	x0, x29, #120
	add	x1, sp, #64
	bl	_mk_fn96
	mov	w0, #0                          ; =0x0
	ldur	x8, [x29, #-120]
	cmp	x28, x8
	b.ne	LBB24_17
; %bb.19:
	ldur	x8, [x29, #-112]
	cmp	x27, x8
	b.ne	LBB24_17
; %bb.20:
	mov	w0, #0                          ; =0x0
	ldur	x8, [x29, #-104]
	cmp	x26, x8
	b.ne	LBB24_17
; %bb.21:
	ldur	x8, [x29, #-96]
	cmp	x25, x8
	b.ne	LBB24_17
; %bb.22:
	stp	x23, x24, [sp, #64]
	stp	x21, x22, [sp, #80]
Lloh96:
	adrp	x2, l_constinit.25@PAGE
Lloh97:
	add	x2, x2, l_constinit.25@PAGEOFF
	sub	x0, x29, #120
	add	x1, sp, #64
	bl	_mk_fn92
	ldur	x8, [x29, #-120]
	and	x8, x8, #0x1
	and	x9, x20, #0x1
	negs	x10, x23
	ngc	x11, xzr
	subs	x12, x11, x24
	sbc	x11, x11, xzr
	asr	x11, x11, #63
	subs	x13, x11, x21
	sbc	x11, x11, xzr
	asr	x11, x11, #63
	subs	x14, x11, x22
	sbc	x11, x11, xzr
	asr	x11, x11, #63
	adds	x10, x11, x10
	mov	w15, w11
	ldur	q0, [sp, #200]
	ldur	q1, [sp, #216]
	adcs	x12, x15, x12
	adcs	x13, x13, xzr
	stp	q0, q1, [x19]
	and	x11, x11, #0xffffffff00000001
	adc	x11, x11, x14
	cmp	x8, x9
	csel	x8, x23, x10, eq
	csel	x9, x24, x12, eq
	stp	x8, x9, [x19, #32]
	csel	x8, x21, x13, eq
	csel	x9, x22, x11, eq
	stp	x8, x9, [x19, #48]
	ldp	q0, q1, [sp]                    ; 32-byte Folded Reload
	stp	q1, q0, [x19, #64]
	mov	w0, #1                          ; =0x1
	b	LBB24_17
	.loh AdrpAdd	Lloh86, Lloh87
	.loh AdrpAdd	Lloh88, Lloh89
	.loh AdrpAdd	Lloh94, Lloh95
	.loh AdrpAdd	Lloh92, Lloh93
	.loh AdrpAdd	Lloh90, Lloh91
	.loh AdrpAdd	Lloh96, Lloh97
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn105
_mk_fn105:                              ; @mk_fn105
	.cfi_startproc
; %bb.0:
	mov	x8, #0                          ; =0x0
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x0]
	cmp	x2, #1
	csinc	x9, x2, xzr, hi
	b	LBB25_2
LBB25_1:                                ;   in Loop: Header=BB25_2 Depth=1
	ldrb	w10, [x1, x10]
	ldrb	w11, [x1, x11]
	lsl	x11, x11, #8
	orr	x10, x11, x10, lsl #16
	ldrb	w11, [x1, x12]
	orr	x10, x10, x11
	ldrb	w11, [x1, x13]
	lsl	x11, x11, #8
	orr	x10, x11, x10, lsl #16
	ldrb	w11, [x1, x14]
	orr	x10, x10, x11
	ldrb	w11, [x1, x15]
	lsl	x11, x11, #8
	orr	x10, x11, x10, lsl #16
	add	x11, x3, x8
	add	x12, x11, #30
	udiv	x13, x12, x9
	msub	x13, x13, x9, x12
	cmp	x12, x2
	csel	x12, x12, x13, lo
	ldrb	w12, [x1, x12]
	orr	x10, x10, x12
	add	x11, x11, #31
	udiv	x12, x11, x9
	msub	x12, x12, x9, x11
	cmp	x11, x2
	csel	x11, x11, x12, lo
	ldrb	w11, [x1, x11]
	lsl	x10, x10, #8
	orr	x10, x10, x11
	str	x10, [x0], #8
	sub	x8, x8, #8
	cmn	x8, #32
	b.eq	LBB25_14
LBB25_2:                                ; =>This Inner Loop Header: Depth=1
	add	x11, x3, x8
	add	x10, x11, #24
	cmp	x10, x2
	b.hs	LBB25_8
; %bb.3:                                ;   in Loop: Header=BB25_2 Depth=1
	add	x11, x11, #25
	cmp	x11, x2
	b.hs	LBB25_9
LBB25_4:                                ;   in Loop: Header=BB25_2 Depth=1
	add	x13, x3, x8
	add	x12, x13, #26
	cmp	x12, x2
	b.hs	LBB25_10
LBB25_5:                                ;   in Loop: Header=BB25_2 Depth=1
	add	x13, x13, #27
	cmp	x13, x2
	b.hs	LBB25_11
LBB25_6:                                ;   in Loop: Header=BB25_2 Depth=1
	add	x15, x3, x8
	add	x14, x15, #28
	cmp	x14, x2
	b.hs	LBB25_12
LBB25_7:                                ;   in Loop: Header=BB25_2 Depth=1
	add	x15, x15, #29
	cmp	x15, x2
	b.lo	LBB25_1
	b	LBB25_13
LBB25_8:                                ;   in Loop: Header=BB25_2 Depth=1
	udiv	x12, x10, x9
	msub	x10, x12, x9, x10
	add	x11, x11, #25
	cmp	x11, x2
	b.lo	LBB25_4
LBB25_9:                                ;   in Loop: Header=BB25_2 Depth=1
	udiv	x12, x11, x9
	msub	x11, x12, x9, x11
	add	x13, x3, x8
	add	x12, x13, #26
	cmp	x12, x2
	b.lo	LBB25_5
LBB25_10:                               ;   in Loop: Header=BB25_2 Depth=1
	udiv	x14, x12, x9
	msub	x12, x14, x9, x12
	add	x13, x13, #27
	cmp	x13, x2
	b.lo	LBB25_6
LBB25_11:                               ;   in Loop: Header=BB25_2 Depth=1
	udiv	x14, x13, x9
	msub	x13, x14, x9, x13
	add	x15, x3, x8
	add	x14, x15, #28
	cmp	x14, x2
	b.lo	LBB25_7
LBB25_12:                               ;   in Loop: Header=BB25_2 Depth=1
	udiv	x16, x14, x9
	msub	x14, x16, x9, x14
	add	x15, x15, #29
	cmp	x15, x2
	b.lo	LBB25_1
LBB25_13:                               ;   in Loop: Header=BB25_2 Depth=1
	udiv	x16, x15, x9
	msub	x15, x16, x9, x15
	b	LBB25_1
LBB25_14:
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn101
_mk_fn101:                              ; @mk_fn101
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #96
	stp	x20, x19, [sp, #64]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x20, x1
	mov	x19, x0
	mov	x0, sp
	bl	_mk_fn96
	add	x0, sp, #32
	mov	x1, sp
	mov	x2, x20
	bl	_mk_fn92
	ldp	x11, x10, [sp, #32]
	ldp	x14, x15, [x20]
	extr	x16, x15, x14, #63
	ldp	x17, x0, [x20, #16]
	extr	x1, x17, x15, #63
	extr	x2, x0, x17, #63
	ldp	x13, x12, [sp, #48]
	mov	x8, #-4294967296                ; =0xffffffff00000000
	adds	x3, x16, x8
	mov	x8, #-1                         ; =0xffffffffffffffff
	adc	x9, xzr, x8
	asr	x9, x9, #63
	adds	x4, x9, x1
	cinc	x9, x9, hs
	asr	x9, x9, #63
	adds	x5, x2, x9
	cinc	x6, x9, hs
	mov	w9, #-1                         ; =0xffffffff
	adds	x5, x5, x9
	adc	x6, x6, x8
	asr	x6, x6, #63
	cmn	x6, x0, lsr #63
	cinc	x6, x6, hs
	asr	x7, x6, #63
	lsr	x6, x6, #63
	eor	w6, w6, #0x1
	and	x16, x7, x16
	bic	x3, x3, x7
	orr	x16, x3, x16
	and	x1, x7, x1
	bic	x3, x4, x7
	orr	x1, x3, x1
	and	x2, x7, x2
	bic	x3, x5, x7
	orr	x2, x3, x2
	add	x3, x14, x14, lsl #1
	add	x3, x3, x6
	cmp	x3, x14
	cset	w14, lo
	adds	x15, x16, x15
	cset	w16, hs
	adds	x17, x1, x17
	cset	w1, hs
	adds	x0, x2, x0
	cset	w2, hs
	adds	x4, x3, #1
	adc	x5, xzr, x8
	adds	x15, x15, x14
	adcs	x16, x17, x16
	adcs	x17, x0, x1
	mrs	x0, NZCV
	asr	x14, x5, #63
	adds	x1, x14, x15
	cinc	x5, x14, hs
	mov	x14, #-4294967295               ; =0xffffffff00000001
	adds	x1, x1, x14
	adc	x5, x5, x8
	asr	x5, x5, #63
	adds	x6, x5, x16
	cinc	x5, x5, hs
	asr	x5, x5, #63
	adds	x7, x5, x17
	cinc	x5, x5, hs
	adds	x7, x7, x9
	adc	x5, x5, x8
	asr	x5, x5, #63
	msr	NZCV, x0
	adcs	xzr, x5, x2
	cinc	x0, x5, hs
	asr	x2, x0, #63
	cmp	x0, #0
	csel	x0, x3, x4, lt
	and	x15, x2, x15
	bic	x1, x1, x2
	orr	x15, x1, x15
	and	x16, x2, x16
	bic	x1, x6, x2
	orr	x16, x1, x16
	and	x17, x2, x17
	bic	x1, x7, x2
	orr	x17, x1, x17
	subs	x11, x11, x0
	ngc	x0, xzr
	subs	x10, x10, x15
	ngc	x15, xzr
	adds	x10, x10, x0
	adc	x15, x15, x0
	asr	x15, x15, #63
	subs	x13, x13, x16
	ngc	x16, xzr
	adds	x13, x15, x13
	adc	x15, x15, x16
	asr	x15, x15, #63
	subs	x12, x12, x17
	ngc	x16, xzr
	adds	x12, x15, x12
	adc	x15, x15, x16
	asr	x15, x15, #63
	mov	w16, w15
	mov	x17, #48607                     ; =0xbddf
	movk	x17, #10692, lsl #16
	movk	x17, #57186, lsl #32
	movk	x17, #55452, lsl #48
	adds	x11, x15, x11
	add	x17, x11, x17
	adcs	x10, x16, x10
	adcs	x13, x13, xzr
	and	x15, x15, #0xffffffff00000001
	adc	x12, x15, x12
	mov	x15, #16928                     ; =0x4220
	movk	x15, #54843, lsl #16
	movk	x15, #8349, lsl #32
	movk	x15, #10083, lsl #48
	cmp	x11, x15
	cset	w11, hi
	adds	x10, x10, x11
	cset	w11, hs
	mov	x15, #12432                     ; =0x3090
	movk	x15, #30852, lsl #16
	movk	x15, #1485, lsl #32
	movk	x15, #44272, lsl #48
	adds	x10, x10, x15
	adcs	x11, x13, x11
	cset	w13, hs
	mov	x15, #11990                     ; =0x2ed6
	movk	x15, #63265, lsl #16
	movk	x15, #8363, lsl #32
	movk	x15, #58786, lsl #48
	adds	x11, x11, x15
	adcs	x12, x12, x13
	cset	w13, hs
	mov	x15, #18484                     ; =0x4834
	movk	x15, #1159, lsl #16
	movk	x15, #1565, lsl #32
	movk	x15, #56368, lsl #48
	adds	x16, x12, x15
	adds	x0, x17, #1
	adc	x1, xzr, x8
	asr	x1, x1, #63
	adds	x2, x1, x10
	cinc	x1, x1, hs
	adds	x14, x2, x14
	adc	x1, x1, x8
	asr	x1, x1, #63
	adds	x2, x1, x11
	cinc	x1, x1, hs
	asr	x1, x1, #63
	adds	x16, x1, x16
	cinc	x1, x1, hs
	adds	x9, x16, x9
	adc	x8, x1, x8
	adds	x12, x12, x15
	asr	x8, x8, #63
	adcs	xzr, x8, x13
	cinc	x8, x8, hs
	asr	x13, x8, #63
	cmp	x8, #0
	csel	x8, x17, x0, lt
	and	x10, x13, x10
	bic	x14, x14, x13
	orr	x10, x14, x10
	and	x11, x13, x11
	bic	x14, x2, x13
	orr	x11, x14, x11
	and	x12, x13, x12
	bic	x9, x9, x13
	stp	x8, x10, [x19]
	orr	x8, x9, x12
	stp	x11, x8, [x19, #16]
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn118
_mk_fn118:                              ; @mk_fn118
	.cfi_startproc
; %bb.0:
	stp	x20, x19, [sp, #-32]!           ; 16-byte Folded Spill
	stp	x29, x30, [sp, #16]             ; 16-byte Folded Spill
	add	x29, sp, #16
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x19, x2
	mov	x20, x0
	movi.2d	v0, #0000000000000000
	stur	q0, [x0, #1]
	stur	q0, [x0, #17]
	stur	q0, [x0, #33]
	stur	q0, [x0, #49]
	mov	x0, x1
	mov	x1, x20
	mov	w2, #65                         ; =0x41
	mov	w3, #1                          ; =0x1
	bl	_mk_fn106
	mov	x0, x19
	mov	x1, x20
	mov	w2, #65                         ; =0x41
	mov	w3, #33                         ; =0x21
	bl	_mk_fn106
	mov	w8, #4                          ; =0x4
	strb	w8, [x20]
	ldp	x29, x30, [sp, #16]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp], #32             ; 16-byte Folded Reload
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn106
_mk_fn106:                              ; @mk_fn106
	.cfi_startproc
; %bb.0:
	add	x9, x3, #31
	cmp	x2, #1
	csinc	x8, x2, xzr, hi
	cmp	x9, x2
	b.hs	LBB28_33
; %bb.1:
	ldr	x10, [x0]
	strb	w10, [x1, x9]
	add	x9, x3, #30
	cmp	x9, x2
	b.hs	LBB28_34
LBB28_2:
	ldr	x10, [x0]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #29
	cmp	x9, x2
	b.hs	LBB28_35
LBB28_3:
	ldr	x10, [x0]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #28
	cmp	x9, x2
	b.hs	LBB28_36
LBB28_4:
	ldr	x10, [x0]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #27
	cmp	x9, x2
	b.hs	LBB28_37
LBB28_5:
	ldr	w10, [x0, #4]
	strb	w10, [x1, x9]
	add	x9, x3, #26
	cmp	x9, x2
	b.hs	LBB28_38
LBB28_6:
	ldr	x10, [x0]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #25
	cmp	x9, x2
	b.hs	LBB28_39
LBB28_7:
	ldrh	w10, [x0, #6]
	strb	w10, [x1, x9]
	add	x9, x3, #24
	cmp	x9, x2
	b.hs	LBB28_40
LBB28_8:
	ldrb	w10, [x0, #7]
	strb	w10, [x1, x9]
	add	x9, x3, #23
	cmp	x9, x2
	b.hs	LBB28_41
LBB28_9:
	ldr	x10, [x0, #8]
	strb	w10, [x1, x9]
	add	x9, x3, #22
	cmp	x9, x2
	b.hs	LBB28_42
LBB28_10:
	ldr	x10, [x0, #8]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #21
	cmp	x9, x2
	b.hs	LBB28_43
LBB28_11:
	ldr	x10, [x0, #8]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #20
	cmp	x9, x2
	b.hs	LBB28_44
LBB28_12:
	ldr	x10, [x0, #8]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #19
	cmp	x9, x2
	b.hs	LBB28_45
LBB28_13:
	ldr	w10, [x0, #12]
	strb	w10, [x1, x9]
	add	x9, x3, #18
	cmp	x9, x2
	b.hs	LBB28_46
LBB28_14:
	ldr	x10, [x0, #8]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #17
	cmp	x9, x2
	b.hs	LBB28_47
LBB28_15:
	ldrh	w10, [x0, #14]
	strb	w10, [x1, x9]
	add	x9, x3, #16
	cmp	x9, x2
	b.hs	LBB28_48
LBB28_16:
	ldrb	w10, [x0, #15]
	strb	w10, [x1, x9]
	add	x9, x3, #15
	cmp	x9, x2
	b.hs	LBB28_49
LBB28_17:
	ldr	x10, [x0, #16]
	strb	w10, [x1, x9]
	add	x9, x3, #14
	cmp	x9, x2
	b.hs	LBB28_50
LBB28_18:
	ldr	x10, [x0, #16]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #13
	cmp	x9, x2
	b.hs	LBB28_51
LBB28_19:
	ldr	x10, [x0, #16]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #12
	cmp	x9, x2
	b.hs	LBB28_52
LBB28_20:
	ldr	x10, [x0, #16]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #11
	cmp	x9, x2
	b.hs	LBB28_53
LBB28_21:
	ldr	w10, [x0, #20]
	strb	w10, [x1, x9]
	add	x9, x3, #10
	cmp	x9, x2
	b.hs	LBB28_54
LBB28_22:
	ldr	x10, [x0, #16]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #9
	cmp	x9, x2
	b.hs	LBB28_55
LBB28_23:
	ldrh	w10, [x0, #22]
	strb	w10, [x1, x9]
	add	x9, x3, #8
	cmp	x9, x2
	b.hs	LBB28_56
LBB28_24:
	ldrb	w10, [x0, #23]
	strb	w10, [x1, x9]
	add	x9, x3, #7
	cmp	x9, x2
	b.hs	LBB28_57
LBB28_25:
	ldr	x10, [x0, #24]
	strb	w10, [x1, x9]
	add	x9, x3, #6
	cmp	x9, x2
	b.hs	LBB28_58
LBB28_26:
	ldr	x10, [x0, #24]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #5
	cmp	x9, x2
	b.hs	LBB28_59
LBB28_27:
	ldr	x10, [x0, #24]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #4
	cmp	x9, x2
	b.hs	LBB28_60
LBB28_28:
	ldr	x10, [x0, #24]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #3
	cmp	x9, x2
	b.hs	LBB28_61
LBB28_29:
	ldr	w10, [x0, #28]
	strb	w10, [x1, x9]
	add	x9, x3, #2
	cmp	x9, x2
	b.hs	LBB28_62
LBB28_30:
	ldr	x10, [x0, #24]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #1
	cmp	x9, x2
	b.hs	LBB28_63
LBB28_31:
	ldrh	w10, [x0, #30]
	strb	w10, [x1, x9]
	cmp	x3, x2
	b.hs	LBB28_64
LBB28_32:
	ldrb	w8, [x0, #31]
	strb	w8, [x1, x3]
	ret
LBB28_33:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0]
	strb	w10, [x1, x9]
	add	x9, x3, #30
	cmp	x9, x2
	b.lo	LBB28_2
LBB28_34:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #29
	cmp	x9, x2
	b.lo	LBB28_3
LBB28_35:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #28
	cmp	x9, x2
	b.lo	LBB28_4
LBB28_36:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #27
	cmp	x9, x2
	b.lo	LBB28_5
LBB28_37:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	w10, [x0, #4]
	strb	w10, [x1, x9]
	add	x9, x3, #26
	cmp	x9, x2
	b.lo	LBB28_6
LBB28_38:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #25
	cmp	x9, x2
	b.lo	LBB28_7
LBB28_39:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrh	w10, [x0, #6]
	strb	w10, [x1, x9]
	add	x9, x3, #24
	cmp	x9, x2
	b.lo	LBB28_8
LBB28_40:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrb	w10, [x0, #7]
	strb	w10, [x1, x9]
	add	x9, x3, #23
	cmp	x9, x2
	b.lo	LBB28_9
LBB28_41:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #8]
	strb	w10, [x1, x9]
	add	x9, x3, #22
	cmp	x9, x2
	b.lo	LBB28_10
LBB28_42:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #8]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #21
	cmp	x9, x2
	b.lo	LBB28_11
LBB28_43:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #8]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #20
	cmp	x9, x2
	b.lo	LBB28_12
LBB28_44:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #8]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #19
	cmp	x9, x2
	b.lo	LBB28_13
LBB28_45:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	w10, [x0, #12]
	strb	w10, [x1, x9]
	add	x9, x3, #18
	cmp	x9, x2
	b.lo	LBB28_14
LBB28_46:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #8]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #17
	cmp	x9, x2
	b.lo	LBB28_15
LBB28_47:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrh	w10, [x0, #14]
	strb	w10, [x1, x9]
	add	x9, x3, #16
	cmp	x9, x2
	b.lo	LBB28_16
LBB28_48:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrb	w10, [x0, #15]
	strb	w10, [x1, x9]
	add	x9, x3, #15
	cmp	x9, x2
	b.lo	LBB28_17
LBB28_49:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #16]
	strb	w10, [x1, x9]
	add	x9, x3, #14
	cmp	x9, x2
	b.lo	LBB28_18
LBB28_50:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #16]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #13
	cmp	x9, x2
	b.lo	LBB28_19
LBB28_51:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #16]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #12
	cmp	x9, x2
	b.lo	LBB28_20
LBB28_52:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #16]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #11
	cmp	x9, x2
	b.lo	LBB28_21
LBB28_53:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	w10, [x0, #20]
	strb	w10, [x1, x9]
	add	x9, x3, #10
	cmp	x9, x2
	b.lo	LBB28_22
LBB28_54:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #16]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #9
	cmp	x9, x2
	b.lo	LBB28_23
LBB28_55:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrh	w10, [x0, #22]
	strb	w10, [x1, x9]
	add	x9, x3, #8
	cmp	x9, x2
	b.lo	LBB28_24
LBB28_56:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrb	w10, [x0, #23]
	strb	w10, [x1, x9]
	add	x9, x3, #7
	cmp	x9, x2
	b.lo	LBB28_25
LBB28_57:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #24]
	strb	w10, [x1, x9]
	add	x9, x3, #6
	cmp	x9, x2
	b.lo	LBB28_26
LBB28_58:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #24]
	lsr	x10, x10, #8
	strb	w10, [x1, x9]
	add	x9, x3, #5
	cmp	x9, x2
	b.lo	LBB28_27
LBB28_59:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #24]
	lsr	x10, x10, #16
	strb	w10, [x1, x9]
	add	x9, x3, #4
	cmp	x9, x2
	b.lo	LBB28_28
LBB28_60:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #24]
	lsr	x10, x10, #24
	strb	w10, [x1, x9]
	add	x9, x3, #3
	cmp	x9, x2
	b.lo	LBB28_29
LBB28_61:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	w10, [x0, #28]
	strb	w10, [x1, x9]
	add	x9, x3, #2
	cmp	x9, x2
	b.lo	LBB28_30
LBB28_62:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldr	x10, [x0, #24]
	lsr	x10, x10, #40
	strb	w10, [x1, x9]
	add	x9, x3, #1
	cmp	x9, x2
	b.lo	LBB28_31
LBB28_63:
	udiv	x10, x9, x8
	msub	x9, x10, x8, x9
	ldrh	w10, [x0, #30]
	strb	w10, [x1, x9]
	cmp	x3, x2
	b.lo	LBB28_32
LBB28_64:
	udiv	x9, x3, x8
	msub	x3, x9, x8, x3
	ldrb	w8, [x0, #31]
	strb	w8, [x1, x3]
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn120
_mk_fn120:                              ; @mk_fn120
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #64
	stp	x20, x19, [sp, #32]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #48]             ; 16-byte Folded Spill
	add	x29, sp, #48
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x19, x1
	mov	x1, x0
	ldr	q0, [x0]
	ldr	d1, [x0, #16]
	ldr	s2, [x0, #24]
	ushll.8h	v2, v2, #0
	ldrb	w8, [x0, #28]
	ldrb	w9, [x0, #29]
	ldrb	w10, [x0, #30]
	ushll2.8h	v3, v0, #0
	ushll2.4s	v4, v3, #0
	ushll.4s	v3, v3, #0
	ushll.8h	v0, v0, #0
	ushll.4s	v5, v0, #0
	ushll2.4s	v0, v0, #0
	ushll.8h	v1, v1, #0
	ushll.4s	v6, v1, #0
	ushll2.4s	v1, v1, #0
	ushll.4s	v2, v2, #0
	ushll2.2d	v7, v2, #0
	movi.2d	v16, #0x000000000000ff
	and.16b	v7, v7, v16
	ushll.2d	v2, v2, #0
	and.16b	v2, v2, v16
	uaddl.2d	v16, v0, v1
	uaddl2.2d	v0, v0, v1
	uaddl2.2d	v1, v5, v6
	uaddl.2d	v5, v5, v6
	add.2d	v2, v5, v2
	add.2d	v1, v1, v7
	uaddw2.2d	v1, v1, v3
	uaddw2.2d	v0, v0, v4
	add.2d	v0, v1, v0
	uaddw.2d	v1, v2, v3
	uaddw.2d	v2, v16, v4
	add.2d	v1, v1, v2
	add.2d	v0, v1, v0
	addp.2d	d0, v0
	fmov	x11, d0
	add	x8, x11, x8
	add	x9, x9, x10
	add	x8, x8, x9
	ldrb	w9, [x0, #31]
	orr	x20, x8, x9
	mov	x0, sp
	mov	w2, #32                         ; =0x20
	mov	x3, #0                          ; =0x0
	bl	_mk_fn105
	ldp	x10, x11, [sp]
	ldp	x8, x9, [sp, #16]
	mov	x12, #9553                      ; =0x2551
	movk	x12, #64611, lsl #16
	movk	x12, #51906, lsl #32
	movk	x12, #62393, lsl #48
	cmp	x10, x12
	mov	x12, #40580                     ; =0x9e84
	movk	x12, #42775, lsl #16
	movk	x12, #64173, lsl #32
	movk	x12, #48358, lsl #48
	cinc	x12, x12, lo
	cmn	x8, #1
	ccmp	x12, x11, #2, eq
	mov	x12, #-4294967296               ; =0xffffffff00000000
	cinc	x12, x12, hi
	cmp	x20, #0
	ccmp	x12, x9, #0, ne
	b.hi	LBB29_2
; %bb.1:
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #48]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #32]             ; 16-byte Folded Reload
	add	sp, sp, #64
	ret
LBB29_2:
	stp	x10, x11, [x19]
	mov	w0, #1                          ; =0x1
	stp	x8, x9, [x19, #16]
	ldp	x29, x30, [sp, #48]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #32]             ; 16-byte Folded Reload
	add	sp, sp, #64
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn116
_mk_fn116:                              ; @mk_fn116
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #176
	stp	x22, x21, [sp, #128]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #144]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #160]            ; 16-byte Folded Spill
	add	x29, sp, #160
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	mov	x20, x1
	mov	x19, x0
Lloh98:
	adrp	x8, l_constinit.203@PAGE
Lloh99:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #64]
	mov	w21, #255                       ; =0xff
Lloh100:
	adrp	x22, l_constinit.86@PAGE
Lloh101:
	add	x22, x22, l_constinit.86@PAGEOFF
	b	LBB30_2
LBB30_1:                                ;   in Loop: Header=BB30_2 Depth=1
	sub	x21, x21, #1
	cmn	x21, #1
	b.eq	LBB30_4
LBB30_2:                                ; =>This Inner Loop Header: Depth=1
	sub	x0, x29, #64
	add	x1, sp, #64
	bl	_mk_fn96
	ldp	q0, q1, [x29, #-64]
	stp	q0, q1, [sp, #64]
	lsr	x8, x21, #6
	ldr	x8, [x22, x8, lsl #3]
	lsr	x8, x8, x21
	tbz	w8, #0, LBB30_1
; %bb.3:                                ;   in Loop: Header=BB30_2 Depth=1
	add	x0, sp, #64
	sub	x1, x29, #64
	add	x2, x20, #64
	bl	_mk_fn92
	b	LBB30_1
LBB30_4:
	sub	x0, x29, #64
	add	x2, sp, #64
	mov	x1, x20
	bl	_mk_fn92
Lloh102:
	adrp	x21, l_constinit.25@PAGE
Lloh103:
	add	x21, x21, l_constinit.25@PAGEOFF
	mov	x22, sp
	mov	x0, sp
	sub	x1, x29, #64
	mov	x2, x21
	bl	_mk_fn92
	sub	x0, x29, #64
	add	x1, x20, #32
	add	x2, sp, #64
	bl	_mk_fn92
	add	x0, x22, #32
	sub	x1, x29, #64
	mov	x2, x21
	bl	_mk_fn92
	ldp	q0, q1, [sp]
	stp	q0, q1, [x19]
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [x19, #32]
	ldp	x29, x30, [sp, #160]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #144]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #128]            ; 16-byte Folded Reload
	add	sp, sp, #176
	ret
	.loh AdrpAdd	Lloh100, Lloh101
	.loh AdrpAdd	Lloh98, Lloh99
	.loh AdrpAdd	Lloh102, Lloh103
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn121
_mk_fn121:                              ; @mk_fn121
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #448
	stp	x28, x27, [sp, #352]            ; 16-byte Folded Spill
	stp	x26, x25, [sp, #368]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #384]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #400]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #416]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #432]            ; 16-byte Folded Spill
	add	x29, sp, #432
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	ldr	q0, [x0]
	stur	q0, [x29, #-112]
	ldr	q0, [x2]
	ldr	d1, [x2, #16]
	ldr	s2, [x2, #24]
	ushll.8h	v2, v2, #0
	ldrb	w8, [x2, #28]
	ldrb	w9, [x2, #29]
	ldrb	w10, [x2, #30]
	ushll2.8h	v3, v0, #0
	ushll2.4s	v4, v3, #0
	ushll.4s	v3, v3, #0
	ushll.8h	v0, v0, #0
	ushll.4s	v5, v0, #0
	ushll2.4s	v6, v0, #0
	ushll.8h	v0, v1, #0
	ushll.4s	v1, v0, #0
	ushll2.4s	v7, v0, #0
	ushll.4s	v2, v2, #0
	ushll2.2d	v16, v2, #0
	movi.2d	v0, #0x000000000000ff
	and.16b	v16, v16, v0
	ushll.2d	v2, v2, #0
	and.16b	v2, v2, v0
	uaddl.2d	v17, v6, v7
	uaddl2.2d	v6, v6, v7
	uaddl2.2d	v7, v5, v1
	uaddl.2d	v1, v5, v1
	add.2d	v1, v1, v2
	add.2d	v2, v7, v16
	uaddw2.2d	v2, v2, v3
	uaddw2.2d	v5, v6, v4
	add.2d	v2, v2, v5
	uaddw.2d	v1, v1, v3
	uaddw.2d	v3, v17, v4
	add.2d	v1, v1, v3
	add.2d	v1, v1, v2
	addp.2d	d1, v1
	fmov	x11, d1
	add	x8, x11, x8
	add	x9, x9, x10
	add	x8, x8, x9
	ldrb	w9, [x2, #31]
	orr	x8, x8, x9
	cbz	x8, LBB31_15
; %bb.1:
	ldr	q1, [x3]
	ldr	d2, [x3, #16]
	ldr	s3, [x3, #24]
	ushll.8h	v3, v3, #0
	ldrb	w8, [x3, #28]
	ldrb	w9, [x3, #29]
	ldrb	w10, [x3, #30]
	ushll2.8h	v4, v1, #0
	ushll2.4s	v5, v4, #0
	ushll.4s	v4, v4, #0
	ushll.8h	v1, v1, #0
	ushll.4s	v6, v1, #0
	ushll2.4s	v1, v1, #0
	ushll.8h	v2, v2, #0
	ushll.4s	v7, v2, #0
	ushll2.4s	v2, v2, #0
	ushll.4s	v3, v3, #0
	ushll2.2d	v16, v3, #0
	and.16b	v16, v16, v0
	ushll.2d	v3, v3, #0
	and.16b	v0, v3, v0
	uaddl.2d	v3, v1, v2
	uaddl2.2d	v1, v1, v2
	uaddl2.2d	v2, v6, v7
	uaddl.2d	v6, v6, v7
	add.2d	v0, v6, v0
	add.2d	v2, v2, v16
	uaddw2.2d	v2, v2, v4
	uaddw2.2d	v1, v1, v5
	add.2d	v1, v2, v1
	uaddw.2d	v0, v0, v4
	uaddw.2d	v2, v3, v5
	add.2d	v0, v0, v2
	add.2d	v0, v0, v1
	addp.2d	d0, v0
	fmov	x11, d0
	add	x8, x11, x8
	add	x9, x9, x10
	add	x8, x8, x9
	ldrb	w9, [x3, #31]
	orr	x8, x8, x9
	cbz	x8, LBB31_15
; %bb.2:
	cbz	w4, LBB31_4
; %bb.3:
	ldrsb	w8, [x3]
	tbnz	w8, #31, LBB31_15
LBB31_4:
	mov	x21, x2
	mov	x20, x3
	mov	x28, x4
	mov	x19, x1
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #192]
	stp	q0, q0, [sp, #256]
Lloh104:
	adrp	x8, l_constinit.203@PAGE
Lloh105:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #224]
	sub	x0, x29, #112
	add	x1, sp, #192
	bl	_mk_fn117
	cbz	w0, LBB31_16
; %bb.5:
	mov	x23, #40580                     ; =0x9e84
	movk	x23, #42775, lsl #16
	movk	x23, #64173, lsl #32
	movk	x23, #48358, lsl #48
	mov	x24, #9553                      ; =0x2551
	movk	x24, #64611, lsl #16
	movk	x24, #51906, lsl #32
	movk	x24, #62393, lsl #48
	add	x0, sp, #64
	mov	x1, x21
	mov	w2, #32                         ; =0x20
	mov	x3, #0                          ; =0x0
	bl	_mk_fn105
	ldp	x21, x22, [sp, #64]
	ldp	x25, x26, [sp, #80]
	add	x0, sp, #64
	mov	x1, x20
	mov	w2, #32                         ; =0x20
	mov	x3, #0                          ; =0x0
	bl	_mk_fn105
	cmp	x21, x24
	cinc	x8, x23, lo
	cmp	x22, x8
	ngcs	xzr, xzr
	ccmn	x25, #1, #0, hs
	mov	x8, #-4294967296                ; =0xffffffff00000000
	cinc	x9, x8, ne
	cmp	x9, x26
	b.ls	LBB31_15
; %bb.6:
	stp	x26, x25, [sp, #16]             ; 16-byte Folded Spill
	mov	x9, #40581                      ; =0x9e85
	movk	x9, #42775, lsl #16
	movk	x9, #64173, lsl #32
	movk	x9, #48358, lsl #48
	ldp	x20, x25, [sp, #64]
	ldp	x26, x27, [sp, #80]
	cmp	x20, x24
	csel	x9, x9, x23, lo
	cmn	x26, #1
	ccmp	x9, x25, #2, eq
	cinc	x8, x8, hi
	cmp	x8, x27
	b.ls	LBB31_15
; %bb.7:
	cbz	w28, LBB31_9
; %bb.8:
	mov	x8, #37544                      ; =0x92a8
	movk	x8, #32305, lsl #16
	movk	x8, #58721, lsl #32
	movk	x8, #31196, lsl #48
	cmp	x20, x8
	cset	w8, hi
	adds	x8, x25, x8
	cset	w9, hs
	mov	x10, #53058                     ; =0xcf42
	movk	x10, #54155, lsl #16
	movk	x10, #32086, lsl #32
	movk	x10, #56947, lsl #48
	cmp	x10, x8
	ngcs	xzr, x9
	cset	w8, lo
	adds	x8, x8, x26
	cset	w9, hs
	extr	x8, x9, x8, #63
	cmp	x8, #0
	cset	w8, ne
	adds	x8, x8, x27
	cset	w9, hs
	mov	x10, #9223372034707292160       ; =0x7fffffff80000000
	cmp	x10, x8
	ngcs	xzr, x9
	b.lo	LBB31_15
LBB31_9:
	add	x0, sp, #64
	mov	x1, x19
	mov	w2, #32                         ; =0x20
	mov	x3, #0                          ; =0x0
	bl	_mk_fn105
Lloh106:
	adrp	x2, l_constinit.95@PAGE
Lloh107:
	add	x2, x2, l_constinit.95@PAGEOFF
	add	x0, sp, #160
	add	x1, sp, #64
	bl	_mk_fn90
	stp	x20, x25, [sp, #64]
	stp	x26, x27, [sp, #80]
	sub	x0, x29, #144
	add	x1, sp, #64
	bl	_mk_fn104
	add	x0, sp, #32
	sub	x1, x29, #144
	add	x2, sp, #160
	bl	_mk_fn93
	stp	x21, x22, [sp, #64]
	ldp	x24, x23, [sp, #16]             ; 16-byte Folded Reload
	stp	x23, x24, [sp, #80]
	add	x0, sp, #160
	sub	x1, x29, #144
	add	x2, sp, #64
	bl	_mk_fn93
	add	x0, sp, #64
	add	x1, sp, #32
	add	x2, sp, #160
	add	x3, sp, #192
	bl	_mk_fn115
	ldp	x27, x28, [sp, #128]
	ldp	x20, x19, [sp, #144]
	orr	x8, x28, x27
	orr	x9, x20, x19
	orr	x8, x8, x9
	cbz	x8, LBB31_15
; %bb.10:
	ldp	x26, x25, [sp, #64]
	ldp	x9, x8, [sp, #80]
	stp	x8, x9, [sp]                    ; 16-byte Folded Spill
	stp	x21, x22, [sp, #64]
	stp	x23, x24, [sp, #80]
Lloh108:
	adrp	x2, l_constinit.22@PAGE
Lloh109:
	add	x2, x2, l_constinit.22@PAGEOFF
	add	x0, sp, #160
	add	x1, sp, #64
	bl	_mk_fn92
	stp	x27, x28, [sp, #32]
	stp	x20, x19, [sp, #48]
	add	x0, sp, #64
	add	x1, sp, #160
	add	x2, sp, #32
	bl	_mk_fn92
	ldr	x8, [sp, #64]
	cmp	x26, x8
	b.ne	LBB31_17
; %bb.11:
	ldr	x8, [sp, #72]
	cmp	x25, x8
	b.ne	LBB31_17
; %bb.12:
	ldr	x8, [sp, #80]
	ldr	x9, [sp, #8]                    ; 8-byte Folded Reload
	cmp	x9, x8
	b.ne	LBB31_17
; %bb.13:
	ldr	x8, [sp, #88]
	ldr	x9, [sp]                        ; 8-byte Folded Reload
	cmp	x9, x8
	b.ne	LBB31_17
; %bb.14:
	mov	w0, #1                          ; =0x1
	b	LBB31_16
LBB31_15:
	mov	w0, #0                          ; =0x0
LBB31_16:
	ldp	x29, x30, [sp, #432]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #416]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #400]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #384]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #368]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #352]            ; 16-byte Folded Reload
	add	sp, sp, #448
	ret
LBB31_17:
	mov	w0, #0                          ; =0x0
	mov	x8, #55982                      ; =0xdaae
	movk	x8, #924, lsl #16
	movk	x8, #13629, lsl #32
	movk	x8, #3142, lsl #48
	cmp	x21, x8
	mov	x8, #24955                      ; =0x617b
	movk	x8, #22760, lsl #16
	movk	x8, #1363, lsl #32
	movk	x8, #17177, lsl #48
	cinc	x8, x8, lo
	cmp	x8, x22
	b.ls	LBB31_16
; %bb.18:
	ldp	x10, x9, [sp, #16]              ; 16-byte Folded Reload
	orr	x8, x10, x9
	cbnz	x8, LBB31_16
; %bb.19:
	stp	x21, x22, [sp, #64]
	stp	x9, x10, [sp, #80]
Lloh110:
	adrp	x2, l_constinit.95@PAGE
Lloh111:
	add	x2, x2, l_constinit.95@PAGEOFF
	add	x0, sp, #160
	add	x1, sp, #64
	bl	_mk_fn94
Lloh112:
	adrp	x2, l_constinit.22@PAGE
Lloh113:
	add	x2, x2, l_constinit.22@PAGEOFF
	add	x0, sp, #32
	add	x1, sp, #160
	bl	_mk_fn92
	stp	x27, x28, [sp, #160]
	stp	x20, x19, [sp, #176]
	add	x0, sp, #64
	add	x1, sp, #32
	add	x2, sp, #160
	bl	_mk_fn92
	mov	w0, #0                          ; =0x0
	ldr	x8, [sp, #64]
	cmp	x26, x8
	b.ne	LBB31_16
; %bb.20:
	ldr	x8, [sp, #72]
	cmp	x25, x8
	b.ne	LBB31_16
; %bb.21:
	ldp	x8, x9, [sp, #80]
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	cmp	x10, x8
	ldr	x8, [sp]                        ; 8-byte Folded Reload
	ccmp	x8, x9, #0, eq
	cset	w0, eq
	b	LBB31_16
	.loh AdrpAdd	Lloh104, Lloh105
	.loh AdrpAdd	Lloh106, Lloh107
	.loh AdrpAdd	Lloh108, Lloh109
	.loh AdrpAdd	Lloh112, Lloh113
	.loh AdrpAdd	Lloh110, Lloh111
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn90
_mk_fn90:                               ; @mk_fn90
	.cfi_startproc
; %bb.0:
	ldp	x8, x9, [x1]
	ldp	x10, x11, [x2]
	subs	x10, x8, x10
	ngc	x12, xzr
	adds	x11, x11, x12, lsr #63
	cset	w12, hs
	subs	x11, x9, x11
	ngc	x12, x12
	ldp	x13, x14, [x2, #16]
	adds	x12, x13, x12, lsr #63
	cset	w13, hs
	ldp	x15, x16, [x1, #16]
	subs	x12, x15, x12
	ngc	x13, x13
	adds	x13, x14, x13, lsr #63
	cset	w14, hs
	subs	x13, x16, x13
	ngc	x14, x14
	lsr	x17, x14, #63
	asr	x14, x14, #63
	sub	x17, x17, #1
	and	x8, x8, x14
	and	x10, x17, x10
	orr	x8, x10, x8
	and	x9, x9, x14
	and	x10, x17, x11
	orr	x9, x10, x9
	and	x10, x15, x14
	and	x11, x17, x12
	orr	x10, x11, x10
	and	x11, x16, x14
	and	x12, x17, x13
	stp	x8, x9, [x0]
	orr	x8, x12, x11
	stp	x10, x8, [x0, #16]
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn104
_mk_fn104:                              ; @mk_fn104
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #144
	stp	x22, x21, [sp, #96]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #112]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #128]            ; 16-byte Folded Spill
	add	x29, sp, #128
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	mov	x19, x0
Lloh114:
	adrp	x2, l_constinit.98@PAGE
Lloh115:
	add	x2, x2, l_constinit.98@PAGEOFF
	mov	x0, sp
	bl	_mk_fn93
Lloh116:
	adrp	x8, l_constinit.99@PAGE
Lloh117:
	add	x8, x8, l_constinit.99@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #32]
	mov	w20, #255                       ; =0xff
Lloh118:
	adrp	x21, l_constinit.97@PAGE
Lloh119:
	add	x21, x21, l_constinit.97@PAGEOFF
	b	LBB33_2
LBB33_1:                                ;   in Loop: Header=BB33_2 Depth=1
	sub	x20, x20, #1
	cmn	x20, #1
	b.eq	LBB33_4
LBB33_2:                                ; =>This Inner Loop Header: Depth=1
	add	x0, sp, #64
	add	x1, sp, #32
	add	x2, sp, #32
	bl	_mk_fn93
	ldp	q0, q1, [sp, #64]
	stp	q0, q1, [sp, #32]
	lsr	x8, x20, #6
	ldr	x8, [x21, x8, lsl #3]
	lsr	x8, x8, x20
	tbz	w8, #0, LBB33_1
; %bb.3:                                ;   in Loop: Header=BB33_2 Depth=1
	add	x0, sp, #32
	add	x1, sp, #64
	mov	x2, sp
	bl	_mk_fn93
	b	LBB33_1
LBB33_4:
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [x19]
	ldp	x29, x30, [sp, #128]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #112]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #96]             ; 16-byte Folded Reload
	add	sp, sp, #144
	ret
	.loh AdrpAdd	Lloh118, Lloh119
	.loh AdrpAdd	Lloh116, Lloh117
	.loh AdrpAdd	Lloh114, Lloh115
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn93
_mk_fn93:                               ; @mk_fn93
	.cfi_startproc
; %bb.0:
	stp	x22, x21, [sp, #-32]!           ; 16-byte Folded Spill
	stp	x20, x19, [sp, #16]             ; 16-byte Folded Spill
	.cfi_def_cfa_offset 32
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	ldp	x16, x12, [x1]
	ldp	x11, x10, [x1, #16]
	ldp	x8, x1, [x2]
	mul	x15, x8, x16
	umulh	x9, x8, x16
	umulh	x13, x8, x12
	mul	x14, x8, x12
	adds	x3, x9, x14
	cinc	x9, x13, hs
	umulh	x13, x8, x11
	mul	x14, x8, x11
	adds	x4, x9, x14
	cinc	x9, x13, hs
	umulh	x13, x8, x10
	mul	x8, x8, x10
	adds	x5, x9, x8
	cinc	x17, x13, hs
	mov	x9, #48207                      ; =0xbc4f
	movk	x9, #60928, lsl #16
	movk	x9, #51370, lsl #32
	movk	x9, #52433, lsl #48
	mul	x6, x15, x9
	mov	x13, #9553                      ; =0x2551
	movk	x13, #64611, lsl #16
	movk	x13, #51906, lsl #32
	movk	x13, #62393, lsl #48
	umulh	x8, x6, x13
	mul	x14, x6, x13
	cmn	x14, x15
	cinc	x8, x8, hs
	mov	x14, #40580                     ; =0x9e84
	movk	x14, #42775, lsl #16
	movk	x14, #64173, lsl #32
	movk	x14, #48358, lsl #48
	umulh	x7, x6, x14
	mul	x19, x6, x14
	adds	x3, x19, x3
	cinc	x7, x7, hs
	adds	x3, x3, x8
	cinc	x7, x7, hs
	mov	x8, #-1                         ; =0xffffffffffffffff
	umulh	x19, x6, x8
	mneg	x15, x15, x9
	adds	x15, x4, x15
	cinc	x4, x19, hs
	adds	x7, x15, x7
	cinc	x4, x4, hs
	mov	x15, #-4294967296               ; =0xffffffff00000000
	umulh	x19, x6, x15
	neg	x6, x6, lsl #32
	adds	x5, x5, x6
	cinc	x6, x19, hs
	adds	x4, x5, x4
	cinc	x6, x6, hs
	adds	x5, x6, x17
	umulh	x19, x1, x16
	mul	x20, x1, x16
	adds	x3, x3, x20
	cinc	x19, x19, hs
	umulh	x20, x1, x12
	mul	x21, x1, x12
	adds	x7, x7, x21
	cinc	x20, x20, hs
	adds	x7, x7, x19
	cinc	x19, x20, hs
	umulh	x20, x1, x11
	mul	x21, x1, x11
	adds	x4, x4, x21
	cinc	x20, x20, hs
	adds	x4, x4, x19
	cinc	x19, x20, hs
	umulh	x20, x1, x10
	mul	x1, x1, x10
	adds	x1, x5, x1
	cinc	x5, x20, hs
	adds	x19, x1, x19
	cinc	x20, x5, hs
	mul	x5, x3, x9
	umulh	x1, x5, x13
	mul	x21, x5, x13
	cmn	x21, x3
	cinc	x1, x1, hs
	umulh	x21, x5, x14
	mul	x22, x5, x14
	adds	x7, x22, x7
	cinc	x21, x21, hs
	adds	x1, x7, x1
	cinc	x7, x21, hs
	umulh	x21, x5, x8
	mneg	x3, x3, x9
	adds	x3, x4, x3
	cinc	x21, x21, hs
	adds	x4, x3, x7
	cinc	x3, x21, hs
	umulh	x7, x5, x15
	neg	x5, x5, lsl #32
	adds	x5, x19, x5
	cinc	x7, x7, hs
	adds	x5, x5, x3
	cinc	x3, x7, hs
	cmn	x6, x17
	adcs	x3, x3, x20
	mrs	x17, NZCV
	ldp	x6, x2, [x2, #16]
	umulh	x7, x6, x16
	mul	x19, x6, x16
	adds	x1, x1, x19
	umulh	x19, x6, x12
	mul	x20, x6, x12
	cinc	x7, x7, hs
	adds	x4, x4, x20
	cinc	x19, x19, hs
	adds	x4, x4, x7
	umulh	x7, x6, x11
	mul	x20, x6, x11
	cinc	x19, x19, hs
	adds	x5, x5, x20
	cinc	x7, x7, hs
	adds	x5, x5, x19
	umulh	x19, x6, x10
	mul	x6, x6, x10
	cinc	x7, x7, hs
	adds	x3, x3, x6
	cinc	x6, x19, hs
	adds	x3, x3, x7
	cinc	x6, x6, hs
	mul	x7, x1, x9
	umulh	x19, x7, x13
	mul	x20, x7, x13
	cmn	x20, x1
	cinc	x19, x19, hs
	umulh	x20, x7, x14
	mul	x21, x7, x14
	adds	x4, x21, x4
	cinc	x20, x20, hs
	adds	x4, x4, x19
	cinc	x19, x20, hs
	umulh	x20, x7, x8
	mneg	x1, x1, x9
	adds	x1, x5, x1
	cinc	x5, x20, hs
	adds	x1, x1, x19
	cinc	x5, x5, hs
	umulh	x19, x7, x15
	neg	x7, x7, lsl #32
	adds	x3, x3, x7
	cinc	x7, x19, hs
	adds	x3, x3, x5
	cinc	x5, x7, hs
	umulh	x7, x2, x16
	mul	x16, x2, x16
	msr	NZCV, x17
	adcs	x17, x5, x6
	mrs	x5, NZCV
	adds	x16, x4, x16
	umulh	x4, x2, x12
	mul	x12, x2, x12
	cinc	x6, x7, hs
	adds	x12, x1, x12
	cinc	x1, x4, hs
	adds	x12, x12, x6
	umulh	x4, x2, x11
	mul	x11, x2, x11
	cinc	x1, x1, hs
	adds	x11, x3, x11
	cinc	x3, x4, hs
	adds	x11, x11, x1
	umulh	x1, x2, x10
	mul	x10, x2, x10
	cinc	x2, x3, hs
	adds	x10, x17, x10
	cinc	x17, x1, hs
	adds	x10, x10, x2
	cinc	x17, x17, hs
	mul	x1, x16, x9
	umulh	x2, x1, x13
	mul	x13, x1, x13
	cmn	x13, x16
	cinc	x13, x2, hs
	umulh	x2, x1, x14
	mul	x14, x1, x14
	adds	x12, x14, x12
	cinc	x14, x2, hs
	adds	x12, x12, x13
	cinc	x13, x14, hs
	umulh	x14, x1, x8
	mneg	x9, x16, x9
	adds	x9, x11, x9
	cinc	x11, x14, hs
	adds	x9, x9, x13
	cinc	x11, x11, hs
	umulh	x13, x1, x15
	neg	x14, x1, lsl #32
	adds	x10, x10, x14
	cinc	x13, x13, hs
	adds	x10, x10, x11
	cinc	x11, x13, hs
	msr	NZCV, x5
	adcs	x11, x11, x17
	mrs	x13, NZCV
	mov	x14, #55983                     ; =0xdaaf
	movk	x14, #924, lsl #16
	movk	x14, #13629, lsl #32
	movk	x14, #3142, lsl #48
	adds	x14, x12, x14
	adc	x15, xzr, x8
	asr	x15, x15, #63
	adds	x16, x15, x9
	cinc	x15, x15, hs
	mov	x17, #24956                     ; =0x617c
	movk	x17, #22760, lsl #16
	movk	x17, #1362, lsl #32
	movk	x17, #17177, lsl #48
	adds	x16, x16, x17
	adc	x15, x15, x8
	asr	x15, x15, #63
	adds	x17, x10, x15
	cinc	x15, x15, hs
	adds	x17, x17, #1
	adc	x15, x15, x8
	asr	x15, x15, #63
	adds	x1, x11, x15
	cinc	x15, x15, hs
	mov	x2, #4294967296                 ; =0x100000000
	adds	x1, x1, x2
	adc	x8, x15, x8
	asr	x8, x8, #63
	msr	NZCV, x13
	adcs	xzr, x8, xzr
	cinc	x8, x8, hs
	asr	x8, x8, #63
	and	x12, x8, x12
	bic	x13, x14, x8
	orr	x12, x13, x12
	and	x9, x8, x9
	bic	x13, x16, x8
	orr	x9, x13, x9
	and	x10, x8, x10
	bic	x13, x17, x8
	orr	x10, x13, x10
	and	x11, x8, x11
	bic	x8, x1, x8
	stp	x12, x9, [x0]
	orr	x8, x8, x11
	stp	x10, x8, [x0, #16]
	ldp	x20, x19, [sp, #16]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp], #32             ; 16-byte Folded Reload
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn115
_mk_fn115:                              ; @mk_fn115
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-96]!           ; 16-byte Folded Spill
	stp	x26, x25, [sp, #16]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #32]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #48]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #64]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	mov	w9, #6944                       ; =0x1b20
Lloh120:
	adrp	x16, ___chkstk_darwin@GOTPAGE
Lloh121:
	ldr	x16, [x16, ___chkstk_darwin@GOTPAGEOFF]
	blr	x16
	sub	sp, sp, #1, lsl #12             ; =4096
	sub	sp, sp, #2848
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	mov	x22, x3
	stp	x1, x2, [sp, #56]               ; 16-byte Folded Spill
	mov	x21, x0
	movi.2d	v0, #0000000000000000
	str	q0, [sp, #6736]
	str	q0, [sp, #6752]
	str	q0, [sp, #6800]
	str	q0, [sp, #6816]
Lloh122:
	adrp	x8, l_constinit.203@PAGE
Lloh123:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q16, q17, [x8]
	str	q16, [sp, #6768]
	str	q17, [sp, #6784]
	ldr	q2, [sp, #6736]
	ldr	q0, [sp, #6736]
	ldr	q3, [sp, #6752]
	ldr	q1, [sp, #6736]
	str	q3, [sp, #3296]
	str	q2, [sp, #3280]
	ldr	q3, [sp, #6800]
	ldr	q4, [sp, #6800]
	ldr	q5, [sp, #6816]
	ldr	q2, [sp, #6800]
	str	q5, [sp, #3360]
	str	q3, [sp, #3344]
	ldr	q3, [sp, #6752]
	ldr	q5, [sp, #6752]
	str	q3, [sp, #3488]
	str	q0, [sp, #3472]
	ldr	q0, [sp, #6816]
	ldr	q3, [sp, #6816]
	str	q0, [sp, #3552]
	str	q4, [sp, #3536]
	ldr	q0, [sp, #6768]
	ldr	q4, [sp, #6768]
	ldr	q6, [sp, #6784]
	ldr	q7, [sp, #6784]
	str	q6, [sp, #3520]
	str	q0, [sp, #3504]
	ldr	q0, [sp, #6736]
	ldr	q6, [sp, #6736]
	str	q5, [sp, #3584]
	str	q0, [sp, #3568]
	ldr	q0, [sp, #6800]
	ldr	q5, [sp, #6800]
	str	q3, [sp, #3648]
	str	q0, [sp, #3632]
	str	q7, [sp, #3616]
	str	q4, [sp, #3600]
	ldr	q0, [sp, #6752]
	ldr	q3, [sp, #6752]
	str	q0, [sp, #3680]
	str	q6, [sp, #3664]
	ldr	q0, [sp, #6816]
	ldr	q4, [sp, #6816]
	str	q0, [sp, #3744]
	str	q5, [sp, #3728]
	ldr	q0, [sp, #6768]
	ldr	q5, [sp, #6768]
	ldr	q6, [sp, #6784]
	ldr	q7, [sp, #6784]
	str	q6, [sp, #3712]
	str	q0, [sp, #3696]
	ldr	q0, [sp, #6736]
	ldr	q6, [sp, #6736]
	str	q3, [sp, #3776]
	str	q0, [sp, #3760]
	ldr	q0, [sp, #6800]
	ldr	q3, [sp, #6800]
	str	q4, [sp, #3840]
	str	q0, [sp, #3824]
	str	q7, [sp, #3808]
	str	q5, [sp, #3792]
	ldr	q0, [sp, #6752]
	ldr	q4, [sp, #6752]
	str	q0, [sp, #3872]
	str	q6, [sp, #3856]
	ldr	q0, [sp, #6816]
	ldr	q5, [sp, #6816]
	str	q0, [sp, #3936]
	str	q3, [sp, #3920]
	ldr	q0, [sp, #6768]
	ldr	q3, [sp, #6768]
	ldr	q6, [sp, #6784]
	ldr	q7, [sp, #6784]
	str	q6, [sp, #3904]
	str	q0, [sp, #3888]
	ldr	q0, [sp, #6736]
	ldr	q6, [sp, #6736]
	str	q4, [sp, #3968]
	str	q0, [sp, #3952]
	ldr	q0, [sp, #6800]
	ldr	q4, [sp, #6800]
	str	q5, [sp, #4032]
	str	q0, [sp, #4016]
	str	q7, [sp, #4000]
	str	q3, [sp, #3984]
	ldr	q0, [sp, #6752]
	ldr	q3, [sp, #6752]
	str	q0, [sp, #4064]
	str	q6, [sp, #4048]
	ldr	q0, [sp, #6816]
	ldr	q5, [sp, #6816]
	str	q0, [sp, #4128]
	str	q4, [sp, #4112]
	ldr	q0, [sp, #6768]
	ldr	q4, [sp, #6768]
	ldr	q6, [sp, #6784]
	ldr	q7, [sp, #6784]
	str	q6, [sp, #4096]
	str	q0, [sp, #4080]
	ldr	q0, [sp, #6736]
	ldr	q6, [sp, #6736]
	str	q3, [sp, #4160]
	str	q0, [sp, #4144]
	ldr	q0, [sp, #6800]
	ldr	q3, [sp, #6800]
	str	q5, [sp, #4224]
	str	q0, [sp, #4208]
	str	q7, [sp, #4192]
	str	q4, [sp, #4176]
	ldr	q0, [sp, #6752]
	ldr	q4, [sp, #6752]
	str	q0, [sp, #4256]
	str	q6, [sp, #4240]
	ldr	q0, [sp, #6816]
	ldr	q5, [sp, #6816]
	str	q0, [sp, #4320]
	str	q3, [sp, #4304]
	ldr	q0, [sp, #6768]
	ldr	q3, [sp, #6768]
	ldr	q6, [sp, #6784]
	ldr	q7, [sp, #6784]
	str	q6, [sp, #4288]
	str	q0, [sp, #4272]
	str	q4, [sp, #4352]
	ldr	q0, [sp, #6736]
	ldr	q4, [sp, #6736]
	str	q0, [sp, #4336]
	str	q5, [sp, #4416]
	ldr	q0, [sp, #6800]
	ldr	q5, [sp, #6800]
	str	q0, [sp, #4400]
	str	q7, [sp, #4384]
	str	q3, [sp, #4368]
	ldr	q0, [sp, #6752]
	ldr	q3, [sp, #6752]
	str	q0, [sp, #4448]
	str	q4, [sp, #4432]
	ldr	q0, [sp, #6816]
	ldr	q4, [sp, #6816]
	str	q0, [sp, #4512]
	str	q5, [sp, #4496]
	ldr	q0, [sp, #6784]
	ldr	q5, [sp, #6784]
	str	q0, [sp, #4480]
	ldr	q0, [sp, #6768]
	ldr	q6, [sp, #6768]
	str	q0, [sp, #4464]
	str	q3, [sp, #4544]
	ldr	q0, [sp, #6736]
	ldr	q3, [sp, #6736]
	str	q0, [sp, #4528]
	str	q4, [sp, #4608]
	ldr	q0, [sp, #6800]
	ldr	q4, [sp, #6800]
	str	q0, [sp, #4592]
	str	q5, [sp, #4576]
	str	q6, [sp, #4560]
	ldr	q0, [sp, #6752]
	ldr	q5, [sp, #6752]
	str	q0, [sp, #4640]
	str	q3, [sp, #4624]
	ldr	q0, [sp, #6816]
	ldr	q3, [sp, #6816]
	str	q0, [sp, #4704]
	str	q4, [sp, #4688]
	ldr	q0, [sp, #6784]
	ldr	q4, [sp, #6784]
	str	q0, [sp, #4672]
	ldr	q0, [sp, #6768]
	ldr	q6, [sp, #6768]
	str	q0, [sp, #4656]
	str	q5, [sp, #4736]
	str	q1, [sp, #4720]
	stp	q17, q16, [sp, #16]             ; 32-byte Folded Spill
	str	q17, [sp, #3328]
	str	q16, [sp, #3312]
	add	x19, sp, #3280
	add	x20, x19, #192
	str	q3, [sp, #4800]
	str	q2, [sp, #4784]
	str	q4, [sp, #4768]
	str	q6, [sp, #4752]
	ldp	q0, q1, [x3]
	str	q1, [sp, #3392]
	str	q0, [sp, #3376]
	ldp	q0, q1, [x3, #32]
	ldp	q2, q3, [x3, #64]
	str	q3, [sp, #3456]
	str	q2, [sp, #3440]
	mov	w23, #2                         ; =0x2
	mov	w24, #96                        ; =0x60
	str	q1, [sp, #3424]
	str	q0, [sp, #3408]
	b	LBB35_3
LBB35_1:                                ;   in Loop: Header=BB35_3 Depth=1
	sub	w8, w23, #1
	and	x8, x8, #0xe
	umaddl	x1, w8, w24, x19
	sub	x25, x29, #184
	sub	x0, x29, #184
	mov	x2, x22
	bl	_mk_fn108
LBB35_2:                                ;   in Loop: Header=BB35_3 Depth=1
	add	x23, x23, #1
	ldp	q0, q1, [x25, #32]
	stp	q0, q1, [x20, #32]
	ldp	q0, q1, [x25, #64]
	stp	q0, q1, [x20, #64]
	ldp	q0, q1, [x25]
	stp	q0, q1, [x20], #96
	cmp	x23, #16
	b.eq	LBB35_5
LBB35_3:                                ; =>This Inner Loop Header: Depth=1
	tbnz	w23, #0, LBB35_1
; %bb.4:                                ;   in Loop: Header=BB35_3 Depth=1
	lsr	x8, x23, #1
	madd	x1, x8, x24, x19
	add	x25, sp, #1, lsl #12            ; =4096
	add	x25, x25, #1104
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #1104
	bl	_mk_fn109
	b	LBB35_2
LBB35_5:
	movi.2d	v0, #0000000000000000
	str	q0, [sp, #3184]
	str	q0, [sp, #3200]
	str	q0, [sp, #3248]
	str	q0, [sp, #3264]
	ldp	q1, q0, [sp, #16]               ; 32-byte Folded Reload
	str	q0, [sp, #3216]
	str	q1, [sp, #3232]
	add	x19, sp, #80
	add	x9, x19, #960
	stp	q0, q1, [x21, #32]
	add	x8, x19, #1056
	stp	x8, x9, [sp]                    ; 16-byte Folded Spill
	add	x23, x19, #1152
	add	x24, x19, #1248
	add	x25, x19, #1344
	ldr	q0, [sp, #3248]
	ldr	q1, [sp, #3264]
	add	x26, x19, #1440
	mov	w27, #252                       ; =0xfc
	mov	w28, #63                        ; =0x3f
	stp	q0, q1, [x21, #64]
	ldr	q0, [sp, #3184]
	ldr	q1, [sp, #3200]
	stp	q0, q1, [x21]
	b	LBB35_7
LBB35_6:                                ;   in Loop: Header=BB35_7 Depth=1
	sub	x27, x27, #4
	sub	x28, x28, #1
	cmn	x28, #1
	b.eq	LBB35_13
LBB35_7:                                ; =>This Inner Loop Header: Depth=1
	cmp	x28, #63
	b.eq	LBB35_9
; %bb.8:                                ;   in Loop: Header=BB35_7 Depth=1
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #1008
	mov	x1, x21
	bl	_mk_fn109
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #912
	add	x1, sp, #1, lsl #12             ; =4096
	add	x1, x1, #1008
	bl	_mk_fn109
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #816
	add	x1, sp, #1, lsl #12             ; =4096
	add	x1, x1, #912
	bl	_mk_fn109
	sub	x0, x29, #184
	add	x1, sp, #1, lsl #12             ; =4096
	add	x1, x1, #816
	bl	_mk_fn109
	ldur	q0, [x29, #-152]
	ldur	q1, [x29, #-136]
	stp	q0, q1, [x21, #32]
	ldur	q0, [x29, #-120]
	ldur	q1, [x29, #-104]
	stp	q0, q1, [x21, #64]
	ldur	q0, [x29, #-184]
	ldur	q1, [x29, #-168]
	stp	q0, q1, [x21]
LBB35_9:                                ;   in Loop: Header=BB35_7 Depth=1
	ldr	x8, [sp, #56]                   ; 8-byte Folded Reload
	ldp	q0, q1, [x8]
	str	q0, [sp, #3152]
	str	q1, [sp, #3168]
	lsr	x20, x28, #4
	add	x8, sp, #3152
	ldr	x8, [x8, x20, lsl #3]
	and	x22, x27, #0x3c
	lsr	x8, x8, x22
	ands	x8, x8, #0xf
	b.eq	LBB35_11
; %bb.10:                               ;   in Loop: Header=BB35_7 Depth=1
	movi.2d	v0, #0000000000000000
	str	q0, [sp, #3056]
	str	q0, [sp, #3072]
	str	x8, [sp, #72]                   ; 8-byte Folded Spill
	add	x8, sp, #3056
	stp	q0, q0, [x8, #64]
	ldp	q5, q4, [sp, #16]               ; 32-byte Folded Reload
	stp	q4, q5, [x8, #32]
	ldr	q0, [sp, #3056]
	ldr	q1, [sp, #3072]
	stp	q0, q1, [sp, #80]
	ldr	q0, [sp, #3088]
	ldr	q1, [sp, #3104]
	stp	q0, q1, [sp, #112]
	ldr	q0, [sp, #3120]
	ldr	q1, [sp, #3136]
	stp	q0, q1, [sp, #144]
Lloh124:
	adrp	x8, l_constinit.159@PAGE
Lloh125:
	add	x8, x8, l_constinit.159@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2976]
	str	q0, [sp, #2960]
Lloh126:
	adrp	x8, l_constinit.160@PAGE
Lloh127:
	add	x8, x8, l_constinit.160@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2960
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2960]
	ldr	q1, [sp, #2976]
	stp	q0, q1, [x19, #96]
	ldr	q0, [sp, #2992]
	ldr	q1, [sp, #3008]
	ldr	q2, [sp, #3024]
	ldr	q3, [sp, #3040]
	stp	q2, q3, [x19, #160]
	stp	q0, q1, [x19, #128]
Lloh128:
	adrp	x8, l_constinit.162@PAGE
Lloh129:
	add	x8, x8, l_constinit.162@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2880]
	str	q0, [sp, #2864]
Lloh130:
	adrp	x8, l_constinit.163@PAGE
Lloh131:
	add	x8, x8, l_constinit.163@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2864
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2864]
	ldr	q1, [sp, #2880]
	stp	q0, q1, [x19, #192]
	ldr	q0, [sp, #2896]
	ldr	q1, [sp, #2912]
	ldr	q2, [sp, #2928]
	ldr	q3, [sp, #2944]
	stp	q2, q3, [x19, #256]
	stp	q0, q1, [x19, #224]
Lloh132:
	adrp	x8, l_constinit.165@PAGE
Lloh133:
	add	x8, x8, l_constinit.165@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2784]
	str	q0, [sp, #2768]
Lloh134:
	adrp	x8, l_constinit.166@PAGE
Lloh135:
	add	x8, x8, l_constinit.166@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2768
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2768]
	ldr	q1, [sp, #2784]
	stp	q0, q1, [x19, #288]
	ldr	q0, [sp, #2800]
	ldr	q1, [sp, #2816]
	ldr	q2, [sp, #2832]
	ldr	q3, [sp, #2848]
	stp	q2, q3, [x19, #352]
	stp	q0, q1, [x19, #320]
Lloh136:
	adrp	x8, l_constinit.168@PAGE
Lloh137:
	add	x8, x8, l_constinit.168@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2688]
	str	q0, [sp, #2672]
Lloh138:
	adrp	x8, l_constinit.169@PAGE
Lloh139:
	add	x8, x8, l_constinit.169@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2672
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2672]
	ldr	q1, [sp, #2688]
	stp	q0, q1, [x19, #384]
	ldr	q0, [sp, #2704]
	ldr	q1, [sp, #2720]
	ldr	q2, [sp, #2736]
	ldr	q3, [sp, #2752]
	stp	q2, q3, [x19, #448]
	stp	q0, q1, [x19, #416]
Lloh140:
	adrp	x8, l_constinit.171@PAGE
Lloh141:
	add	x8, x8, l_constinit.171@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2592]
	str	q0, [sp, #2576]
Lloh142:
	adrp	x8, l_constinit.172@PAGE
Lloh143:
	add	x8, x8, l_constinit.172@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2576
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2576]
	ldr	q1, [sp, #2592]
	stp	q0, q1, [x19, #480]
	ldr	q0, [sp, #2608]
	ldr	q1, [sp, #2624]
	ldr	q2, [sp, #2640]
	ldr	q3, [sp, #2656]
	stp	q2, q3, [x19, #544]
	stp	q0, q1, [x19, #512]
Lloh144:
	adrp	x8, l_constinit.174@PAGE
Lloh145:
	add	x8, x8, l_constinit.174@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2496]
	str	q0, [sp, #2480]
Lloh146:
	adrp	x8, l_constinit.175@PAGE
Lloh147:
	add	x8, x8, l_constinit.175@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2480
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2480]
	ldr	q1, [sp, #2496]
	stp	q0, q1, [x19, #576]
	ldr	q0, [sp, #2512]
	ldr	q1, [sp, #2528]
	ldr	q2, [sp, #2544]
	ldr	q3, [sp, #2560]
	stp	q2, q3, [x19, #640]
	stp	q0, q1, [x19, #608]
Lloh148:
	adrp	x8, l_constinit.177@PAGE
Lloh149:
	add	x8, x8, l_constinit.177@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2400]
	str	q0, [sp, #2384]
Lloh150:
	adrp	x8, l_constinit.178@PAGE
Lloh151:
	add	x8, x8, l_constinit.178@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2384
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2384]
	ldr	q1, [sp, #2400]
	stp	q0, q1, [x19, #672]
	ldr	q0, [sp, #2416]
	ldr	q1, [sp, #2432]
	ldr	q2, [sp, #2448]
	ldr	q3, [sp, #2464]
	stp	q2, q3, [x19, #736]
	stp	q0, q1, [x19, #704]
Lloh152:
	adrp	x8, l_constinit.180@PAGE
Lloh153:
	add	x8, x8, l_constinit.180@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2304]
	str	q0, [sp, #2288]
Lloh154:
	adrp	x8, l_constinit.181@PAGE
Lloh155:
	add	x8, x8, l_constinit.181@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2288
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2288]
	ldr	q1, [sp, #2304]
	stp	q0, q1, [x19, #768]
	ldr	q0, [sp, #2320]
	ldr	q1, [sp, #2336]
	ldr	q2, [sp, #2352]
	ldr	q3, [sp, #2368]
	stp	q2, q3, [x19, #832]
	stp	q0, q1, [x19, #800]
Lloh156:
	adrp	x8, l_constinit.183@PAGE
Lloh157:
	add	x8, x8, l_constinit.183@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2208]
	str	q0, [sp, #2192]
Lloh158:
	adrp	x8, l_constinit.184@PAGE
Lloh159:
	add	x8, x8, l_constinit.184@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2192
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2192]
	ldr	q1, [sp, #2208]
	stp	q0, q1, [x19, #864]
	ldr	q0, [sp, #2224]
	ldr	q1, [sp, #2240]
	ldr	q2, [sp, #2256]
	ldr	q3, [sp, #2272]
	stp	q2, q3, [x19, #928]
	stp	q0, q1, [x19, #896]
Lloh160:
	adrp	x8, l_constinit.186@PAGE
Lloh161:
	add	x8, x8, l_constinit.186@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2112]
	str	q0, [sp, #2096]
Lloh162:
	adrp	x8, l_constinit.187@PAGE
Lloh163:
	add	x8, x8, l_constinit.187@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2096
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2096]
	ldr	q1, [sp, #2112]
	ldr	x8, [sp, #8]                    ; 8-byte Folded Reload
	stp	q0, q1, [x8]
	ldr	q0, [sp, #2128]
	ldr	q1, [sp, #2144]
	ldr	q2, [sp, #2160]
	ldr	q3, [sp, #2176]
	stp	q2, q3, [x8, #64]
	stp	q0, q1, [x8, #32]
Lloh164:
	adrp	x8, l_constinit.189@PAGE
Lloh165:
	add	x8, x8, l_constinit.189@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #2016]
	str	q0, [sp, #2000]
Lloh166:
	adrp	x8, l_constinit.190@PAGE
Lloh167:
	add	x8, x8, l_constinit.190@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #2000
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #2000]
	ldr	q1, [sp, #2016]
	ldr	x8, [sp]                        ; 8-byte Folded Reload
	stp	q0, q1, [x8]
	ldr	q0, [sp, #2032]
	ldr	q1, [sp, #2048]
	ldr	q2, [sp, #2064]
	ldr	q3, [sp, #2080]
	stp	q2, q3, [x8, #64]
	stp	q0, q1, [x8, #32]
Lloh168:
	adrp	x8, l_constinit.192@PAGE
Lloh169:
	add	x8, x8, l_constinit.192@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #1920]
	str	q0, [sp, #1904]
Lloh170:
	adrp	x8, l_constinit.193@PAGE
Lloh171:
	add	x8, x8, l_constinit.193@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #1904
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #1904]
	ldr	q1, [sp, #1920]
	stp	q0, q1, [x23]
	ldr	q0, [sp, #1936]
	ldr	q1, [sp, #1952]
	ldr	q2, [sp, #1968]
	ldr	q3, [sp, #1984]
	stp	q2, q3, [x23, #64]
	stp	q0, q1, [x23, #32]
Lloh172:
	adrp	x8, l_constinit.195@PAGE
Lloh173:
	add	x8, x8, l_constinit.195@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #1824]
	str	q0, [sp, #1808]
Lloh174:
	adrp	x8, l_constinit.196@PAGE
Lloh175:
	add	x8, x8, l_constinit.196@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #1808
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #1808]
	ldr	q1, [sp, #1824]
	stp	q0, q1, [x24]
	ldr	q0, [sp, #1840]
	ldr	q1, [sp, #1856]
	ldr	q2, [sp, #1872]
	ldr	q3, [sp, #1888]
	stp	q2, q3, [x24, #64]
	stp	q0, q1, [x24, #32]
Lloh176:
	adrp	x8, l_constinit.198@PAGE
Lloh177:
	add	x8, x8, l_constinit.198@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #1728]
	str	q0, [sp, #1712]
Lloh178:
	adrp	x8, l_constinit.199@PAGE
Lloh179:
	add	x8, x8, l_constinit.199@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #1712
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #1712]
	ldr	q1, [sp, #1728]
	stp	q0, q1, [x25]
	ldr	q0, [sp, #1744]
	ldr	q1, [sp, #1760]
	ldr	q2, [sp, #1776]
	ldr	q3, [sp, #1792]
	stp	q2, q3, [x25, #64]
	stp	q0, q1, [x25, #32]
Lloh180:
	adrp	x8, l_constinit.201@PAGE
Lloh181:
	add	x8, x8, l_constinit.201@PAGEOFF
	ldp	q0, q1, [x8]
	str	q1, [sp, #1632]
	str	q0, [sp, #1616]
Lloh182:
	adrp	x8, l_constinit.202@PAGE
Lloh183:
	add	x8, x8, l_constinit.202@PAGEOFF
	ldp	q0, q1, [x8]
	add	x8, sp, #1616
	stp	q0, q1, [x8, #32]
	stp	q4, q5, [x8, #64]
	ldr	q0, [sp, #1616]
	ldr	q1, [sp, #1632]
	stp	q0, q1, [x26]
	ldr	q0, [sp, #1648]
	ldr	q1, [sp, #1664]
	ldr	q2, [sp, #1680]
	ldr	q3, [sp, #1696]
	stp	q2, q3, [x26, #64]
	stp	q0, q1, [x26, #32]
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #1104
	add	x1, sp, #80
	mov	w2, #1536                       ; =0x600
	bl	_memcpy
	mov	w8, #96                         ; =0x60
	add	x9, sp, #1, lsl #12             ; =4096
	add	x9, x9, #1104
	ldr	x10, [sp, #72]                  ; 8-byte Folded Reload
	umaddl	x2, w10, w8, x9
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #2640
	mov	x1, x21
	bl	_mk_fn108
	ldr	q0, [sp, #6768]
	ldr	q1, [sp, #6784]
	stp	q0, q1, [x21, #32]
	ldr	q0, [sp, #6800]
	ldr	q1, [sp, #6816]
	stp	q0, q1, [x21, #64]
	ldr	q0, [sp, #6736]
	ldr	q1, [sp, #6752]
	stp	q0, q1, [x21]
LBB35_11:                               ;   in Loop: Header=BB35_7 Depth=1
	ldr	x8, [sp, #64]                   ; 8-byte Folded Reload
	ldp	q0, q1, [x8]
	str	q0, [sp, #3152]
	str	q1, [sp, #3168]
	add	x8, sp, #3152
	ldr	x8, [x8, x20, lsl #3]
	lsr	x8, x8, x22
	ands	x8, x8, #0xf
	b.eq	LBB35_6
; %bb.12:                               ;   in Loop: Header=BB35_7 Depth=1
	mov	w9, #96                         ; =0x60
	add	x10, sp, #3280
	umaddl	x2, w8, w9, x10
	add	x0, sp, #1, lsl #12             ; =4096
	add	x0, x0, #720
	mov	x1, x21
	bl	_mk_fn108
	ldr	q0, [sp, #4848]
	ldr	q1, [sp, #4864]
	stp	q0, q1, [x21, #32]
	ldr	q0, [sp, #4880]
	ldr	q1, [sp, #4896]
	stp	q0, q1, [x21, #64]
	ldr	q0, [sp, #4816]
	ldr	q1, [sp, #4832]
	stp	q0, q1, [x21]
	b	LBB35_6
LBB35_13:
	add	sp, sp, #1, lsl #12             ; =4096
	add	sp, sp, #2848
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #48]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #32]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #96             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh122, Lloh123
	.loh AdrpAdd	Lloh182, Lloh183
	.loh AdrpAdd	Lloh180, Lloh181
	.loh AdrpAdd	Lloh178, Lloh179
	.loh AdrpAdd	Lloh176, Lloh177
	.loh AdrpAdd	Lloh174, Lloh175
	.loh AdrpAdd	Lloh172, Lloh173
	.loh AdrpAdd	Lloh170, Lloh171
	.loh AdrpAdd	Lloh168, Lloh169
	.loh AdrpAdd	Lloh166, Lloh167
	.loh AdrpAdd	Lloh164, Lloh165
	.loh AdrpAdd	Lloh162, Lloh163
	.loh AdrpAdd	Lloh160, Lloh161
	.loh AdrpAdd	Lloh158, Lloh159
	.loh AdrpAdd	Lloh156, Lloh157
	.loh AdrpAdd	Lloh154, Lloh155
	.loh AdrpAdd	Lloh152, Lloh153
	.loh AdrpAdd	Lloh150, Lloh151
	.loh AdrpAdd	Lloh148, Lloh149
	.loh AdrpAdd	Lloh146, Lloh147
	.loh AdrpAdd	Lloh144, Lloh145
	.loh AdrpAdd	Lloh142, Lloh143
	.loh AdrpAdd	Lloh140, Lloh141
	.loh AdrpAdd	Lloh138, Lloh139
	.loh AdrpAdd	Lloh136, Lloh137
	.loh AdrpAdd	Lloh134, Lloh135
	.loh AdrpAdd	Lloh132, Lloh133
	.loh AdrpAdd	Lloh130, Lloh131
	.loh AdrpAdd	Lloh128, Lloh129
	.loh AdrpAdd	Lloh126, Lloh127
	.loh AdrpAdd	Lloh124, Lloh125
	.loh AdrpLdrGot	Lloh120, Lloh121
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn124
_mk_fn124:                              ; @mk_fn124
	.cfi_startproc
; %bb.0:
	ldrb	w8, [x0, x1]
	cbz	w8, LBB36_2
; %bb.1:
	mov	x8, #0                          ; =0x0
	b	LBB36_61
LBB36_2:
	add	x8, x1, x0
	ldrb	w9, [x8, #1]
	cbz	w9, LBB36_4
; %bb.3:
	mov	w8, #1                          ; =0x1
	b	LBB36_61
LBB36_4:
	ldrb	w8, [x8, #2]
	cbz	w8, LBB36_6
; %bb.5:
	mov	w8, #2                          ; =0x2
	b	LBB36_61
LBB36_6:
	add	x8, x1, x0
	ldrb	w9, [x8, #3]
	cbz	w9, LBB36_8
; %bb.7:
	mov	w8, #3                          ; =0x3
	b	LBB36_61
LBB36_8:
	ldrb	w8, [x8, #4]
	cbz	w8, LBB36_10
; %bb.9:
	mov	w8, #4                          ; =0x4
	b	LBB36_61
LBB36_10:
	add	x8, x1, x0
	ldrb	w9, [x8, #5]
	cbz	w9, LBB36_12
; %bb.11:
	mov	w8, #5                          ; =0x5
	b	LBB36_61
LBB36_12:
	ldrb	w8, [x8, #6]
	cbz	w8, LBB36_14
; %bb.13:
	mov	w8, #6                          ; =0x6
	b	LBB36_61
LBB36_14:
	add	x8, x1, x0
	ldrb	w9, [x8, #7]
	cbz	w9, LBB36_16
; %bb.15:
	mov	w8, #7                          ; =0x7
	b	LBB36_61
LBB36_16:
	ldrb	w8, [x8, #8]
	cbz	w8, LBB36_18
; %bb.17:
	mov	w8, #8                          ; =0x8
	b	LBB36_61
LBB36_18:
	add	x8, x1, x0
	ldrb	w9, [x8, #9]
	cbz	w9, LBB36_20
; %bb.19:
	mov	w8, #9                          ; =0x9
	b	LBB36_61
LBB36_20:
	ldrb	w8, [x8, #10]
	cbz	w8, LBB36_22
; %bb.21:
	mov	w8, #10                         ; =0xa
	b	LBB36_61
LBB36_22:
	add	x8, x1, x0
	ldrb	w9, [x8, #11]
	cbz	w9, LBB36_24
; %bb.23:
	mov	w8, #11                         ; =0xb
	b	LBB36_61
LBB36_24:
	ldrb	w8, [x8, #12]
	cbz	w8, LBB36_26
; %bb.25:
	mov	w8, #12                         ; =0xc
	b	LBB36_61
LBB36_26:
	add	x8, x1, x0
	ldrb	w9, [x8, #13]
	cbz	w9, LBB36_28
; %bb.27:
	mov	w8, #13                         ; =0xd
	b	LBB36_61
LBB36_28:
	ldrb	w8, [x8, #14]
	cbz	w8, LBB36_30
; %bb.29:
	mov	w8, #14                         ; =0xe
	b	LBB36_61
LBB36_30:
	add	x8, x1, x0
	ldrb	w9, [x8, #15]
	cbz	w9, LBB36_32
; %bb.31:
	mov	w8, #15                         ; =0xf
	b	LBB36_61
LBB36_32:
	ldrb	w8, [x8, #16]
	cbz	w8, LBB36_34
; %bb.33:
	mov	w8, #16                         ; =0x10
	b	LBB36_61
LBB36_34:
	add	x8, x1, x0
	ldrb	w9, [x8, #17]
	cbz	w9, LBB36_36
; %bb.35:
	mov	w8, #17                         ; =0x11
	b	LBB36_61
LBB36_36:
	ldrb	w8, [x8, #18]
	cbz	w8, LBB36_38
; %bb.37:
	mov	w8, #18                         ; =0x12
	b	LBB36_61
LBB36_38:
	add	x8, x1, x0
	ldrb	w9, [x8, #19]
	cbz	w9, LBB36_40
; %bb.39:
	mov	w8, #19                         ; =0x13
	b	LBB36_61
LBB36_40:
	ldrb	w8, [x8, #20]
	cbz	w8, LBB36_42
; %bb.41:
	mov	w8, #20                         ; =0x14
	b	LBB36_61
LBB36_42:
	add	x8, x1, x0
	ldrb	w9, [x8, #21]
	cbz	w9, LBB36_44
; %bb.43:
	mov	w8, #21                         ; =0x15
	b	LBB36_61
LBB36_44:
	ldrb	w8, [x8, #22]
	cbz	w8, LBB36_46
; %bb.45:
	mov	w8, #22                         ; =0x16
	b	LBB36_61
LBB36_46:
	add	x8, x1, x0
	ldrb	w9, [x8, #23]
	cbz	w9, LBB36_48
; %bb.47:
	mov	w8, #23                         ; =0x17
	b	LBB36_61
LBB36_48:
	ldrb	w8, [x8, #24]
	cbz	w8, LBB36_50
; %bb.49:
	mov	w8, #24                         ; =0x18
	b	LBB36_61
LBB36_50:
	add	x8, x1, x0
	ldrb	w9, [x8, #25]
	cbz	w9, LBB36_52
; %bb.51:
	mov	w8, #25                         ; =0x19
	b	LBB36_61
LBB36_52:
	ldrb	w8, [x8, #26]
	cbz	w8, LBB36_54
; %bb.53:
	mov	w8, #26                         ; =0x1a
	b	LBB36_61
LBB36_54:
	add	x8, x1, x0
	ldrb	w9, [x8, #27]
	cbz	w9, LBB36_56
; %bb.55:
	mov	w8, #27                         ; =0x1b
	b	LBB36_61
LBB36_56:
	ldrb	w8, [x8, #28]
	cbz	w8, LBB36_58
; %bb.57:
	mov	w8, #28                         ; =0x1c
	b	LBB36_61
LBB36_58:
	add	x8, x1, x0
	ldrb	w9, [x8, #29]
	cbz	w9, LBB36_60
; %bb.59:
	mov	w8, #29                         ; =0x1d
	b	LBB36_61
LBB36_60:
	ldrb	w8, [x8, #30]
	cmp	w8, #0
	mov	w8, #30                         ; =0x1e
	cinc	x8, x8, eq
LBB36_61:
	add	x11, x8, x1
	ldrsb	w13, [x0, x11]
	mov	w12, #32                        ; =0x20
	ubfx	x9, x13, #7, #1
	mov	x10, #58255                     ; =0xe38f
	movk	x10, #36408, lsl #16
	movk	x10, #14563, lsl #32
	movk	x10, #58254, lsl #48
	umulh	x14, x3, x10
	lsr	x14, x14, #6
	mov	w15, #72                        ; =0x48
	msub	x14, x14, x15, x3
	mov	w16, #2                         ; =0x2
	strb	w16, [x2, x14]
	add	x14, x3, #1
	umulh	x16, x14, x10
	lsr	x16, x16, #6
	msub	x14, x16, x15, x14
	sub	x12, x12, x8
	add	w15, w9, w12
	strb	w15, [x2, x14]
	tbz	w13, #31, LBB36_63
; %bb.62:
	add	x13, x3, #2
	umulh	x14, x13, x10
	lsr	x14, x14, #6
	mov	w15, #72                        ; =0x48
	msub	x13, x14, x15, x13
	strb	wzr, [x2, x13]
LBB36_63:
	stp	x20, x19, [sp, #-16]!           ; 16-byte Folded Spill
	.cfi_def_cfa_offset 16
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	cmp	x8, #28
	b.ls	LBB36_65
; %bb.64:
	mov	x13, #0                         ; =0x0
	b	LBB36_74
LBB36_65:
	add	x13, x3, x9
	add	x14, x13, #2
	and	x13, x12, #0x3c
	add	x15, x14, #1
	add	x16, x14, #2
	add	x17, x14, #3
	umulh	x4, x14, x10
	lsr	x4, x4, #6
	mov	w5, #72                         ; =0x48
	msub	x4, x4, x5, x14
	umulh	x6, x15, x10
	lsr	x6, x6, #6
	msub	x15, x6, x5, x15
	umulh	x6, x16, x10
	lsr	x6, x6, #6
	msub	x16, x6, x5, x16
	umulh	x6, x17, x10
	lsr	x6, x6, #6
	add	w7, w11, #1
	and	x19, x11, #0x3f
	ldrb	w19, [x0, x19]
	strb	w19, [x2, x4]
	add	w4, w11, #2
	add	w19, w11, #3
	and	x7, x7, #0x3f
	and	x4, x4, #0x3f
	and	x19, x19, #0x3f
	ldrb	w7, [x0, x7]
	ldrb	w4, [x0, x4]
	ldrb	w19, [x0, x19]
	strb	w7, [x2, x15]
	msub	x15, x6, x5, x17
	strb	w4, [x2, x16]
	strb	w19, [x2, x15]
	cmp	x13, #4
	b.eq	LBB36_73
; %bb.66:
	add	x15, x14, #4
	add	x16, x14, #5
	add	x17, x14, #6
	add	x4, x14, #7
	umulh	x5, x15, x10
	lsr	x5, x5, #6
	mov	w6, #72                         ; =0x48
	msub	x15, x5, x6, x15
	umulh	x5, x16, x10
	lsr	x5, x5, #6
	msub	x16, x5, x6, x16
	umulh	x5, x17, x10
	lsr	x5, x5, #6
	msub	x17, x5, x6, x17
	umulh	x5, x4, x10
	lsr	x5, x5, #6
	add	w7, w11, #4
	add	w19, w11, #5
	and	x7, x7, #0x3f
	ldrb	w7, [x0, x7]
	strb	w7, [x2, x15]
	add	w15, w11, #6
	add	w7, w11, #7
	and	x19, x19, #0x3f
	and	x15, x15, #0x3f
	and	x7, x7, #0x3f
	ldrb	w19, [x0, x19]
	ldrb	w15, [x0, x15]
	ldrb	w7, [x0, x7]
	strb	w19, [x2, x16]
	msub	x16, x5, x6, x4
	strb	w15, [x2, x17]
	strb	w7, [x2, x16]
	cmp	x13, #8
	b.eq	LBB36_73
; %bb.67:
	add	x15, x14, #8
	add	x16, x14, #9
	add	x17, x14, #10
	add	x4, x14, #11
	umulh	x5, x15, x10
	lsr	x5, x5, #6
	mov	w6, #72                         ; =0x48
	msub	x15, x5, x6, x15
	umulh	x5, x16, x10
	lsr	x5, x5, #6
	msub	x16, x5, x6, x16
	umulh	x5, x17, x10
	lsr	x5, x5, #6
	msub	x17, x5, x6, x17
	umulh	x5, x4, x10
	lsr	x5, x5, #6
	add	w7, w11, #8
	add	w19, w11, #9
	and	x7, x7, #0x3f
	ldrb	w7, [x0, x7]
	strb	w7, [x2, x15]
	add	w15, w11, #10
	add	w7, w11, #11
	and	x19, x19, #0x3f
	and	x15, x15, #0x3f
	and	x7, x7, #0x3f
	ldrb	w19, [x0, x19]
	ldrb	w15, [x0, x15]
	ldrb	w7, [x0, x7]
	strb	w19, [x2, x16]
	msub	x16, x5, x6, x4
	strb	w15, [x2, x17]
	strb	w7, [x2, x16]
	cmp	x13, #12
	b.eq	LBB36_73
; %bb.68:
	add	x15, x14, #12
	add	x16, x14, #13
	add	x17, x14, #14
	add	x4, x14, #15
	umulh	x5, x15, x10
	lsr	x5, x5, #6
	mov	w6, #72                         ; =0x48
	msub	x15, x5, x6, x15
	umulh	x5, x16, x10
	lsr	x5, x5, #6
	msub	x16, x5, x6, x16
	umulh	x5, x17, x10
	lsr	x5, x5, #6
	msub	x17, x5, x6, x17
	umulh	x5, x4, x10
	lsr	x5, x5, #6
	add	w7, w11, #12
	add	w19, w11, #13
	and	x7, x7, #0x3f
	ldrb	w7, [x0, x7]
	strb	w7, [x2, x15]
	add	w15, w11, #14
	add	w7, w11, #15
	and	x19, x19, #0x3f
	and	x15, x15, #0x3f
	and	x7, x7, #0x3f
	ldrb	w19, [x0, x19]
	ldrb	w15, [x0, x15]
	ldrb	w7, [x0, x7]
	strb	w19, [x2, x16]
	msub	x16, x5, x6, x4
	strb	w15, [x2, x17]
	strb	w7, [x2, x16]
	cmp	x13, #16
	b.eq	LBB36_73
; %bb.69:
	add	x15, x14, #16
	add	x16, x14, #17
	add	x17, x14, #18
	add	x4, x14, #19
	umulh	x5, x15, x10
	lsr	x5, x5, #6
	mov	w6, #72                         ; =0x48
	msub	x15, x5, x6, x15
	umulh	x5, x16, x10
	lsr	x5, x5, #6
	msub	x16, x5, x6, x16
	umulh	x5, x17, x10
	lsr	x5, x5, #6
	msub	x17, x5, x6, x17
	umulh	x5, x4, x10
	lsr	x5, x5, #6
	add	w7, w11, #16
	add	w19, w11, #17
	and	x7, x7, #0x3f
	ldrb	w7, [x0, x7]
	strb	w7, [x2, x15]
	add	w15, w11, #18
	add	w7, w11, #19
	and	x19, x19, #0x3f
	and	x15, x15, #0x3f
	and	x7, x7, #0x3f
	ldrb	w19, [x0, x19]
	ldrb	w15, [x0, x15]
	ldrb	w7, [x0, x7]
	strb	w19, [x2, x16]
	msub	x16, x5, x6, x4
	strb	w15, [x2, x17]
	strb	w7, [x2, x16]
	cmp	x13, #20
	b.eq	LBB36_73
; %bb.70:
	add	x15, x14, #20
	add	x16, x14, #21
	add	x17, x14, #22
	add	x4, x14, #23
	umulh	x5, x15, x10
	lsr	x5, x5, #6
	mov	w6, #72                         ; =0x48
	msub	x15, x5, x6, x15
	umulh	x5, x16, x10
	lsr	x5, x5, #6
	msub	x16, x5, x6, x16
	umulh	x5, x17, x10
	lsr	x5, x5, #6
	msub	x17, x5, x6, x17
	umulh	x5, x4, x10
	lsr	x5, x5, #6
	add	w7, w11, #20
	add	w19, w11, #21
	and	x7, x7, #0x3f
	ldrb	w7, [x0, x7]
	strb	w7, [x2, x15]
	add	w15, w11, #22
	add	w7, w11, #23
	and	x19, x19, #0x3f
	and	x15, x15, #0x3f
	and	x7, x7, #0x3f
	ldrb	w19, [x0, x19]
	ldrb	w15, [x0, x15]
	ldrb	w7, [x0, x7]
	strb	w19, [x2, x16]
	msub	x16, x5, x6, x4
	strb	w15, [x2, x17]
	strb	w7, [x2, x16]
	cmp	x13, #24
	b.eq	LBB36_73
; %bb.71:
	add	x15, x14, #24
	add	x16, x14, #25
	add	x17, x14, #26
	add	x4, x14, #27
	umulh	x5, x15, x10
	lsr	x5, x5, #6
	mov	w6, #72                         ; =0x48
	msub	x15, x5, x6, x15
	umulh	x5, x16, x10
	lsr	x5, x5, #6
	msub	x16, x5, x6, x16
	umulh	x5, x17, x10
	lsr	x5, x5, #6
	msub	x17, x5, x6, x17
	umulh	x5, x4, x10
	lsr	x5, x5, #6
	add	w7, w11, #24
	add	w19, w11, #25
	and	x7, x7, #0x3f
	ldrb	w7, [x0, x7]
	strb	w7, [x2, x15]
	add	w15, w11, #26
	add	w7, w11, #27
	and	x19, x19, #0x3f
	and	x15, x15, #0x3f
	and	x7, x7, #0x3f
	ldrb	w19, [x0, x19]
	ldrb	w15, [x0, x15]
	ldrb	w7, [x0, x7]
	strb	w19, [x2, x16]
	msub	x16, x5, x6, x4
	strb	w15, [x2, x17]
	strb	w7, [x2, x16]
	cmp	x13, #28
	b.eq	LBB36_73
; %bb.72:
	add	x15, x14, #28
	add	x16, x14, #29
	add	x17, x14, #30
	add	x14, x14, #31
	umulh	x4, x15, x10
	lsr	x4, x4, #6
	mov	w5, #72                         ; =0x48
	msub	x15, x4, x5, x15
	umulh	x4, x16, x10
	lsr	x4, x4, #6
	msub	x16, x4, x5, x16
	umulh	x4, x17, x10
	lsr	x4, x4, #6
	msub	x17, x4, x5, x17
	umulh	x4, x14, x10
	add	w6, w11, #28
	and	x6, x6, #0x3f
	ldrb	w6, [x0, x6]
	strb	w6, [x2, x15]
	add	w15, w11, #29
	add	w6, w11, #30
	add	w11, w11, #31
	and	x15, x15, #0x3f
	and	x6, x6, #0x3f
	and	x11, x11, #0x3f
	ldrb	w15, [x0, x15]
	ldrb	w6, [x0, x6]
	ldrb	w11, [x0, x11]
	strb	w15, [x2, x16]
	lsr	x15, x4, #6
	msub	x14, x15, x5, x14
	strb	w6, [x2, x17]
	strb	w11, [x2, x14]
LBB36_73:
	cmp	x12, x13
	b.eq	LBB36_76
LBB36_74:
	add	x11, x13, x3
	add	x11, x11, x9
	add	x11, x11, #2
	add	x12, x2, x11
	add	x14, x8, x13
	add	x13, x14, x1
	sub	x14, x14, #32
	mov	x15, #-72                       ; =0xffffffffffffffb8
LBB36_75:                               ; =>This Inner Loop Header: Depth=1
	umulh	x16, x11, x10
	lsr	x16, x16, #6
	mul	x16, x16, x15
	and	x17, x13, #0x3f
	ldrb	w17, [x0, x17]
	strb	w17, [x12, x16]
	add	x12, x12, #1
	add	x11, x11, #1
	add	x13, x13, #1
	adds	x14, x14, #1
	b.lo	LBB36_75
LBB36_76:
	sub	x8, x3, x8
	add	x8, x8, x9
	add	x0, x8, #34
	ldp	x20, x19, [sp], #16             ; 16-byte Folded Reload
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn125
_mk_fn125:                              ; @mk_fn125
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-96]!           ; 16-byte Folded Spill
	stp	x26, x25, [sp, #16]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #32]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #48]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #64]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	sub	sp, sp, #3392
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	mov	x19, x3
	mov	x21, x2
	mov	x20, x1
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-160]
	sub	x1, x29, #160
	bl	_mk_fn120
	cbz	w0, LBB37_10
; %bb.1:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-192]
	sub	x1, x29, #192
	mov	x0, x21
	bl	_mk_fn120
	cbz	w0, LBB37_10
; %bb.2:
	mov	x21, #-1                        ; =0xffffffffffffffff
	mov	x22, #24956                     ; =0x617c
	movk	x22, #22760, lsl #16
	movk	x22, #1362, lsl #32
	movk	x22, #17177, lsl #48
	movi.2d	v0, #0000000000000000
	str	q0, [sp, #3200]
	str	q0, [sp, #3184]
	mov	x23, #55983                     ; =0xdaaf
	movk	x23, #924, lsl #16
	movk	x23, #13629, lsl #32
	movk	x23, #3142, lsl #48
	str	q0, [sp, #3248]
	str	q0, [sp, #3264]
Lloh184:
	adrp	x8, l_constinit.203@PAGE
Lloh185:
	add	x8, x8, l_constinit.203@PAGEOFF
	ldp	q0, q1, [x8]
	str	q0, [sp, #3216]
	str	q1, [sp, #3232]
Lloh186:
	adrp	x8, l_constinit.159@PAGE
Lloh187:
	add	x8, x8, l_constinit.159@PAGEOFF
	ldp	q2, q3, [x8]
	str	q2, [sp, #3088]
	str	q3, [sp, #3104]
Lloh188:
	adrp	x8, l_constinit.160@PAGE
Lloh189:
	add	x8, x8, l_constinit.160@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #3136]
	str	q3, [sp, #3120]
	str	q0, [sp, #3152]
	str	q1, [sp, #3168]
Lloh190:
	adrp	x8, l_constinit.162@PAGE
Lloh191:
	add	x8, x8, l_constinit.162@PAGEOFF
	ldp	q2, q3, [x8]
	str	q2, [sp, #2992]
	str	q3, [sp, #3008]
Lloh192:
	adrp	x8, l_constinit.163@PAGE
Lloh193:
	add	x8, x8, l_constinit.163@PAGEOFF
	ldp	q2, q3, [x8]
	str	q2, [sp, #3024]
	str	q3, [sp, #3040]
	str	q0, [sp, #3056]
	str	q1, [sp, #3072]
Lloh194:
	adrp	x8, l_constinit.165@PAGE
Lloh195:
	add	x8, x8, l_constinit.165@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #2912]
	str	q3, [sp, #2896]
Lloh196:
	adrp	x8, l_constinit.166@PAGE
Lloh197:
	add	x8, x8, l_constinit.166@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2944]
	str	q2, [sp, #2928]
	str	q1, [sp, #2976]
	str	q0, [sp, #2960]
Lloh198:
	adrp	x8, l_constinit.168@PAGE
Lloh199:
	add	x8, x8, l_constinit.168@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #2816]
	str	q3, [sp, #2800]
Lloh200:
	adrp	x8, l_constinit.169@PAGE
Lloh201:
	add	x8, x8, l_constinit.169@PAGEOFF
	ldp	q3, q2, [x8]
	str	q2, [sp, #2848]
	str	q3, [sp, #2832]
	str	q1, [sp, #2880]
	str	q0, [sp, #2864]
Lloh202:
	adrp	x8, l_constinit.171@PAGE
Lloh203:
	add	x8, x8, l_constinit.171@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2720]
	str	q2, [sp, #2704]
Lloh204:
	adrp	x8, l_constinit.172@PAGE
Lloh205:
	add	x8, x8, l_constinit.172@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2752]
	str	q2, [sp, #2736]
	str	q1, [sp, #2784]
	str	q0, [sp, #2768]
Lloh206:
	adrp	x8, l_constinit.174@PAGE
Lloh207:
	add	x8, x8, l_constinit.174@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2624]
	str	q2, [sp, #2608]
Lloh208:
	adrp	x8, l_constinit.175@PAGE
Lloh209:
	add	x8, x8, l_constinit.175@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2656]
	str	q2, [sp, #2640]
	str	q1, [sp, #2688]
	str	q0, [sp, #2672]
Lloh210:
	adrp	x8, l_constinit.177@PAGE
Lloh211:
	add	x8, x8, l_constinit.177@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2528]
	str	q2, [sp, #2512]
Lloh212:
	adrp	x8, l_constinit.178@PAGE
Lloh213:
	add	x8, x8, l_constinit.178@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2560]
	str	q2, [sp, #2544]
	str	q1, [sp, #2592]
	str	q0, [sp, #2576]
Lloh214:
	adrp	x8, l_constinit.180@PAGE
Lloh215:
	add	x8, x8, l_constinit.180@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2432]
	str	q2, [sp, #2416]
Lloh216:
	adrp	x8, l_constinit.181@PAGE
Lloh217:
	add	x8, x8, l_constinit.181@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2464]
	str	q2, [sp, #2448]
	str	q1, [sp, #2496]
	str	q0, [sp, #2480]
Lloh218:
	adrp	x8, l_constinit.183@PAGE
Lloh219:
	add	x8, x8, l_constinit.183@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2336]
	str	q2, [sp, #2320]
Lloh220:
	adrp	x8, l_constinit.184@PAGE
Lloh221:
	add	x8, x8, l_constinit.184@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2368]
	str	q2, [sp, #2352]
	str	q1, [sp, #2400]
	str	q0, [sp, #2384]
Lloh222:
	adrp	x8, l_constinit.186@PAGE
Lloh223:
	add	x8, x8, l_constinit.186@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2240]
	str	q2, [sp, #2224]
Lloh224:
	adrp	x8, l_constinit.187@PAGE
Lloh225:
	add	x8, x8, l_constinit.187@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2272]
	str	q2, [sp, #2256]
	str	q1, [sp, #2304]
	str	q0, [sp, #2288]
Lloh226:
	adrp	x8, l_constinit.189@PAGE
Lloh227:
	add	x8, x8, l_constinit.189@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2144]
	str	q2, [sp, #2128]
Lloh228:
	adrp	x8, l_constinit.190@PAGE
Lloh229:
	add	x8, x8, l_constinit.190@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2176]
	str	q2, [sp, #2160]
	str	q1, [sp, #2208]
	str	q0, [sp, #2192]
Lloh230:
	adrp	x8, l_constinit.192@PAGE
Lloh231:
	add	x8, x8, l_constinit.192@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2048]
	str	q2, [sp, #2032]
Lloh232:
	adrp	x8, l_constinit.193@PAGE
Lloh233:
	add	x8, x8, l_constinit.193@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #2080]
	str	q2, [sp, #2064]
	str	q1, [sp, #2112]
	str	q0, [sp, #2096]
Lloh234:
	adrp	x8, l_constinit.195@PAGE
Lloh235:
	add	x8, x8, l_constinit.195@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1952]
	str	q2, [sp, #1936]
Lloh236:
	adrp	x8, l_constinit.196@PAGE
Lloh237:
	add	x8, x8, l_constinit.196@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1984]
	str	q2, [sp, #1968]
	str	q1, [sp, #2016]
	str	q0, [sp, #2000]
Lloh238:
	adrp	x8, l_constinit.198@PAGE
Lloh239:
	add	x8, x8, l_constinit.198@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1856]
	str	q2, [sp, #1840]
Lloh240:
	adrp	x8, l_constinit.199@PAGE
Lloh241:
	add	x8, x8, l_constinit.199@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1888]
	str	q2, [sp, #1872]
	str	q1, [sp, #1920]
	str	q0, [sp, #1904]
Lloh242:
	adrp	x8, l_constinit.201@PAGE
Lloh243:
	add	x8, x8, l_constinit.201@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1760]
	str	q2, [sp, #1744]
Lloh244:
	adrp	x8, l_constinit.202@PAGE
Lloh245:
	add	x8, x8, l_constinit.202@PAGEOFF
	ldp	q2, q3, [x8]
	str	q3, [sp, #1792]
	str	q2, [sp, #1776]
	str	q1, [sp, #1824]
	str	q0, [sp, #1808]
	ldr	q0, [sp, #3184]
	ldr	q1, [sp, #3200]
	stp	q0, q1, [sp, #208]
	ldr	q0, [sp, #3216]
	ldr	q1, [sp, #3232]
	ldr	q2, [sp, #3248]
	ldr	q3, [sp, #3264]
	stp	q2, q3, [sp, #272]
	stp	q0, q1, [sp, #240]
	ldr	q0, [sp, #3088]
	ldr	q1, [sp, #3104]
	stp	q0, q1, [sp, #304]
	ldr	q0, [sp, #3120]
	ldr	q1, [sp, #3136]
	ldr	q2, [sp, #3152]
	ldr	q3, [sp, #3168]
	stp	q2, q3, [sp, #368]
	stp	q0, q1, [sp, #336]
	ldr	q0, [sp, #2992]
	ldr	q1, [sp, #3008]
	stp	q0, q1, [sp, #400]
	ldr	q0, [sp, #3024]
	ldr	q1, [sp, #3040]
	ldr	q2, [sp, #3056]
	ldr	q3, [sp, #3072]
	stp	q2, q3, [sp, #464]
	stp	q0, q1, [sp, #432]
	ldr	q0, [sp, #2896]
	ldr	q1, [sp, #2912]
	stp	q0, q1, [sp, #496]
	ldr	q0, [sp, #2928]
	ldr	q1, [sp, #2944]
	ldr	q2, [sp, #2960]
	ldr	q3, [sp, #2976]
	stp	q2, q3, [sp, #560]
	stp	q0, q1, [sp, #528]
	ldr	q0, [sp, #2800]
	ldr	q1, [sp, #2816]
	stp	q0, q1, [sp, #592]
	ldr	q0, [sp, #2832]
	ldr	q1, [sp, #2848]
	ldr	q2, [sp, #2864]
	ldr	q3, [sp, #2880]
	stp	q2, q3, [sp, #656]
	stp	q0, q1, [sp, #624]
	ldr	q0, [sp, #2704]
	ldr	q1, [sp, #2720]
	stp	q0, q1, [sp, #688]
	ldr	q0, [sp, #2736]
	ldr	q1, [sp, #2752]
	ldr	q2, [sp, #2768]
	ldr	q3, [sp, #2784]
	stp	q2, q3, [sp, #752]
	stp	q0, q1, [sp, #720]
	ldr	q0, [sp, #2608]
	ldr	q1, [sp, #2624]
	stp	q0, q1, [sp, #784]
	ldr	q0, [sp, #2640]
	ldr	q1, [sp, #2656]
	ldr	q2, [sp, #2672]
	ldr	q3, [sp, #2688]
	stp	q2, q3, [sp, #848]
	stp	q0, q1, [sp, #816]
	ldr	q0, [sp, #2512]
	ldr	q1, [sp, #2528]
	stp	q0, q1, [sp, #880]
	ldr	q0, [sp, #2544]
	ldr	q1, [sp, #2560]
	ldr	q2, [sp, #2576]
	ldr	q3, [sp, #2592]
	stp	q2, q3, [sp, #944]
	stp	q0, q1, [sp, #912]
	ldr	q0, [sp, #2416]
	ldr	q1, [sp, #2432]
	stp	q0, q1, [sp, #976]
	ldr	q0, [sp, #2448]
	ldr	q1, [sp, #2464]
	ldr	q2, [sp, #2480]
	ldr	q3, [sp, #2496]
	str	q3, [sp, #1056]
	str	q2, [sp, #1040]
	stp	q0, q1, [sp, #1008]
	ldr	q0, [sp, #2320]
	ldr	q1, [sp, #2336]
	str	q1, [sp, #1088]
	str	q0, [sp, #1072]
	ldr	q0, [sp, #2352]
	ldr	q1, [sp, #2368]
	ldr	q2, [sp, #2384]
	ldr	q3, [sp, #2400]
	str	q3, [sp, #1152]
	str	q2, [sp, #1136]
	str	q1, [sp, #1120]
	str	q0, [sp, #1104]
	ldr	q0, [sp, #2224]
	ldr	q1, [sp, #2240]
	str	q1, [sp, #1184]
	str	q0, [sp, #1168]
	ldr	q0, [sp, #2256]
	ldr	q1, [sp, #2272]
	ldr	q2, [sp, #2288]
	ldr	q3, [sp, #2304]
	str	q3, [sp, #1248]
	str	q2, [sp, #1232]
	str	q1, [sp, #1216]
	str	q0, [sp, #1200]
	ldr	q0, [sp, #2128]
	ldr	q1, [sp, #2144]
	str	q1, [sp, #1280]
	str	q0, [sp, #1264]
	ldr	q0, [sp, #2160]
	ldr	q1, [sp, #2176]
	ldr	q2, [sp, #2192]
	ldr	q3, [sp, #2208]
	str	q3, [sp, #1344]
	str	q2, [sp, #1328]
	str	q1, [sp, #1312]
	str	q0, [sp, #1296]
	ldr	q0, [sp, #2032]
	ldr	q1, [sp, #2048]
	str	q1, [sp, #1376]
	str	q0, [sp, #1360]
	ldr	q0, [sp, #2064]
	ldr	q1, [sp, #2080]
	ldr	q2, [sp, #2096]
	ldr	q3, [sp, #2112]
	str	q3, [sp, #1440]
	str	q2, [sp, #1424]
	str	q1, [sp, #1408]
	str	q0, [sp, #1392]
	ldr	q0, [sp, #1936]
	ldr	q1, [sp, #1952]
	str	q1, [sp, #1472]
	str	q0, [sp, #1456]
	ldr	q0, [sp, #1968]
	ldr	q1, [sp, #1984]
	ldr	q2, [sp, #2000]
	ldr	q3, [sp, #2016]
	str	q3, [sp, #1536]
	str	q2, [sp, #1520]
	str	q1, [sp, #1504]
	str	q0, [sp, #1488]
	ldr	q0, [sp, #1840]
	ldr	q1, [sp, #1856]
	str	q1, [sp, #1568]
	str	q0, [sp, #1552]
	ldr	q0, [sp, #1872]
	ldr	q1, [sp, #1888]
	ldr	q2, [sp, #1904]
	ldr	q3, [sp, #1920]
	str	q3, [sp, #1632]
	str	q2, [sp, #1616]
	str	q1, [sp, #1600]
	str	q0, [sp, #1584]
	ldr	q0, [sp, #1744]
	ldr	q1, [sp, #1760]
	str	q1, [sp, #1664]
	str	q0, [sp, #1648]
	ldr	q0, [sp, #1776]
	ldr	q1, [sp, #1792]
	ldr	q2, [sp, #1808]
	ldr	q3, [sp, #1824]
	str	q3, [sp, #1728]
	str	q2, [sp, #1712]
	str	q1, [sp, #1696]
	str	q0, [sp, #1680]
	add	x8, sp, #48
	sub	x0, x29, #192
	add	x1, sp, #208
	bl	_mk_fn114
	add	x0, sp, #144
	add	x1, sp, #48
	bl	_mk_fn116
	ldp	x8, x9, [sp, #144]
	ldp	x10, x11, [sp, #160]
	adds	x12, x8, x23
	adc	x13, xzr, x21
	asr	x13, x13, #63
	adds	x14, x9, x13
	cinc	x13, x13, hs
	adds	x14, x14, x22
	adc	x13, x13, x21
	asr	x13, x13, #63
	adds	x15, x10, x13
	cinc	x13, x13, hs
	adds	x15, x15, #1
	adc	x13, x13, x21
	asr	x13, x13, #63
	adds	x16, x11, x13
	cinc	x13, x13, hs
	mov	x17, #4294967296                ; =0x100000000
	adds	x16, x16, x17
	adc	x13, x13, x21
	lsr	x17, x13, #63
	asr	x13, x13, #63
	sub	x17, x17, #1
	and	x8, x8, x13
	and	x12, x17, x12
	orr	x24, x12, x8
	and	x8, x9, x13
	and	x9, x17, x14
	orr	x25, x9, x8
	and	x8, x10, x13
	and	x9, x17, x15
	orr	x26, x9, x8
	and	x8, x11, x13
	and	x9, x17, x16
	orr	x27, x9, x8
	orr	x8, x25, x24
	orr	x9, x26, x27
	orr	x8, x8, x9
	cbz	x8, LBB37_9
; %bb.3:
	str	x19, [sp, #8]                   ; 8-byte Folded Spill
	add	x0, sp, #48
	mov	x1, x20
	mov	w2, #32                         ; =0x20
	mov	x3, #0                          ; =0x0
	bl	_mk_fn105
	ldp	x23, x22, [sp, #48]
	ldp	x28, x20, [sp, #64]
Lloh246:
	adrp	x2, l_constinit.98@PAGE
Lloh247:
	add	x2, x2, l_constinit.98@PAGEOFF
	add	x0, sp, #144
	sub	x1, x29, #192
	bl	_mk_fn93
Lloh248:
	adrp	x8, l_constinit.99@PAGE
Lloh249:
	add	x8, x8, l_constinit.99@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [x29, #-128]
	mov	w19, #255                       ; =0xff
Lloh250:
	adrp	x21, l_constinit.97@PAGE
Lloh251:
	add	x21, x21, l_constinit.97@PAGEOFF
	b	LBB37_5
LBB37_4:                                ;   in Loop: Header=BB37_5 Depth=1
	sub	x19, x19, #1
	cmn	x19, #1
	b.eq	LBB37_7
LBB37_5:                                ; =>This Inner Loop Header: Depth=1
	add	x0, sp, #48
	sub	x1, x29, #128
	sub	x2, x29, #128
	bl	_mk_fn93
	ldp	q0, q1, [sp, #48]
	stp	q0, q1, [x29, #-128]
	lsr	x8, x19, #6
	ldr	x8, [x21, x8, lsl #3]
	lsr	x8, x8, x19
	tbz	w8, #0, LBB37_4
; %bb.6:                                ;   in Loop: Header=BB37_5 Depth=1
	sub	x0, x29, #128
	add	x1, sp, #48
	add	x2, sp, #144
	bl	_mk_fn93
	b	LBB37_4
LBB37_7:
	mov	x8, #55983                      ; =0xdaaf
	movk	x8, #924, lsl #16
	movk	x8, #13629, lsl #32
	movk	x8, #3142, lsl #48
	adds	x8, x23, x8
	mov	x21, #-1                        ; =0xffffffffffffffff
	cinc	x9, x21, hs
	asr	x9, x9, #63
	mov	x10, #24956                     ; =0x617c
	movk	x10, #22760, lsl #16
	movk	x10, #1362, lsl #32
	movk	x10, #17177, lsl #48
	adds	x10, x22, x10
	cinc	x11, x21, hs
	adds	x10, x10, x9
	adc	x9, x11, x9
	asr	x9, x9, #63
	adds	x11, x28, x9
	cinc	x9, x9, hs
	adds	x11, x11, #1
	adc	x9, x9, x19
	asr	x9, x9, #63
	adds	x12, x20, x9
	cinc	x9, x9, hs
	mov	x13, #4294967296                ; =0x100000000
	adds	x12, x12, x13
	adc	x9, x9, x19
	lsr	x13, x9, #63
	asr	x9, x9, #63
	sub	x13, x13, #1
	and	x14, x23, x9
	and	x8, x13, x8
	orr	x23, x8, x14
	and	x8, x22, x9
	and	x10, x13, x10
	orr	x22, x10, x8
	and	x8, x28, x9
	and	x10, x13, x11
	orr	x28, x10, x8
	and	x8, x20, x9
	and	x9, x13, x12
	orr	x20, x9, x8
Lloh252:
	adrp	x2, l_constinit.98@PAGE
Lloh253:
	add	x2, x2, l_constinit.98@PAGEOFF
	add	x0, sp, #144
	sub	x1, x29, #160
	bl	_mk_fn93
	stp	x24, x25, [sp, #16]
	stp	x26, x27, [sp, #32]
	add	x0, sp, #48
	add	x1, sp, #144
	add	x2, sp, #16
	bl	_mk_fn93
	ldp	x8, x9, [sp, #48]
	ldp	x10, x11, [sp, #64]
	adds	x8, x8, x23
	adcs	x9, x9, x22
	adcs	x10, x10, x28
	adcs	x11, x11, x20
	cset	w12, hs
	mov	x13, #55983                     ; =0xdaaf
	movk	x13, #924, lsl #16
	movk	x13, #13629, lsl #32
	movk	x13, #3142, lsl #48
	adds	x13, x8, x13
	cinc	x14, x21, hs
	asr	x14, x14, #63
	mov	x15, #24956                     ; =0x617c
	movk	x15, #22760, lsl #16
	movk	x15, #1362, lsl #32
	movk	x15, #17177, lsl #48
	adds	x15, x14, x15
	adc	x14, x14, x21
	adds	x15, x15, x9
	cinc	x14, x14, hs
	asr	x14, x14, #63
	adds	x16, x14, x10
	cinc	x14, x14, hs
	adds	x16, x16, #1
	adc	x14, x14, x19
	asr	x14, x14, #63
	adds	x17, x14, x11
	cinc	x14, x14, hs
	mov	x0, #4294967296                 ; =0x100000000
	adds	x17, x17, x0
	adc	x14, x14, x19
	cmp	x12, x14, lsr #63
	csel	x8, x8, x13, lo
	csel	x9, x9, x15, lo
	csel	x10, x10, x16, lo
	stp	x8, x9, [sp, #144]
	csel	x8, x11, x17, lo
	stp	x10, x8, [sp, #160]
	add	x0, sp, #48
	sub	x1, x29, #128
	add	x2, sp, #144
	bl	_mk_fn93
	ldp	x19, x20, [sp, #48]
	ldp	x21, x22, [sp, #64]
	orr	x8, x20, x19
	orr	x9, x21, x22
	orr	x8, x8, x9
	cbz	x8, LBB37_9
; %bb.8:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #48]
	stp	q0, q0, [sp, #80]
	stp	x24, x25, [sp, #144]
	stp	x26, x27, [sp, #160]
	add	x0, sp, #144
	add	x1, sp, #48
	mov	w2, #64                         ; =0x40
	mov	x3, #0                          ; =0x0
	bl	_mk_fn106
	stp	x19, x20, [sp, #144]
	stp	x21, x22, [sp, #160]
	add	x0, sp, #144
	add	x1, sp, #48
	mov	w2, #64                         ; =0x40
	mov	w3, #32                         ; =0x20
	bl	_mk_fn106
	ldp	q0, q1, [sp, #48]
	ldr	x8, [sp, #8]                    ; 8-byte Folded Reload
	stp	q0, q1, [x8]
	ldp	q0, q1, [sp, #80]
	stp	q0, q1, [x8, #32]
	mov	w0, #1                          ; =0x1
	b	LBB37_10
LBB37_9:
	mov	w0, #0                          ; =0x0
LBB37_10:
	add	sp, sp, #3392
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #48]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #32]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #96             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh244, Lloh245
	.loh AdrpAdd	Lloh242, Lloh243
	.loh AdrpAdd	Lloh240, Lloh241
	.loh AdrpAdd	Lloh238, Lloh239
	.loh AdrpAdd	Lloh236, Lloh237
	.loh AdrpAdd	Lloh234, Lloh235
	.loh AdrpAdd	Lloh232, Lloh233
	.loh AdrpAdd	Lloh230, Lloh231
	.loh AdrpAdd	Lloh228, Lloh229
	.loh AdrpAdd	Lloh226, Lloh227
	.loh AdrpAdd	Lloh224, Lloh225
	.loh AdrpAdd	Lloh222, Lloh223
	.loh AdrpAdd	Lloh220, Lloh221
	.loh AdrpAdd	Lloh218, Lloh219
	.loh AdrpAdd	Lloh216, Lloh217
	.loh AdrpAdd	Lloh214, Lloh215
	.loh AdrpAdd	Lloh212, Lloh213
	.loh AdrpAdd	Lloh210, Lloh211
	.loh AdrpAdd	Lloh208, Lloh209
	.loh AdrpAdd	Lloh206, Lloh207
	.loh AdrpAdd	Lloh204, Lloh205
	.loh AdrpAdd	Lloh202, Lloh203
	.loh AdrpAdd	Lloh200, Lloh201
	.loh AdrpAdd	Lloh198, Lloh199
	.loh AdrpAdd	Lloh196, Lloh197
	.loh AdrpAdd	Lloh194, Lloh195
	.loh AdrpAdd	Lloh192, Lloh193
	.loh AdrpAdd	Lloh190, Lloh191
	.loh AdrpAdd	Lloh188, Lloh189
	.loh AdrpAdd	Lloh186, Lloh187
	.loh AdrpAdd	Lloh184, Lloh185
	.loh AdrpAdd	Lloh250, Lloh251
	.loh AdrpAdd	Lloh248, Lloh249
	.loh AdrpAdd	Lloh246, Lloh247
	.loh AdrpAdd	Lloh252, Lloh253
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn127
_mk_fn127:                              ; @mk_fn127
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #464
	stp	x22, x21, [sp, #416]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #432]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #448]            ; 16-byte Folded Spill
	add	x29, sp, #448
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	mov	x19, x2
	mov	x21, x1
	mov	x20, x0
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #144]
	add	x1, sp, #144
	bl	_mk_fn120
	cbz	w0, LBB38_5
; %bb.1:
	mov	x0, sp
	mov	x1, x21
	mov	w2, #32                         ; =0x20
	mov	x3, #0                          ; =0x0
	bl	_mk_fn105
	ldp	x8, x9, [sp]
	ldp	x10, x11, [sp, #16]
	strb	wzr, [sp, #32]
	movi.2d	v0, #0000000000000000
	stur	q0, [sp, #58]
	stur	q0, [sp, #74]
	stur	wzr, [sp, #90]
	strh	wzr, [sp, #94]
	strb	wzr, [sp, #96]
	ldp	q0, q1, [x20]
	stur	q0, [sp, #33]
	movi.16b	v0, #1
	mov	x12, #55983                     ; =0xdaaf
	movk	x12, #924, lsl #16
	movk	x12, #13629, lsl #32
	movk	x12, #3142, lsl #48
	adds	x12, x8, x12
	mov	x13, #-1                        ; =0xffffffffffffffff
	adc	x14, xzr, x13
	asr	x14, x14, #63
	adds	x15, x9, x14
	cinc	x14, x14, hs
	mov	x16, #24956                     ; =0x617c
	movk	x16, #22760, lsl #16
	movk	x16, #1362, lsl #32
	movk	x16, #17177, lsl #48
	adds	x15, x15, x16
	adc	x14, x14, x13
	asr	x14, x14, #63
	adds	x16, x10, x14
	cinc	x14, x14, hs
	adds	x16, x16, #1
	adc	x14, x14, x13
	asr	x14, x14, #63
	adds	x17, x11, x14
	cinc	x14, x14, hs
	mov	x0, #4294967296                 ; =0x100000000
	adds	x17, x17, x0
	adc	x13, x14, x13
	lsr	x14, x13, #63
	asr	x13, x13, #63
	sub	x14, x14, #1
	stp	q0, q0, [sp]
	stur	q1, [sp, #49]
	and	x8, x8, x13
	and	x12, x14, x12
	orr	x8, x12, x8
	and	x9, x9, x13
	and	x12, x14, x15
	orr	x9, x12, x9
	and	x10, x10, x13
	and	x12, x14, x16
	orr	x10, x12, x10
	and	x11, x11, x13
	and	x12, x14, x17
	stp	x8, x9, [sp, #176]
	orr	x8, x12, x11
	stp	x10, x8, [sp, #192]
	add	x0, sp, #176
	mov	x1, sp
	mov	w2, #97                         ; =0x61
	mov	w3, #65                         ; =0x41
	bl	_mk_fn106
	movi.16b	v0, #1
	stp	q0, q0, [x29, #-64]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-96]
	strb	wzr, [sp, #32]
	sub	x0, x29, #128
	sub	x1, x29, #96
	mov	x2, sp
	mov	w3, #97                         ; =0x61
	mov	w4, #97                         ; =0x61
	bl	_mk_fn126
	ldp	q0, q1, [x29, #-128]
	stp	q0, q1, [x29, #-96]
	sub	x0, x29, #160
	sub	x1, x29, #128
	sub	x2, x29, #64
	mov	w3, #32                         ; =0x20
	mov	w4, #32                         ; =0x20
	bl	_mk_fn126
	ldp	q0, q1, [x29, #-160]
	stp	q0, q1, [x29, #-64]
	ldp	q0, q1, [x29, #-64]
	stp	q0, q1, [sp]
	mov	w8, #1                          ; =0x1
	strb	w8, [sp, #32]
	sub	x0, x29, #96
	sub	x1, x29, #128
	mov	x2, sp
	mov	w3, #97                         ; =0x61
	mov	w4, #97                         ; =0x61
	bl	_mk_fn126
	sub	x0, x29, #64
	sub	x1, x29, #96
	sub	x2, x29, #160
	mov	w3, #32                         ; =0x20
	mov	w4, #32                         ; =0x20
	bl	_mk_fn126
	movi.2d	v0, #0000000000000000
	str	q0, [sp, #176]
	str	d0, [sp, #192]
	str	wzr, [sp, #200]
	strb	wzr, [sp, #204]
	mov	w20, #64                        ; =0x40
LBB38_2:                                ; =>This Inner Loop Header: Depth=1
	sub	x0, x29, #192
	sub	x1, x29, #96
	sub	x2, x29, #64
	mov	w3, #32                         ; =0x20
	mov	w4, #32                         ; =0x20
	bl	_mk_fn126
	ldp	q0, q1, [x29, #-192]
	stp	q0, q1, [x29, #-64]
	sub	x0, x29, #192
	add	x1, sp, #112
	bl	_mk_fn120
	tbnz	w0, #0, LBB38_6
; %bb.3:                                ;   in Loop: Header=BB38_2 Depth=1
	ldp	q0, q1, [x29, #-64]
	stp	q0, q1, [sp, #176]
	strb	wzr, [sp, #208]
	add	x0, sp, #224
	sub	x1, x29, #96
	add	x2, sp, #176
	mov	w3, #33                         ; =0x21
	mov	w4, #33                         ; =0x21
	bl	_mk_fn126
	ldp	q0, q1, [sp, #224]
	stp	q0, q1, [x29, #-96]
	sub	x0, x29, #64
	add	x1, sp, #224
	sub	x2, x29, #192
	mov	w3, #32                         ; =0x20
	mov	w4, #32                         ; =0x20
	bl	_mk_fn126
	subs	x20, x20, #1
	b.ne	LBB38_2
; %bb.4:
	mov	w0, #0                          ; =0x0
LBB38_5:
	ldp	x29, x30, [sp, #448]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #432]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #416]            ; 16-byte Folded Reload
	add	sp, sp, #464
	ret
LBB38_6:
	ldp	q0, q1, [x29, #-192]
	stp	q0, q1, [x19]
	mov	w0, #1                          ; =0x1
	ldp	x29, x30, [sp, #448]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #432]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #416]            ; 16-byte Folded Reload
	add	sp, sp, #464
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn126
_mk_fn126:                              ; @mk_fn126
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-96]!           ; 16-byte Folded Spill
	stp	x26, x25, [sp, #16]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #32]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #48]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #64]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	sub	sp, sp, #544
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	mov	x22, x4
	mov	x21, x3
	mov	x20, x2
	mov	x19, x0
	mov	x8, #0                          ; =0x0
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #304]
	stp	q0, q0, [sp, #336]
	add	x23, sp, #32
	stp	q0, q0, [x29, #-144]
	mov	w9, #54                         ; =0x36
	add	x10, sp, #304
	mov	w11, #92                        ; =0x5c
	sub	x12, x29, #144
	stp	q0, q0, [x29, #-112]
	b	LBB39_3
LBB39_1:                                ;   in Loop: Header=BB39_3 Depth=1
	ldrb	w13, [x1, x8]
LBB39_2:                                ;   in Loop: Header=BB39_3 Depth=1
	eor	w14, w13, w9
	strb	w14, [x10, x8]
	eor	w13, w13, w11
	strb	w13, [x12, x8]
	add	x8, x8, #1
	cmp	x8, #64
	b.eq	LBB39_5
LBB39_3:                                ; =>This Inner Loop Header: Depth=1
	cmp	x8, #31
	b.ls	LBB39_1
; %bb.4:                                ;   in Loop: Header=BB39_3 Depth=1
	mov	w13, #0                         ; =0x0
	b	LBB39_2
LBB39_5:
	mov	x8, #0                          ; =0x0
	mov	x24, #0                         ; =0x0
Lloh254:
	adrp	x9, l_constinit.214@PAGE
Lloh255:
	add	x9, x9, l_constinit.214@PAGEOFF
	ldp	q0, q1, [x9]
	stp	q1, q0, [sp]                    ; 32-byte Folded Spill
	stp	q0, q1, [x29, #-176]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #32]
	stp	q0, q0, [sp, #64]
	add	x25, sp, #304
	add	x26, sp, #32
	b	LBB39_7
LBB39_6:                                ;   in Loop: Header=BB39_7 Depth=1
	add	x24, x24, #1
	cmp	x24, #64
	b.eq	LBB39_9
LBB39_7:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x25, x24]
	strb	w10, [x26, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB39_6
; %bb.8:                                ;   in Loop: Header=BB39_7 Depth=1
	sub	x0, x29, #176
	add	x1, sp, #32
	bl	_mk_fn42
	mov	x8, #0                          ; =0x0
	b	LBB39_6
LBB39_9:
	cmp	x22, x21
	csel	x24, x22, x21, lo
	ldp	q0, q1, [x29, #-176]
	stp	q0, q1, [sp, #208]
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [sp, #240]
	ldp	q0, q1, [sp, #64]
	stp	q0, q1, [sp, #272]
	ldp	q0, q1, [x29, #-144]
	ldp	q2, q3, [x29, #-112]
	stur	q3, [x23, #152]
	stur	q2, [x23, #136]
	stur	q1, [sp, #152]
	stur	q0, [sp, #136]
	ldp	q0, q1, [sp, #208]
	stp	q0, q1, [x29, #-144]
	add	x22, sp, #32
	ldp	q0, q1, [sp, #240]
	stp	q0, q1, [sp, #304]
	ldp	q0, q1, [sp, #272]
	stp	q0, q1, [sp, #336]
	cbz	x21, LBB39_14
; %bb.10:
	mov	x8, #0                          ; =0x0
	add	x21, sp, #304
	mov	x23, x24
	b	LBB39_12
LBB39_11:                               ;   in Loop: Header=BB39_12 Depth=1
	subs	x23, x23, #1
	b.eq	LBB39_14
LBB39_12:                               ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x20], #1
	strb	w10, [x21, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB39_11
; %bb.13:                               ;   in Loop: Header=BB39_12 Depth=1
	sub	x0, x29, #144
	add	x1, sp, #304
	bl	_mk_fn42
	mov	x8, #0                          ; =0x0
	b	LBB39_11
LBB39_14:
	ldp	q0, q1, [x29, #-144]
	stp	q0, q1, [sp, #32]
	ldp	q0, q1, [sp, #304]
	stp	q0, q1, [x22, #32]
	ldp	q0, q1, [sp, #336]
	stp	q0, q1, [x22, #64]
	add	x8, x24, #64
	str	x8, [sp, #128]
	sub	x0, x29, #208
	add	x1, sp, #32
	bl	_mk_fn44
	mov	x8, #0                          ; =0x0
	str	xzr, [sp, #400]
	ldp	q0, q1, [sp]                    ; 32-byte Folded Reload
	stp	q1, q0, [x29, #-176]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-144]
	mov	w20, #104                       ; =0x68
	sub	x21, x29, #144
	stp	q0, q0, [x29, #-112]
	b	LBB39_16
LBB39_15:                               ;   in Loop: Header=BB39_16 Depth=1
	add	x20, x20, #1
	cmp	x20, #168
	b.eq	LBB39_18
LBB39_16:                               ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22, x20]
	strb	w10, [x21, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB39_15
; %bb.17:                               ;   in Loop: Header=BB39_16 Depth=1
	sub	x0, x29, #176
	sub	x1, x29, #144
	bl	_mk_fn42
	mov	x8, #0                          ; =0x0
	b	LBB39_15
LBB39_18:
	mov	x8, #0                          ; =0x0
	mov	x21, #0                         ; =0x0
	add	x20, sp, #304
	ldp	q0, q1, [x29, #-176]
	stp	q0, q1, [sp, #304]
	ldp	q2, q3, [x29, #-144]
	stp	q2, q3, [sp, #336]
	ldp	q2, q3, [x29, #-112]
	stp	q2, q3, [sp, #368]
	stp	q0, q1, [x29, #-176]
	ldp	q0, q1, [sp, #336]
	stp	q0, q1, [x29, #-144]
	ldp	q0, q1, [sp, #368]
	sub	x22, x29, #208
	sub	x23, x29, #144
	stp	q0, q1, [x29, #-112]
	b	LBB39_20
LBB39_19:                               ;   in Loop: Header=BB39_20 Depth=1
	add	x21, x21, #1
	cmp	x21, #32
	b.eq	LBB39_22
LBB39_20:                               ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22, x21]
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB39_19
; %bb.21:                               ;   in Loop: Header=BB39_20 Depth=1
	sub	x0, x29, #176
	sub	x1, x29, #144
	bl	_mk_fn42
	mov	x8, #0                          ; =0x0
	b	LBB39_19
LBB39_22:
	ldp	q0, q1, [x29, #-176]
	stp	q0, q1, [sp, #304]
	ldp	q0, q1, [x29, #-144]
	stp	q0, q1, [x20, #32]
	ldp	q0, q1, [x29, #-112]
	stp	q0, q1, [x20, #64]
	mov	w8, #96                         ; =0x60
	str	x8, [sp, #400]
	sub	x0, x29, #144
	add	x1, sp, #304
	bl	_mk_fn44
	ldp	q0, q1, [x29, #-144]
	stp	q0, q1, [x19]
	add	sp, sp, #544
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #48]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #32]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #96             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh254, Lloh255
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn44
_mk_fn44:                               ; @mk_fn44
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #128
	stp	x20, x19, [sp, #96]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #112]            ; 16-byte Folded Spill
	add	x29, sp, #112
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x19, x0
	ldp	q0, q1, [x1]
	stp	q0, q1, [sp]
	ldp	q0, q1, [x1, #32]
	stp	q0, q1, [sp, #32]
	ldp	q0, q1, [x1, #64]
	stp	q0, q1, [sp, #64]
	ldr	x20, [x1, #96]
	and	x8, x20, #0x3f
	add	x9, sp, #32
	mov	w10, #128                       ; =0x80
	strb	w10, [x9, x8]
	cmp	x8, #63
	b.eq	LBB40_16
; %bb.1:
	add	x9, x8, #1
	eor	x10, x8, #0x3f
	cmp	x10, #4
	b.lo	LBB40_13
; %bb.2:
	cmp	x10, #16
	b.hs	LBB40_4
; %bb.3:
	mov	x11, #0                         ; =0x0
	b	LBB40_9
LBB40_4:
	and	x11, x10, #0x30
	movi.2d	v0, #0000000000000000
	add	x12, sp, #32
	str	q0, [x12, x9]
	cmp	x11, #16
	b.eq	LBB40_7
; %bb.5:
	add	x12, x8, x12
	stur	q0, [x12, #17]
	cmp	x11, #32
	b.eq	LBB40_7
; %bb.6:
	add	x12, sp, #32
	add	x12, x8, x12
	stur	q0, [x12, #33]
LBB40_7:
	cmp	x10, x11
	b.eq	LBB40_15
; %bb.8:
	tst	x10, #0xc
	b.eq	LBB40_12
LBB40_9:
	and	x12, x10, #0x3c
	add	x9, x9, x12
	sub	x13, x11, x12
	add	x14, sp, #32
	add	x11, x11, x14
	add	x11, x11, x8
	add	x11, x11, #1
LBB40_10:                               ; =>This Inner Loop Header: Depth=1
	str	wzr, [x11], #4
	adds	x13, x13, #4
	b.ne	LBB40_10
; %bb.11:
	cmp	x10, x12
	b.ne	LBB40_13
	b	LBB40_15
LBB40_12:
	add	x9, x9, x11
LBB40_13:
	add	x10, sp, #32
LBB40_14:                               ; =>This Inner Loop Header: Depth=1
	strb	wzr, [x10, x9]
	add	x9, x9, #1
	cmp	x9, #64
	b.ne	LBB40_14
LBB40_15:
	cmp	x8, #56
	b.lo	LBB40_17
LBB40_16:
	mov	x0, sp
	add	x1, sp, #32
	bl	_mk_fn42
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #32]
	str	q0, [sp, #64]
	str	d0, [sp, #80]
LBB40_17:
	lsl	x8, x20, #3
	rev	x8, x8
	str	x8, [sp, #88]
	mov	x0, sp
	add	x1, sp, #32
	bl	_mk_fn42
	ldp	w8, w9, [sp]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [x19]
	ldp	w8, w9, [sp, #8]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [x19, #8]
	ldp	w8, w9, [sp, #16]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [x19, #16]
	ldp	w8, w9, [sp, #24]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [x19, #24]
	ldp	x29, x30, [sp, #112]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #96]             ; 16-byte Folded Reload
	add	sp, sp, #128
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn42
_mk_fn42:                               ; @mk_fn42
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #320
	stp	x28, x27, [sp, #256]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #272]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #288]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #304]            ; 16-byte Folded Spill
	.cfi_def_cfa_offset 320
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w27, -56
	.cfi_offset w28, -64
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #64]
	stp	q0, q0, [sp, #96]
	stp	q0, q0, [sp, #128]
	stp	q0, q0, [sp, #160]
	stp	q0, q0, [sp, #192]
	ldp	w8, w9, [x1]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp]
	ldp	w8, w9, [x1, #8]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #8]
	ldp	w8, w9, [x1, #16]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #16]
	ldp	w8, w9, [x1, #24]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #24]
	ldp	w8, w9, [x1, #32]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #32]
	ldp	w8, w9, [x1, #40]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #40]
	ldp	w8, w9, [x1, #48]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #48]
	ldp	w8, w9, [x1, #56]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [sp, #56]
	mov	w8, #64                         ; =0x40
	mov	x9, sp
	stp	q0, q0, [sp, #224]
LBB41_1:                                ; =>This Inner Loop Header: Depth=1
	add	x10, x9, x8
	ldur	w11, [x10, #-8]
	ldp	w13, w12, [x10, #-64]
	ror	w14, w12, #7
	eor	w14, w14, w12, ror #18
	eor	w12, w14, w12, lsr #3
	ror	w14, w11, #17
	eor	w14, w14, w11, ror #19
	eor	w11, w14, w11, lsr #10
	ldur	w14, [x10, #-28]
	add	w13, w13, w14
	add	w12, w12, w13
	add	w11, w12, w11
	str	w11, [x10]
	add	x8, x8, #4
	cmp	x8, #256
	b.ne	LBB41_1
; %bb.2:
	mov	x12, #0                         ; =0x0
	ldp	w10, w11, [x0]
	ldp	w8, w9, [x0, #8]
Lloh256:
	adrp	x3, l_constinit.213@PAGE
Lloh257:
	add	x3, x3, l_constinit.213@PAGEOFF
	ldp	w14, w13, [x0, #16]
	mov	x5, sp
	mov	x7, x10
	mov	x6, x11
	mov	x4, x8
	mov	x19, x9
	ldp	w16, w15, [x0, #24]
	mov	x20, x14
	mov	x2, x13
	mov	x1, x16
	mov	x17, x15
LBB41_3:                                ; =>This Inner Loop Header: Depth=1
	mov	x21, x17
	mov	x17, x1
	mov	x1, x2
	mov	x2, x20
	ror	w20, w20, #6
	eor	w20, w20, w2, ror #11
	eor	w20, w20, w2, ror #25
	and	w22, w2, w1
	bic	w23, w17, w2
	orr	w22, w22, w23
	ldr	w23, [x3, x12]
	ldr	w24, [x5, x12]
	add	w21, w22, w21
	add	w20, w21, w20
	add	w21, w23, w24
	add	w21, w20, w21
	add	w20, w21, w19
	mov	x19, x4
	mov	x4, x6
	mov	x6, x7
	ror	w7, w7, #2
	eor	w7, w7, w6, ror #13
	eor	w7, w7, w6, ror #22
	eor	w22, w4, w19
	and	w22, w22, w6
	and	w23, w4, w19
	eor	w22, w22, w23
	add	w7, w7, w22
	add	w7, w7, w21
	add	x12, x12, #4
	cmp	x12, #256
	b.ne	LBB41_3
; %bb.4:
	add	w10, w7, w10
	add	w11, w6, w11
	stp	w10, w11, [x0]
	add	w8, w4, w8
	add	w9, w19, w9
	stp	w8, w9, [x0, #8]
	add	w8, w20, w14
	add	w9, w2, w13
	stp	w8, w9, [x0, #16]
	add	w8, w1, w16
	add	w9, w17, w15
	stp	w8, w9, [x0, #24]
	ldp	x20, x19, [sp, #304]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #288]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #272]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #256]            ; 16-byte Folded Reload
	add	sp, sp, #320
	ret
	.loh AdrpAdd	Lloh256, Lloh257
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__const
	.p2align	3, 0x0                          ; @constinit.10
l_constinit.10:
	.quad	-2838148052449706529            ; 0xd89cdf6229c4bddf
	.quad	-5985277524727025520            ; 0xacf005cd78843090
	.quad	-1899920169839284522            ; 0xe5a220abf7212ed6
	.quad	-2580555864783501260            ; 0xdc30061d04874834

	.p2align	3, 0x0                          ; @constinit.18
l_constinit.18:
	.quad	0                               ; 0x0
	.quad	1073741824                      ; 0x40000000
	.quad	4611686018427387904             ; 0x4000000000000000
	.quad	4611686017353646080             ; 0x3fffffffc0000000

	.p2align	3, 0x0                          ; @constinit.22
l_constinit.22:
	.quad	3                               ; 0x3
	.quad	-17179869185                    ; 0xfffffffbffffffff
	.quad	-2                              ; 0xfffffffffffffffe
	.quad	21474836477                     ; 0x4fffffffd

	.p2align	3, 0x0                          ; @constinit.25
l_constinit.25:
	.quad	1                               ; 0x1
	.quad	0                               ; 0x0
	.quad	0                               ; 0x0
	.quad	0                               ; 0x0

	.p2align	3, 0x0                          ; @constinit.86
l_constinit.86:
	.quad	-3                              ; 0xfffffffffffffffd
	.quad	4294967295                      ; 0xffffffff
	.quad	0                               ; 0x0
	.quad	-4294967295                     ; 0xffffffff00000001

	.p2align	3, 0x0                          ; @constinit.95
l_constinit.95:
	.quad	-884452912994769583             ; 0xf3b9cac2fc632551
	.quad	-4834901526196019580            ; 0xbce6faada7179e84
	.quad	-1                              ; 0xffffffffffffffff
	.quad	-4294967296                     ; 0xffffffff00000000

	.p2align	3, 0x0                          ; @constinit.97
l_constinit.97:
	.quad	-884452912994769585             ; 0xf3b9cac2fc63254f
	.quad	-4834901526196019580            ; 0xbce6faada7179e84
	.quad	-1                              ; 0xffffffffffffffff
	.quad	-4294967296                     ; 0xffffffff00000000

	.p2align	3, 0x0                          ; @constinit.98
l_constinit.98:
	.quad	-8996981949549908318            ; 0x83244c95be79eea2
	.quad	5087230966250696614             ; 0x4699799c49bd6fa6
	.quad	2901921493521525849             ; 0x2845b2392b6bec59
	.quad	7413256579398063648             ; 0x66e12d94f3d95620

	.p2align	3, 0x0                          ; @constinit.99
l_constinit.99:
	.quad	884452912994769583              ; 0xc46353d039cdaaf
	.quad	4834901526196019579             ; 0x4319055258e8617b
	.quad	0                               ; 0x0
	.quad	4294967295                      ; 0xffffffff

	.p2align	3, 0x0                          ; @constinit.159
l_constinit.159:
	.quad	8784043285714375740             ; 0x79e730d418a9143c
	.quad	8483257759279461889             ; 0x75ba95fc5fedb601
	.quad	8789745728267363600             ; 0x79fb732b77622510
	.quad	1770019616739251654             ; 0x18905f76a53755c6

	.p2align	3, 0x0                          ; @constinit.160
l_constinit.160:
	.quad	-2453807210370345462            ; 0xddf25357ce95560a
	.quad	-8409706061646666660            ; 0x8b4ab8e4ba19e45c
	.quad	-3249199208764148955            ; 0xd2e88688dd21f325
	.quad	-8830996915122840187            ; 0x8571ff1825885d85

	.p2align	3, 0x0                          ; @constinit.162
l_constinit.162:
	.quad	-8863006190035151283            ; 0x850046d410ddd64d
	.quad	-6166866318907440515            ; 0xaa6ae3c1a433827d
	.quad	8296198976379850969             ; 0x732205038d1490d9
	.quad	-667884163863463365             ; 0xf6bb32e43dcf3a3b

	.p2align	3, 0x0                          ; @constinit.163
l_constinit.163:
	.quad	3401986641240187301             ; 0x2f3648d361bee1a5
	.quad	1525831644595056632             ; 0x152cd7cbeb236ff8
	.quad	1849003687033449918             ; 0x19a8fb0e92042dbe
	.quad	8702493044913179195             ; 0x78c577510a5b8a3b

	.p2align	3, 0x0                          ; @constinit.165
l_constinit.165:
	.quad	-23574009011781337              ; 0xffac3f904eebc127
	.quad	-5753357002088807941            ; 0xb027f84a087d81fb
	.quad	7398701556189346968             ; 0x66ad77dd87cbbc98
	.quad	2779682216903406718             ; 0x26936a3fb6ff747e

	.p2align	3, 0x0                          ; @constinit.166
l_constinit.166:
	.quad	-5743114133209634837            ; 0xb04c5c1fc983a7eb
	.quad	6358598532389273114             ; 0x583e47ad0861fe1a
	.quad	8683512038509439374             ; 0x788208311a2ee98e
	.quad	-3030805821043258361            ; 0xd5f06a29e587cc07

	.p2align	3, 0x0                          ; @constinit.168
l_constinit.168:
	.quad	8408419572923862476             ; 0x74b0b50d46918dcc
	.quad	5066733120953500019             ; 0x4650a6edc623c173
	.quad	926242532005776114              ; 0xcdaacace8100af2
	.quad	6301489109130024811             ; 0x577362f541b0176b

	.p2align	3, 0x0                          ; @constinit.169
l_constinit.169:
	.quad	3285079390283344806             ; 0x2d96f24ce4cbaba6
	.quad	1685054835664548935             ; 0x17628471fad6f447
	.quad	7740622190510199342             ; 0x6b6c36dee5ddd22e
	.quad	-8885236780847417245            ; 0x84b14c394c5ab863

	.p2align	3, 0x0                          ; @constinit.171
l_constinit.171:
	.quad	-4748048898908724747            ; 0xbe1b8aaec45c61f5
	.quad	-8003911822661299331            ; 0x90ec649a94b9537d
	.quad	-7774139111501807092            ; 0x941cb5aad076c20c
	.quad	-3961032396731243576            ; 0xc9079605890523c8

	.p2align	3, 0x0                          ; @constinit.172
l_constinit.172:
	.quad	-1499527929896743152            ; 0xeb309b4ae7ba4f10
	.quad	8342189264337602603             ; 0x73c568efe5eb882b
	.quad	3837253281927274344             ; 0x3540a9877e7a1f68
	.quad	8331789856935110934             ; 0x73a076bb2dd1e916

	.p2align	3, 0x0                          ; @constinit.174
l_constinit.174:
	.quad	4627808394696681034             ; 0x403947373e77664a
	.quad	6174000022702321214             ; 0x55ae744f346cee3e
	.quad	-3095496753922202707            ; 0xd50a961a5b17a3ad
	.quad	1371147458593240691             ; 0x13074b5954213673

	.p2align	3, 0x0                          ; @constinit.175
l_constinit.175:
	.quad	-7794778636921871285            ; 0x93d36220d377e44b
	.quad	2998319090323362997             ; 0x299c2b53adff14b5
	.quad	-854324602394665199             ; 0xf424d44cef639f11
	.quad	-6572562282591029409            ; 0xa4c9916d4a07f75f

	.p2align	3, 0x0                          ; @constinit.177
l_constinit.177:
	.quad	524165018444839759              ; 0x746354ea0173b4f
	.quad	3157588572894920951             ; 0x2bd20213d23c00f7
	.quad	-847051985329603832             ; 0xf43eaab50c23bb08
	.quad	1421537803477597699             ; 0x13ba5119c3123e03

	.p2align	3, 0x0                          ; @constinit.178
l_constinit.178:
	.quad	2902517390503550285             ; 0x2847d0303f5b9d4d
	.quad	7440776657136679901             ; 0x6742f2f25da67bdd
	.quad	-1183536458979786347            ; 0xef933bdc77c94195
	.quad	-1518318813288593305            ; 0xeaedd9156e240867

	.p2align	3, 0x0                          ; @constinit.180
l_constinit.180:
	.quad	2878166099891431311             ; 0x27f14cd19499a78f
	.quad	5056053391262430293             ; 0x462ab5c56f9b3455
	.quad	-8101711662430749589            ; 0x8f90f02af02cfc6b
	.quad	-5232187577139387635            ; 0xb763891eb265230d

	.p2align	3, 0x0                          ; @constinit.181
l_constinit.181:
	.quad	-748262015433356937             ; 0xf59da3a9532d4977
	.quad	2441850938900527637             ; 0x21e3327dcf9eba15
	.quad	1314061001345252336             ; 0x123c7b84be60bbf0
	.quad	6263402014353842038             ; 0x56ec12f27706df76

	.p2align	3, 0x0                          ; @constinit.183
l_constinit.183:
	.quad	8487436533858443496             ; 0x75c96e8f264e20e8
	.quad	-6059945222448109503            ; 0xabe6bfed59a7a841
	.quad	3224748875345095424             ; 0x2cc09c0444c8eb00
	.quad	-2280175455979642517            ; 0xe05b3080f0c4e16b

	.p2align	3, 0x0                          ; @constinit.184
l_constinit.184:
	.quad	2213369110503306004             ; 0x1eb7777aa45f3314
	.quad	6246347469485852131             ; 0x56af7bedce5d45e3
	.quad	3129440554298978074             ; 0x2b6e019a88b12f1a
	.quad	605269941184323483              ; 0x86659cdfd835f9b

	.p2align	3, 0x0                          ; @constinit.186
l_constinit.186:
	.quad	3177531230451277512             ; 0x2c18dbd19dc21ec8
	.quad	-7423754583214685895            ; 0x98f9868a0fcf8139
	.quad	8321856985295555401             ; 0x737d2cd648250b49
	.quad	-3719470509835730289            ; 0xcc61c94724b3428f

	.p2align	3, 0x0                          ; @constinit.187
l_constinit.187:
	.quad	876865438755954294              ; 0xc2b407880dd9e76
	.quad	-4306978836819493368            ; 0xc43a8991383fbe08
	.quad	6880705719513638354             ; 0x5f7d2d65779be5d2
	.quad	8678887646434118325             ; 0x78719a54eb3b4ab5

	.p2align	3, 0x0                          ; @constinit.189
l_constinit.189:
	.quad	-1550040870705306620            ; 0xea7d260a6245e404
	.quad	-7069517176679440416            ; 0x9de407956e7fdfe0
	.quad	2302364246994590389             ; 0x1ff3a4158dac1ab5
	.quad	4499255394192625779             ; 0x3e7090f1649c9073

	.p2align	3, 0x0                          ; @constinit.190
l_constinit.190:
	.quad	1906858144627445384             ; 0x1a7685612b944e88
	.quad	2670515414718439880             ; 0x250f939ee57f61c8
	.quad	868537809054295101              ; 0xc0daa891ead643d
	.quad	7535366755622172814             ; 0x68930023e125b88e

	.p2align	3, 0x0                          ; @constinit.192
l_constinit.192:
	.quad	339769604981749608              ; 0x4b71aa7d2697768
	.quad	-6062162901153326541            ; 0xabdedef5ca345a33
	.quad	2596838235904096350             ; 0x2409d29dee37385e
	.quad	5684069910326796630             ; 0x4ee1df77cb83e156

	.p2align	3, 0x0                          ; @constinit.193
l_constinit.193:
	.quad	913125548148611907              ; 0xcac12d91cbb5b43
	.quad	1661497269948077623             ; 0x170ed2f6ca895637
	.quad	2892028918424825190             ; 0x28228cfa8ade6d66
	.quad	9220412792897768138             ; 0x7ff57c9553238aca

	.p2align	3, 0x0                          ; @constinit.195
l_constinit.195:
	.quad	-3691784686143613175            ; 0xccc425634b2ed709
	.quad	1023838193204581133             ; 0xe356769856fd30d
	.quad	-4846765730473011183            ; 0xbcbcd43f559e9811
	.quad	8323909593307920217             ; 0x738477ac5395b759

	.p2align	3, 0x0                          ; @constinit.196
l_constinit.196:
	.quad	3852032956982813055             ; 0x35752b90c00ee17f
	.quad	7526785533690696419             ; 0x68748390742ed2e3
	.quad	8993798556223495105             ; 0x7cd06422bd1f5bc1
	.quad	-306095886232471657             ; 0xfbc08769c9e7b797

	.p2align	3, 0x0                          ; @constinit.198
l_constinit.198:
	.quad	-6754656876898589110            ; 0xa242a35bb0cf664a
	.quad	1328079167955601379             ; 0x126e48f77f9707e3
	.quad	1664008958165329504             ; 0x1717bf54c6832660
	.quad	-383242255448488146             ; 0xfaae7332fd12c72e

	.p2align	3, 0x0                          ; @constinit.199
l_constinit.199:
	.quad	2861243404839114859             ; 0x27b52db7995d586b
	.quad	-4744165493653227582            ; 0xbe29569e832237c2
	.quad	-1665178207430252581            ; 0xe8e4193e2a65e7db
	.quad	1524194541633674171             ; 0x152706dc2eaa1bbb

	.p2align	3, 0x0                          ; @constinit.201
l_constinit.201:
	.quad	8267721299596412251             ; 0x72bcd8b7bc60055b
	.quad	273633183929630283              ; 0x3cc23ee56e27e4b
	.quad	-1282553767069117584            ; 0xee337424e4819370
	.quad	-2113861393989772791            ; 0xe2aa0e430ad3da09

	.p2align	3, 0x0                          ; @constinit.202
l_constinit.202:
	.quad	4663567915067622493             ; 0x40b8524f6383c45d
	.quad	-2925592271918982363            ; 0xd766355442a41b25
	.quad	7273215397645141911             ; 0x64efa6de778a4797
	.quad	2324445691280731636             ; 0x2042170a7079adf4

	.p2align	3, 0x0                          ; @constinit.203
l_constinit.203:
	.quad	1                               ; 0x1
	.quad	-4294967296                     ; 0xffffffff00000000
	.quad	-1                              ; 0xffffffffffffffff
	.quad	4294967294                      ; 0xfffffffe

	.p2align	2, 0x0                          ; @constinit.213
l_constinit.213:
	.long	1116352408                      ; 0x428a2f98
	.long	1899447441                      ; 0x71374491
	.long	3049323471                      ; 0xb5c0fbcf
	.long	3921009573                      ; 0xe9b5dba5
	.long	961987163                       ; 0x3956c25b
	.long	1508970993                      ; 0x59f111f1
	.long	2453635748                      ; 0x923f82a4
	.long	2870763221                      ; 0xab1c5ed5
	.long	3624381080                      ; 0xd807aa98
	.long	310598401                       ; 0x12835b01
	.long	607225278                       ; 0x243185be
	.long	1426881987                      ; 0x550c7dc3
	.long	1925078388                      ; 0x72be5d74
	.long	2162078206                      ; 0x80deb1fe
	.long	2614888103                      ; 0x9bdc06a7
	.long	3248222580                      ; 0xc19bf174
	.long	3835390401                      ; 0xe49b69c1
	.long	4022224774                      ; 0xefbe4786
	.long	264347078                       ; 0xfc19dc6
	.long	604807628                       ; 0x240ca1cc
	.long	770255983                       ; 0x2de92c6f
	.long	1249150122                      ; 0x4a7484aa
	.long	1555081692                      ; 0x5cb0a9dc
	.long	1996064986                      ; 0x76f988da
	.long	2554220882                      ; 0x983e5152
	.long	2821834349                      ; 0xa831c66d
	.long	2952996808                      ; 0xb00327c8
	.long	3210313671                      ; 0xbf597fc7
	.long	3336571891                      ; 0xc6e00bf3
	.long	3584528711                      ; 0xd5a79147
	.long	113926993                       ; 0x6ca6351
	.long	338241895                       ; 0x14292967
	.long	666307205                       ; 0x27b70a85
	.long	773529912                       ; 0x2e1b2138
	.long	1294757372                      ; 0x4d2c6dfc
	.long	1396182291                      ; 0x53380d13
	.long	1695183700                      ; 0x650a7354
	.long	1986661051                      ; 0x766a0abb
	.long	2177026350                      ; 0x81c2c92e
	.long	2456956037                      ; 0x92722c85
	.long	2730485921                      ; 0xa2bfe8a1
	.long	2820302411                      ; 0xa81a664b
	.long	3259730800                      ; 0xc24b8b70
	.long	3345764771                      ; 0xc76c51a3
	.long	3516065817                      ; 0xd192e819
	.long	3600352804                      ; 0xd6990624
	.long	4094571909                      ; 0xf40e3585
	.long	275423344                       ; 0x106aa070
	.long	430227734                       ; 0x19a4c116
	.long	506948616                       ; 0x1e376c08
	.long	659060556                       ; 0x2748774c
	.long	883997877                       ; 0x34b0bcb5
	.long	958139571                       ; 0x391c0cb3
	.long	1322822218                      ; 0x4ed8aa4a
	.long	1537002063                      ; 0x5b9cca4f
	.long	1747873779                      ; 0x682e6ff3
	.long	1955562222                      ; 0x748f82ee
	.long	2024104815                      ; 0x78a5636f
	.long	2227730452                      ; 0x84c87814
	.long	2361852424                      ; 0x8cc70208
	.long	2428436474                      ; 0x90befffa
	.long	2756734187                      ; 0xa4506ceb
	.long	3204031479                      ; 0xbef9a3f7
	.long	3329325298                      ; 0xc67178f2

	.p2align	2, 0x0                          ; @constinit.214
l_constinit.214:
	.long	1779033703                      ; 0x6a09e667
	.long	3144134277                      ; 0xbb67ae85
	.long	1013904242                      ; 0x3c6ef372
	.long	2773480762                      ; 0xa54ff53a
	.long	1359893119                      ; 0x510e527f
	.long	2600822924                      ; 0x9b05688c
	.long	528734635                       ; 0x1f83d9ab
	.long	1541459225                      ; 0x5be0cd19

	.no_dead_strip	_mk_fn114
.subsections_via_symbols
