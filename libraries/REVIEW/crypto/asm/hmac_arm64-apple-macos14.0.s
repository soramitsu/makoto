	.build_version macos, 14, 0	sdk_version 27, 2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_4hmac_new         ; -- Begin function makoto_4hmac_4hmac_new
	.p2align	2
_makoto_4hmac_4hmac_new:                ; @makoto_4hmac_4hmac_new
	.cfi_startproc
; %bb.0:
	mov	x1, x0
	mov	x0, x8
	b	_mk_fn42
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn42
_mk_fn42:                               ; @mk_fn42
	.cfi_startproc
; %bb.0:
	stp	x24, x23, [sp, #-64]!           ; 16-byte Folded Spill
	stp	x22, x21, [sp, #16]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #32]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #48]             ; 16-byte Folded Spill
	add	x29, sp, #48
	sub	sp, sp, #576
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
	ldp	x20, x21, [x1]
Lloh0:
	adrp	x8, l_constinit@PAGE
Lloh1:
	add	x8, x8, l_constinit@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #240]
Lloh2:
	adrp	x23, l_constinit.1@PAGE
Lloh3:
	add	x23, x23, l_constinit.1@PAGEOFF
	cmp	x21, #65
	b.lo	LBB1_2
; %bb.1:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-208]
	stp	q0, q0, [x29, #-176]
	ldp	q0, q1, [x23]
	stp	q0, q1, [x29, #-240]
	stp	q0, q1, [sp, #272]
	ldp	q0, q1, [x29, #-208]
	stp	q0, q1, [sp, #304]
	ldp	q0, q1, [x29, #-176]
	stp	q0, q1, [sp, #336]
	str	xzr, [sp, #368]
	add	x0, sp, #272
	mov	x1, x20
	mov	x2, x21
	bl	_mk_fn19
	add	x0, sp, #240
	add	x1, sp, #272
	bl	_mk_fn20
LBB1_2:
	mov	x22, sp
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-240]
	stp	q0, q0, [x29, #-208]
	stp	q0, q0, [sp, #176]
	stp	q0, q0, [sp, #208]
	cmp	x21, #64
	b.ls	LBB1_8
; %bb.3:
	mov	x8, #0                          ; =0x0
	add	x9, sp, #240
	mov	w10, #54                        ; =0x36
	sub	x11, x29, #240
	mov	w12, #92                        ; =0x5c
	add	x13, sp, #176
	b	LBB1_6
LBB1_4:                                 ;   in Loop: Header=BB1_6 Depth=1
	ldrb	w14, [x9, x8]
LBB1_5:                                 ;   in Loop: Header=BB1_6 Depth=1
	eor	w15, w14, w10
	strb	w15, [x11, x8]
	eor	w14, w14, w12
	strb	w14, [x13, x8]
	add	x8, x8, #1
	cmp	x8, #64
	b.eq	LBB1_13
LBB1_6:                                 ; =>This Inner Loop Header: Depth=1
	cmp	x8, #31
	b.ls	LBB1_4
; %bb.7:                                ;   in Loop: Header=BB1_6 Depth=1
	mov	w14, #0                         ; =0x0
	b	LBB1_5
LBB1_8:
	mov	x8, #0                          ; =0x0
	mov	w9, #54                         ; =0x36
	sub	x10, x29, #240
	mov	w11, #92                        ; =0x5c
	add	x12, sp, #176
	b	LBB1_11
LBB1_9:                                 ;   in Loop: Header=BB1_11 Depth=1
	ldrb	w13, [x20, x8]
LBB1_10:                                ;   in Loop: Header=BB1_11 Depth=1
	eor	w14, w13, w9
	strb	w14, [x10, x8]
	eor	w13, w13, w11
	strb	w13, [x12, x8]
	add	x8, x8, #1
	cmp	x8, #64
	b.eq	LBB1_13
LBB1_11:                                ; =>This Inner Loop Header: Depth=1
	cmp	x8, x21
	b.lo	LBB1_9
; %bb.12:                               ;   in Loop: Header=BB1_11 Depth=1
	mov	w13, #0                         ; =0x0
	b	LBB1_10
LBB1_13:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-112]
	stp	q0, q0, [x29, #-80]
	ldp	q0, q1, [x23]
	stp	q0, q1, [x29, #-144]
	stp	q0, q1, [sp, #272]
	ldp	q0, q1, [x29, #-112]
	stp	q0, q1, [sp, #304]
	ldp	q0, q1, [x29, #-80]
	stp	q0, q1, [sp, #336]
	str	xzr, [sp, #368]
	add	x0, sp, #272
	sub	x1, x29, #240
	mov	w2, #64                         ; =0x40
	bl	_mk_fn19
	ldp	q0, q1, [sp, #336]
	stp	q0, q1, [sp, #64]
	ldr	x8, [sp, #368]
	str	x8, [sp, #96]
	ldp	q0, q1, [sp, #272]
	stp	q0, q1, [sp]
	ldp	q1, q0, [sp, #304]
	stp	q1, q0, [sp, #32]
	ldp	q0, q1, [sp, #208]
	ldp	q3, q2, [sp, #176]
	stur	q3, [sp, #104]
	stur	q1, [x22, #152]
	stur	q0, [x22, #136]
	stur	q2, [sp, #120]
	ldp	q1, q0, [sp]
	stp	q1, q0, [x19]
	ldp	q1, q0, [sp, #64]
	stp	q1, q0, [x19, #64]
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [x19, #32]
	ldr	x8, [sp, #160]
	str	x8, [x19, #160]
	ldp	q1, q0, [sp, #128]
	stp	q1, q0, [x19, #128]
	ldp	q0, q1, [sp, #96]
	stp	q0, q1, [x19, #96]
	add	sp, sp, #576
	ldp	x29, x30, [sp, #48]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #32]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #16]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp], #64             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh2, Lloh3
	.loh AdrpAdd	Lloh0, Lloh1
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_4hmac_update      ; -- Begin function makoto_4hmac_4hmac_update
	.p2align	2
_makoto_4hmac_4hmac_update:             ; @makoto_4hmac_4hmac_update
	.cfi_startproc
; %bb.0:
	stp	x29, x30, [sp, #-16]!           ; 16-byte Folded Spill
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldp	x8, x2, [x1]
	mov	x1, x8
	bl	_mk_fn19
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp], #16             ; 16-byte Folded Reload
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_4hmac_finalize    ; -- Begin function makoto_4hmac_4hmac_finalize
	.p2align	2
_makoto_4hmac_4hmac_finalize:           ; @makoto_4hmac_4hmac_finalize
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #288
	stp	x28, x27, [sp, #240]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #256]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #272]            ; 16-byte Folded Spill
	add	x29, sp, #272
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w27, -40
	.cfi_offset w28, -48
	mov	x19, x0
	mov	x20, x8
	add	x0, sp, #112
	mov	x1, x19
	bl	_mk_fn20
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-96]
	stp	q0, q0, [x29, #-64]
Lloh4:
	adrp	x8, l_constinit.1@PAGE
Lloh5:
	add	x8, x8, l_constinit.1@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [x29, #-128]
	stp	q0, q1, [sp]
	ldp	q0, q1, [x29, #-96]
	stp	q0, q1, [sp, #32]
	ldp	q0, q1, [x29, #-64]
	stp	q0, q1, [sp, #64]
	str	xzr, [sp, #96]
	mov	x0, sp
	add	x1, x19, #104
	mov	w2, #64                         ; =0x40
	bl	_mk_fn19
	mov	x0, sp
	add	x1, sp, #112
	mov	w2, #32                         ; =0x20
	bl	_mk_fn19
	mov	x1, sp
	mov	x0, x20
	bl	_mk_fn20
	ldp	x29, x30, [sp, #272]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #256]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #240]            ; 16-byte Folded Reload
	add	sp, sp, #288
	ret
	.loh AdrpAdd	Lloh4, Lloh5
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_4hmac_authenticate ; -- Begin function makoto_4hmac_4hmac_authenticate
	.p2align	2
_makoto_4hmac_4hmac_authenticate:       ; @makoto_4hmac_4hmac_authenticate
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #496
	stp	x24, x23, [sp, #432]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #448]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #464]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #480]            ; 16-byte Folded Spill
	add	x29, sp, #480
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	mov	x19, x8
	add	x22, sp, #176
	ldr	q0, [x0]
	str	q0, [x22]
	ldp	x20, x21, [x1]
	add	x23, sp, #8
	add	x0, sp, #8
	add	x1, sp, #176
	bl	_mk_fn42
	add	x0, sp, #8
	mov	x1, x20
	mov	x2, x21
	bl	_mk_fn19
	sub	x0, x29, #176
	add	x1, sp, #8
	bl	_mk_fn20
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x22, #192]
	stp	q0, q0, [x22, #224]
Lloh6:
	adrp	x8, l_constinit.1@PAGE
Lloh7:
	add	x8, x8, l_constinit.1@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [x22, #160]
	stp	q0, q1, [x22, #16]
	ldp	q0, q1, [x22, #192]
	stp	q0, q1, [x22, #48]
	ldp	q0, q1, [x22, #224]
	stp	q0, q1, [x22, #80]
	str	xzr, [sp, #288]
	add	x0, sp, #192
	add	x1, x23, #104
	mov	w2, #64                         ; =0x40
	bl	_mk_fn19
	add	x0, sp, #192
	sub	x1, x29, #176
	mov	w2, #32                         ; =0x20
	bl	_mk_fn19
	add	x1, sp, #192
	mov	x0, x19
	bl	_mk_fn20
	ldp	x29, x30, [sp, #480]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #464]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #448]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #432]            ; 16-byte Folded Reload
	add	sp, sp, #496
	ret
	.loh AdrpAdd	Lloh6, Lloh7
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function makoto_4hmac_4hmac_verify
lCPI5_0:
	.byte	1                               ; 0x1
	.byte	2                               ; 0x2
	.byte	4                               ; 0x4
	.byte	8                               ; 0x8
	.byte	16                              ; 0x10
	.byte	32                              ; 0x20
	.byte	64                              ; 0x40
	.byte	128                             ; 0x80
	.byte	1                               ; 0x1
	.byte	2                               ; 0x2
	.byte	4                               ; 0x4
	.byte	8                               ; 0x8
	.byte	16                              ; 0x10
	.byte	32                              ; 0x20
	.byte	64                              ; 0x40
	.byte	128                             ; 0x80
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_4hmac_verify
	.p2align	2
_makoto_4hmac_4hmac_verify:             ; @makoto_4hmac_4hmac_verify
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #320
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
	mov	x19, x0
	ldp	x20, x21, [x1]
	add	x0, sp, #144
	mov	x1, x19
	bl	_mk_fn20
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-96]
	stp	q0, q0, [x29, #-64]
Lloh8:
	adrp	x8, l_constinit.1@PAGE
Lloh9:
	add	x8, x8, l_constinit.1@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [x29, #-128]
	stp	q0, q1, [sp, #32]
	ldp	q0, q1, [x29, #-96]
	stp	q0, q1, [sp, #64]
	ldp	q0, q1, [x29, #-64]
	stp	q0, q1, [sp, #96]
	str	xzr, [sp, #128]
	add	x0, sp, #32
	add	x1, x19, #104
	mov	w2, #64                         ; =0x40
	bl	_mk_fn19
	add	x0, sp, #32
	add	x1, sp, #144
	mov	w2, #32                         ; =0x20
	bl	_mk_fn19
	mov	x0, sp
	add	x1, sp, #32
	bl	_mk_fn20
	cmp	x21, #32
	b.ne	LBB5_2
; %bb.1:
	ldr	q0, [sp]
	ldr	d1, [sp, #16]
	ldr	s2, [sp, #24]
	ushll.8h	v2, v2, #0
	ldrb	w9, [sp, #28]
	ldrb	w10, [sp, #29]
	ldrb	w11, [sp, #30]
	ldrb	w8, [sp, #31]
	ushll.8h	v3, v0, #0
	ushll2.8h	v0, v0, #0
	ldr	q4, [x20]
	orr.8h	v0, #1, lsl #8
	orr.8h	v3, #1, lsl #8
	usubw.8h	v3, v3, v4
	usubw2.8h	v0, v0, v4
	movi.8h	v4, #1, lsl #8
	cmeq.8h	v0, v0, v4
	cmeq.8h	v3, v3, v4
	ushll.8h	v1, v1, #0
	ldr	d5, [x20, #16]
	orr.8h	v1, #1, lsl #8
	usubw.8h	v1, v1, v5
	cmeq.8h	v1, v1, v4
	mvn.16b	v1, v1
	xtn.8b	v1, v1
	ldr	s4, [x20, #24]
	orr.4h	v2, #1, lsl #8
	movi.4h	v5, #1, lsl #8
	usubw.8h	v2, v2, v4
	cmeq.4h	v2, v2, v5
	mvn.8b	v2, v2
	ldrb	w12, [x20, #28]
	orr	x9, x9, #0x100
	sub	x9, x9, x12
	ldrb	w12, [x20, #29]
	orr	x10, x10, #0x100
	sub	x10, x10, x12
	cmp	x10, #256
	cset	w10, ne
	ldrb	w12, [x20, #30]
	orr	x11, x11, #0x100
	sub	x11, x11, x12
	uzp1.16b	v0, v3, v0
Lloh10:
	adrp	x12, lCPI5_0@PAGE
Lloh11:
	ldr	q3, [x12, lCPI5_0@PAGEOFF]
	bic.16b	v0, v3, v0
	ext.16b	v4, v0, v0, #8
	zip1.16b	v0, v0, v4
	addv.8h	h0, v0
	fmov	w12, s0
	umov.h	w13, v2[0]
	mov.b	v1[8], w13
	umov.h	w13, v2[1]
	mov.b	v1[9], w13
	umov.h	w13, v2[2]
	mov.b	v1[10], w13
	umov.h	w13, v2[3]
	mov.b	v1[11], w13
	shl.16b	v0, v1, #7
	cmlt.16b	v0, v0, #0
	and.16b	v0, v0, v3
	ext.16b	v1, v0, v0, #8
	zip1.16b	v0, v0, v1
	addv.8h	h0, v0
	fmov	w13, s0
	bfi	w12, w13, #16, #16
	and	w12, w12, #0xfffffff
	fmov	s0, w12
	cnt.8b	v0, v0
	addv.8b	b0, v0
	fmov	w12, s0
	cmp	x9, #256
	cinc	x9, x12, ne
	cmp	x11, #256
	cinc	x10, x10, ne
	ldrb	w11, [x20, #31]
	orr	x8, x8, #0x100
	sub	x8, x8, x11
	cmp	x8, #256
	cset	w8, ne
	add	x9, x9, x10
	orr	x8, x9, x8
	cmp	x8, #0
	cset	w0, eq
	ldp	x29, x30, [sp, #304]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #288]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #272]            ; 16-byte Folded Reload
	add	sp, sp, #320
	ret
LBB5_2:
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #304]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #288]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #272]            ; 16-byte Folded Reload
	add	sp, sp, #320
	ret
	.loh AdrpAdd	Lloh8, Lloh9
	.loh AdrpLdr	Lloh10, Lloh11
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function makoto_4hmac_4hmac_tags_equal
lCPI6_0:
	.byte	12                              ; 0xc
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	13                              ; 0xd
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	14                              ; 0xe
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	15                              ; 0xf
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
lCPI6_1:
	.byte	8                               ; 0x8
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	9                               ; 0x9
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	10                              ; 0xa
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	11                              ; 0xb
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
lCPI6_2:
	.byte	4                               ; 0x4
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	5                               ; 0x5
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	6                               ; 0x6
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	7                               ; 0x7
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
lCPI6_3:
	.byte	0                               ; 0x0
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	1                               ; 0x1
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	2                               ; 0x2
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	3                               ; 0x3
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.byte	255                             ; 0xff
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_4hmac_tags_equal
	.p2align	2
_makoto_4hmac_4hmac_tags_equal:         ; @makoto_4hmac_4hmac_tags_equal
	.cfi_startproc
; %bb.0:
	ldr	x8, [x0, #8]
	ldr	x9, [x1, #8]
	cmp	x8, x9
	b.ne	LBB6_4
; %bb.1:
	cbz	x8, LBB6_5
; %bb.2:
	stp	d9, d8, [sp, #-16]!             ; 16-byte Folded Spill
	.cfi_def_cfa_offset 16
	.cfi_offset b8, -8
	.cfi_offset b9, -16
	ldr	x9, [x0]
	ldr	x10, [x1]
	cmp	x8, #4
	b.hs	LBB6_6
; %bb.3:
	mov	x11, #0                         ; =0x0
	mov	x12, #0                         ; =0x0
	b	LBB6_15
LBB6_4:
	mov	w0, #0                          ; =0x0
	ret
LBB6_5:
	mov	w0, #1                          ; =0x1
	ret
LBB6_6:
	cmp	x8, #16
	b.hs	LBB6_8
; %bb.7:
	mov	x11, #0                         ; =0x0
	mov	x12, #0                         ; =0x0
	b	LBB6_12
LBB6_8:
	and	x11, x8, #0xfffffffffffffff0
	movi.2d	v0, #0000000000000000
	mov	w12, #256                       ; =0x100
	dup.2d	v1, x12
Lloh12:
	adrp	x12, lCPI6_0@PAGE
Lloh13:
	ldr	q2, [x12, lCPI6_0@PAGEOFF]
Lloh14:
	adrp	x12, lCPI6_1@PAGE
Lloh15:
	ldr	q3, [x12, lCPI6_1@PAGEOFF]
Lloh16:
	adrp	x12, lCPI6_2@PAGE
Lloh17:
	ldr	q4, [x12, lCPI6_2@PAGEOFF]
	movi.2d	v5, #0000000000000000
Lloh18:
	adrp	x12, lCPI6_3@PAGE
Lloh19:
	ldr	q7, [x12, lCPI6_3@PAGEOFF]
	mov	x12, x9
	mov	x13, x10
	mov	x14, x11
	movi.2d	v16, #0000000000000000
	movi.2d	v6, #0000000000000000
	movi.2d	v19, #0000000000000000
	movi.2d	v17, #0000000000000000
	movi.2d	v20, #0000000000000000
	movi.2d	v18, #0000000000000000
LBB6_9:                                 ; =>This Inner Loop Header: Depth=1
	ldr	q21, [x12], #16
	ushll2.8h	v22, v21, #0
	ushll2.4s	v23, v22, #0
	ushll2.2d	v24, v23, #0
	ushll.2d	v23, v23, #0
	ldr	q25, [x13], #16
	ushll.4s	v22, v22, #0
	ushll2.2d	v26, v22, #0
	ushll.8h	v21, v21, #0
	ushll2.4s	v27, v21, #0
	ushll2.2d	v28, v27, #0
	ushll.2d	v22, v22, #0
	ushll.2d	v27, v27, #0
	ushll.4s	v21, v21, #0
	ushll2.2d	v29, v21, #0
	ushll.2d	v21, v21, #0
	orr.16b	v21, v21, v1
	orr.16b	v29, v29, v1
	orr.16b	v27, v27, v1
	orr.16b	v22, v22, v1
	orr.16b	v28, v28, v1
	orr.16b	v26, v26, v1
	orr.16b	v23, v23, v1
	orr.16b	v24, v24, v1
	tbl.16b	v30, { v25 }, v2
	tbl.16b	v31, { v25 }, v3
	tbl.16b	v8, { v25 }, v4
	tbl.16b	v25, { v25 }, v7
	usubw2.2d	v24, v24, v30
	usubw.2d	v23, v23, v30
	usubw2.2d	v26, v26, v31
	usubw2.2d	v28, v28, v8
	usubw.2d	v22, v22, v31
	usubw.2d	v27, v27, v8
	usubw2.2d	v29, v29, v25
	usubw.2d	v21, v21, v25
	cmeq.2d	v21, v21, v1
	mvn.16b	v21, v21
	cmeq.2d	v25, v29, v1
	mvn.16b	v25, v25
	cmeq.2d	v27, v27, v1
	mvn.16b	v27, v27
	cmeq.2d	v22, v22, v1
	mvn.16b	v22, v22
	cmeq.2d	v28, v28, v1
	mvn.16b	v28, v28
	cmeq.2d	v26, v26, v1
	mvn.16b	v26, v26
	cmeq.2d	v23, v23, v1
	mvn.16b	v23, v23
	cmeq.2d	v24, v24, v1
	mvn.16b	v24, v24
	sub.2d	v18, v18, v24
	sub.2d	v20, v20, v23
	sub.2d	v17, v17, v26
	sub.2d	v6, v6, v28
	sub.2d	v19, v19, v22
	sub.2d	v16, v16, v27
	sub.2d	v5, v5, v25
	sub.2d	v0, v0, v21
	subs	x14, x14, #16
	b.ne	LBB6_9
; %bb.10:
	add.2d	v0, v0, v19
	add.2d	v1, v16, v20
	add.2d	v0, v0, v1
	add.2d	v1, v5, v17
	add.2d	v2, v6, v18
	add.2d	v1, v1, v2
	add.2d	v0, v0, v1
	addp.2d	d0, v0
	fmov	x12, d0
	cmp	x8, x11
	b.eq	LBB6_17
; %bb.11:
	tst	x8, #0xc
	b.eq	LBB6_15
LBB6_12:
	mov	x14, x11
	and	x11, x8, #0xfffffffffffffffc
	movi.2d	v0, #0000000000000000
	movi.2d	v1, #0000000000000000
	mov.d	v1[0], x12
	sub	x12, x14, x11
	add	x13, x10, x14
	add	x14, x9, x14
	movi.2d	v2, #0x000000000000ff
	mov	w15, #256                       ; =0x100
	dup.2d	v3, x15
LBB6_13:                                ; =>This Inner Loop Header: Depth=1
	ldr	s4, [x14], #4
	ushll.8h	v4, v4, #0
	ldr	s5, [x13], #4
	ushll.8h	v5, v5, #0
	ushll.4s	v5, v5, #0
	ushll.4s	v4, v4, #0
	ushll2.2d	v6, v4, #0
	and.16b	v6, v6, v2
	ushll.2d	v4, v4, #0
	and.16b	v4, v4, v2
	orr.16b	v4, v4, v3
	orr.16b	v6, v6, v3
	usubw2.2d	v6, v6, v5
	usubw.2d	v4, v4, v5
	cmeq.2d	v4, v4, v3
	mvn.16b	v4, v4
	cmeq.2d	v5, v6, v3
	mvn.16b	v5, v5
	sub.2d	v0, v0, v5
	sub.2d	v1, v1, v4
	adds	x12, x12, #4
	b.ne	LBB6_13
; %bb.14:
	add.2d	v0, v1, v0
	addp.2d	d0, v0
	fmov	x12, d0
	cmp	x8, x11
	b.eq	LBB6_17
LBB6_15:
	sub	x8, x8, x11
	add	x10, x10, x11
	add	x9, x9, x11
LBB6_16:                                ; =>This Inner Loop Header: Depth=1
	ldrb	w11, [x9], #1
	ldrb	w13, [x10], #1
	orr	x11, x11, #0x100
	sub	x11, x11, x13
	cmp	x11, #256
	cinc	x12, x12, ne
	subs	x8, x8, #1
	b.ne	LBB6_16
LBB6_17:
	cmp	x12, #0
	cset	w0, eq
	ldp	d9, d8, [sp], #16               ; 16-byte Folded Reload
	ret
	.loh AdrpLdr	Lloh18, Lloh19
	.loh AdrpAdrp	Lloh16, Lloh18
	.loh AdrpLdr	Lloh16, Lloh17
	.loh AdrpAdrp	Lloh14, Lloh16
	.loh AdrpLdr	Lloh14, Lloh15
	.loh AdrpAdrp	Lloh12, Lloh14
	.loh AdrpLdr	Lloh12, Lloh13
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_9hmac_sha1_new    ; -- Begin function makoto_4hmac_9hmac_sha1_new
	.p2align	2
_makoto_4hmac_9hmac_sha1_new:           ; @makoto_4hmac_9hmac_sha1_new
	.cfi_startproc
; %bb.0:
	mov	x1, x0
	mov	x0, x8
	b	_mk_fn52
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn52
_mk_fn52:                               ; @mk_fn52
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #464
	stp	x26, x25, [sp, #384]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #400]            ; 16-byte Folded Spill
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
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	mov	x19, x0
	add	x20, sp, #96
	ldp	x22, x23, [x1]
	mov	w8, #55471                      ; =0xd8af
	movk	w8, #2311, lsl #16
	adrp	x9, l_constinit.3@PAGE
	add	x9, x9, l_constinit.3@PAGEOFF
	str	w8, [sp, #80]
	ldr	q0, [x9]
	str	q0, [sp, #64]
Lloh20:
	adrp	x21, l_constinit.4@PAGE
Lloh21:
	add	x21, x21, l_constinit.4@PAGEOFF
	cmp	x23, #65
	b.lo	LBB8_6
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	x24, #0                         ; =0x0
	str	wzr, [sp, #180]
	mov	w9, #57840                      ; =0xe1f0
	movk	w9, #50130, lsl #16
	str	w9, [sp, #16]
	ldr	q0, [x21]
	str	q0, [sp]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #192]
	stp	q0, q0, [sp, #224]
	add	x25, sp, #192
	b	LBB8_3
LBB8_2:                                 ;   in Loop: Header=BB8_3 Depth=1
	add	x24, x24, #1
	cmp	x23, x24
	b.eq	LBB8_5
LBB8_3:                                 ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22, x24]
	strb	w10, [x25, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB8_2
; %bb.4:                                ;   in Loop: Header=BB8_3 Depth=1
	mov	x0, sp
	add	x1, sp, #192
	bl	_mk_fn11
	mov	x8, #0                          ; =0x0
	b	LBB8_2
LBB8_5:
	ldr	q0, [sp]
	str	q0, [sp, #96]
	ldr	w8, [sp, #16]
	str	w8, [sp, #112]
	ldp	q0, q1, [sp, #192]
	stur	q0, [sp, #116]
	stur	q1, [x20, #36]
	ldp	q0, q1, [sp, #224]
	stur	q0, [x20, #52]
	stur	q1, [x20, #68]
	str	x23, [sp, #184]
	add	x0, sp, #64
	add	x1, sp, #96
	bl	_mk_fn8
LBB8_6:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #192]
	stp	q0, q0, [sp, #224]
	stp	q0, q0, [sp]
	stp	q0, q0, [sp, #32]
	cmp	x23, #64
	b.ls	LBB8_12
; %bb.7:
	mov	x8, #0                          ; =0x0
	add	x9, sp, #64
	mov	w10, #54                        ; =0x36
	add	x11, sp, #192
	mov	w12, #92                        ; =0x5c
	mov	x13, sp
	b	LBB8_10
LBB8_8:                                 ;   in Loop: Header=BB8_10 Depth=1
	ldrb	w14, [x9, x8]
LBB8_9:                                 ;   in Loop: Header=BB8_10 Depth=1
	eor	w15, w14, w10
	strb	w15, [x11, x8]
	eor	w14, w14, w12
	strb	w14, [x13, x8]
	add	x8, x8, #1
	cmp	x8, #64
	b.eq	LBB8_17
LBB8_10:                                ; =>This Inner Loop Header: Depth=1
	cmp	x8, #19
	b.ls	LBB8_8
; %bb.11:                               ;   in Loop: Header=BB8_10 Depth=1
	mov	w14, #0                         ; =0x0
	b	LBB8_9
LBB8_12:
	mov	x8, #0                          ; =0x0
	mov	w9, #54                         ; =0x36
	add	x10, sp, #192
	mov	w11, #92                        ; =0x5c
	mov	x12, sp
	b	LBB8_15
LBB8_13:                                ;   in Loop: Header=BB8_15 Depth=1
	ldrb	w13, [x22, x8]
LBB8_14:                                ;   in Loop: Header=BB8_15 Depth=1
	eor	w14, w13, w9
	strb	w14, [x10, x8]
	eor	w13, w13, w11
	strb	w13, [x12, x8]
	add	x8, x8, #1
	cmp	x8, #64
	b.eq	LBB8_17
LBB8_15:                                ; =>This Inner Loop Header: Depth=1
	cmp	x8, x23
	b.lo	LBB8_13
; %bb.16:                               ;   in Loop: Header=BB8_15 Depth=1
	mov	w13, #0                         ; =0x0
	b	LBB8_14
LBB8_17:
	mov	x8, #0                          ; =0x0
	mov	x22, #0                         ; =0x0
	mov	w9, #57840                      ; =0xe1f0
	movk	w9, #50130, lsl #16
	stur	w9, [x29, #-80]
	ldr	q0, [x21]
	stur	q0, [x29, #-96]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #96]
	stp	q0, q0, [sp, #128]
	add	x21, sp, #192
	add	x23, sp, #96
	b	LBB8_19
LBB8_18:                                ;   in Loop: Header=BB8_19 Depth=1
	add	x22, x22, #1
	cmp	x22, #64
	b.eq	LBB8_21
LBB8_19:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x21, x22]
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB8_18
; %bb.20:                               ;   in Loop: Header=BB8_19 Depth=1
	sub	x0, x29, #96
	add	x1, sp, #96
	bl	_mk_fn11
	mov	x8, #0                          ; =0x0
	b	LBB8_18
LBB8_21:
	ldur	q0, [x29, #-96]
	stur	q0, [x29, #-192]
	ldur	w8, [x29, #-80]
	stur	w8, [x29, #-176]
	ldp	q2, q1, [sp, #128]
	stur	q1, [x20, #228]
	ldp	q1, q3, [sp, #96]
	stur	q1, [x20, #180]
	stur	q2, [x20, #212]
	stur	q3, [x20, #196]
	ldp	q1, q2, [x29, #-144]
	ldp	q4, q3, [x29, #-176]
	stp	q3, q1, [x19, #32]
	str	q2, [x19, #64]
	ldur	w8, [x29, #-112]
	stp	q0, q4, [x19]
	stp	w8, wzr, [x19, #80]
	mov	w8, #64                         ; =0x40
	str	x8, [x19, #88]
	ldp	q0, q1, [sp]
	ldp	q2, q3, [sp, #32]
	stp	q2, q3, [x19, #128]
	stp	q0, q1, [x19, #96]
	ldp	x29, x30, [sp, #448]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #432]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #416]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #400]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #384]            ; 16-byte Folded Reload
	add	sp, sp, #464
	ret
	.loh AdrpAdd	Lloh20, Lloh21
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_9hmac_sha1_update ; -- Begin function makoto_4hmac_9hmac_sha1_update
	.p2align	2
_makoto_4hmac_9hmac_sha1_update:        ; @makoto_4hmac_9hmac_sha1_update
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #160
	stp	x24, x23, [sp, #96]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #112]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #128]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #144]            ; 16-byte Folded Spill
	add	x29, sp, #144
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
	ldp	x22, x20, [x1]
	ldr	x21, [x0, #88]
	ldr	q2, [x0]
	ldr	w8, [x0, #16]
	str	w8, [sp, #80]
	ldur	q0, [x0, #20]
	ldur	q1, [x0, #36]
	stp	q0, q1, [sp]
	ldur	q0, [x0, #52]
	ldur	q1, [x0, #68]
	str	q0, [sp, #32]
	stp	q1, q2, [sp, #48]
	cbz	x20, LBB9_5
; %bb.1:
	and	x8, x21, #0x3f
	mov	x23, sp
	mov	x24, x20
	b	LBB9_3
LBB9_2:                                 ;   in Loop: Header=BB9_3 Depth=1
	subs	x24, x24, #1
	b.eq	LBB9_5
LBB9_3:                                 ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22], #1
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB9_2
; %bb.4:                                ;   in Loop: Header=BB9_3 Depth=1
	add	x0, sp, #64
	mov	x1, sp
	bl	_mk_fn11
	mov	x8, #0                          ; =0x0
	b	LBB9_2
LBB9_5:
	ldr	q0, [sp, #64]
	str	q0, [x19]
	ldp	q0, q1, [sp]
	stur	q0, [x19, #20]
	stur	q1, [x19, #36]
	ldp	q0, q1, [sp, #32]
	stur	q0, [x19, #52]
	add	x8, x21, x20
	ldr	w9, [sp, #80]
	str	w9, [x19, #16]
	stur	q1, [x19, #68]
	str	x8, [x19, #88]
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #144]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #128]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #112]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #96]             ; 16-byte Folded Reload
	add	sp, sp, #160
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_9hmac_sha1_finalize ; -- Begin function makoto_4hmac_9hmac_sha1_finalize
	.p2align	2
_makoto_4hmac_9hmac_sha1_finalize:      ; @makoto_4hmac_9hmac_sha1_finalize
	.cfi_startproc
; %bb.0:
	mov	x1, x0
	mov	x0, x8
	b	_mk_fn54
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn54
_mk_fn54:                               ; @mk_fn54
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #288
	stp	x28, x27, [sp, #224]            ; 16-byte Folded Spill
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
	.cfi_offset w27, -56
	.cfi_offset w28, -64
	mov	x20, x1
	mov	x19, x0
	add	x0, sp, #32
	bl	_mk_fn8
	mov	x8, #0                          ; =0x0
	mov	x21, #0                         ; =0x0
	ldr	q1, [sp, #32]
	ldr	s0, [sp, #48]
	ushll.8h	v0, v0, #0
	stp	q0, q1, [sp]                    ; 32-byte Folded Spill
	str	wzr, [sp, #116]
	add	x20, x20, #96
	mov	w9, #57840                      ; =0xe1f0
	movk	w9, #50130, lsl #16
	stur	w9, [x29, #-64]
Lloh22:
	adrp	x9, l_constinit.4@PAGE
Lloh23:
	add	x9, x9, l_constinit.4@PAGEOFF
Lloh24:
	ldr	q0, [x9]
	stur	q0, [x29, #-80]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #128]
	stp	q0, q0, [sp, #160]
	add	x22, sp, #128
	b	LBB11_2
LBB11_1:                                ;   in Loop: Header=BB11_2 Depth=1
	add	x21, x21, #1
	cmp	x21, #64
	b.eq	LBB11_4
LBB11_2:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x20, x21]
	strb	w10, [x22, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB11_1
; %bb.3:                                ;   in Loop: Header=BB11_2 Depth=1
	sub	x0, x29, #80
	add	x1, sp, #128
	bl	_mk_fn11
	mov	x8, #0                          ; =0x0
	b	LBB11_1
LBB11_4:
	ldur	q0, [x29, #-80]
	str	q0, [sp, #32]
	ldp	q1, q0, [sp, #160]
	stur	q1, [sp, #84]
	ldp	q2, q1, [sp, #128]
	stur	q1, [sp, #68]
	ldur	w8, [x29, #-64]
	str	w8, [sp, #48]
	stur	q0, [sp, #100]
	stur	q2, [sp, #52]
	stur	q0, [sp, #156]
	ldur	q0, [sp, #88]
	ldur	q1, [sp, #72]
	stp	q1, q0, [sp, #128]
	ldp	q0, q2, [sp]                    ; 32-byte Folded Reload
	stur	q2, [sp, #52]
	uzp1.8b	v0, v0, v0
	str	s0, [sp, #68]
	ldr	q0, [sp, #144]
	ldur	q2, [sp, #156]
	stur	q2, [sp, #100]
	stur	q0, [sp, #88]
	stur	q1, [sp, #72]
	mov	w8, #84                         ; =0x54
	str	x8, [sp, #120]
	add	x0, sp, #128
	add	x1, sp, #32
	bl	_mk_fn8
	ldr	q0, [sp, #128]
	str	q0, [x19]
	ldr	w8, [sp, #144]
	str	w8, [x19, #16]
	ldp	x29, x30, [sp, #272]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #256]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #240]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #224]            ; 16-byte Folded Reload
	add	sp, sp, #288
	ret
	.loh AdrpAddLdr	Lloh22, Lloh23, Lloh24
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_9hmac_sha1_authenticate ; -- Begin function makoto_4hmac_9hmac_sha1_authenticate
	.p2align	2
_makoto_4hmac_9hmac_sha1_authenticate:  ; @makoto_4hmac_9hmac_sha1_authenticate
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #336
	stp	x26, x25, [sp, #256]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #272]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #288]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #304]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #320]            ; 16-byte Folded Spill
	add	x29, sp, #320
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
	mov	x9, x0
	mov	x19, x8
	ldp	x22, x21, [x1]
	mov	x20, sp
	mov	x0, sp
	mov	x1, x9
	bl	_mk_fn52
	ldr	x23, [sp, #88]
	ldr	q0, [sp]
	stur	q0, [x29, #-96]
	ldr	w8, [sp, #16]
	stur	w8, [x29, #-80]
	ldur	q0, [sp, #20]
	ldur	q1, [sp, #36]
	stp	q0, q1, [sp, #160]
	ldur	q0, [sp, #52]
	ldur	q1, [sp, #68]
	stp	q0, q1, [sp, #192]
	cbz	x21, LBB12_5
; %bb.1:
	and	x8, x23, #0x3f
	add	x24, sp, #160
	mov	x25, x21
	b	LBB12_3
LBB12_2:                                ;   in Loop: Header=BB12_3 Depth=1
	subs	x25, x25, #1
	b.eq	LBB12_5
LBB12_3:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x3f
	ldrb	w10, [x22], #1
	strb	w10, [x24, x9]
	add	x8, x8, #1
	cmp	x8, #64
	b.ne	LBB12_2
; %bb.4:                                ;   in Loop: Header=BB12_3 Depth=1
	sub	x0, x29, #96
	add	x1, sp, #160
	bl	_mk_fn11
	mov	x8, #0                          ; =0x0
	b	LBB12_2
LBB12_5:
	add	x8, x23, x21
	ldur	q0, [x29, #-96]
	str	q0, [sp]
	ldur	w9, [x29, #-80]
	str	w9, [sp, #16]
	ldp	q0, q1, [sp, #160]
	stur	q0, [x20, #20]
	stur	q1, [x20, #36]
	ldp	q0, q1, [sp, #192]
	stur	q0, [x20, #52]
	stur	q1, [x20, #68]
	str	x8, [sp, #88]
	mov	x1, sp
	mov	x0, x19
	bl	_mk_fn54
	ldp	x29, x30, [sp, #320]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #304]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #288]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #272]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #256]            ; 16-byte Folded Reload
	add	sp, sp, #336
	ret
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function makoto_4hmac_9hmac_sha1_verify
lCPI13_0:
	.byte	1                               ; 0x1
	.byte	2                               ; 0x2
	.byte	4                               ; 0x4
	.byte	8                               ; 0x8
	.byte	16                              ; 0x10
	.byte	32                              ; 0x20
	.byte	64                              ; 0x40
	.byte	128                             ; 0x80
	.byte	1                               ; 0x1
	.byte	2                               ; 0x2
	.byte	4                               ; 0x4
	.byte	8                               ; 0x8
	.byte	16                              ; 0x10
	.byte	32                              ; 0x20
	.byte	64                              ; 0x40
	.byte	128                             ; 0x80
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_9hmac_sha1_verify
	.p2align	2
_makoto_4hmac_9hmac_sha1_verify:        ; @makoto_4hmac_9hmac_sha1_verify
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #80
	stp	x20, x19, [sp, #48]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #64]             ; 16-byte Folded Spill
	add	x29, sp, #64
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	mov	x8, x0
	ldp	x19, x20, [x1]
	add	x0, sp, #16
	mov	x1, x8
	bl	_mk_fn54
	cmp	x20, #20
	b.ne	LBB13_2
; %bb.1:
	ldr	q0, [sp, #16]
	ldrb	w8, [sp, #32]
	ldrb	w9, [sp, #33]
	ldrb	w10, [sp, #34]
	ldrb	w11, [sp, #35]
	ushll.8h	v1, v0, #0
	ushll2.8h	v0, v0, #0
	ldr	q2, [x19]
	orr.8h	v0, #1, lsl #8
	orr.8h	v1, #1, lsl #8
	movi.8h	v3, #1, lsl #8
	usubw.8h	v1, v1, v2
	usubw2.8h	v0, v0, v2
	cmeq.8h	v0, v0, v3
	cmeq.8h	v1, v1, v3
	uzp1.16b	v0, v1, v0
Lloh25:
	adrp	x12, lCPI13_0@PAGE
Lloh26:
	ldr	q1, [x12, lCPI13_0@PAGEOFF]
	bic.16b	v0, v1, v0
	ext.16b	v1, v0, v0, #8
	zip1.16b	v0, v0, v1
	addv.8h	h0, v0
	fmov	w12, s0
	ldrb	w13, [x19, #16]
	orr	x8, x8, #0x100
	sub	x8, x8, x13
	ldrb	w13, [x19, #17]
	orr	x9, x9, #0x100
	sub	x9, x9, x13
	cmp	x9, #256
	cset	w9, ne
	ldrb	w13, [x19, #18]
	orr	x10, x10, #0x100
	sub	x10, x10, x13
	fmov	s0, w12
	cnt.8b	v0, v0
	addv.8b	b0, v0
	fmov	w12, s0
	cmp	x8, #256
	cinc	x8, x12, ne
	cmp	x10, #256
	cinc	x9, x9, ne
	ldrb	w10, [x19, #19]
	orr	x11, x11, #0x100
	sub	x10, x11, x10
	cmp	x10, #256
	cset	w10, ne
	add	x8, x8, x9
	orr	x8, x8, x10
	cmp	x8, #0
	cset	w0, eq
	ldp	x29, x30, [sp, #64]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #48]             ; 16-byte Folded Reload
	add	sp, sp, #80
	ret
LBB13_2:
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #64]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #48]             ; 16-byte Folded Reload
	add	sp, sp, #80
	ret
	.loh AdrpLdr	Lloh25, Lloh26
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_11hmac_sha512_new ; -- Begin function makoto_4hmac_11hmac_sha512_new
	.p2align	2
_makoto_4hmac_11hmac_sha512_new:        ; @makoto_4hmac_11hmac_sha512_new
	.cfi_startproc
; %bb.0:
	mov	x1, x0
	mov	x0, x8
	b	_mk_fn59
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal8,8byte_literals
	.p2align	3, 0x0                          ; -- Begin function mk_fn59
lCPI15_0:
	.long	1                               ; 0x1
	.long	0                               ; 0x0
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0
lCPI15_1:
	.quad	128                             ; 0x80
	.quad	0                               ; 0x0
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn59:                               ; @mk_fn59
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-96]!           ; 16-byte Folded Spill
	stp	x26, x25, [sp, #16]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #32]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #48]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #64]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	sub	sp, sp, #928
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
	mov	x19, x0
	ldp	x22, x23, [x1]
Lloh27:
	adrp	x8, l_constinit.6@PAGE
Lloh28:
	add	x8, x8, l_constinit.6@PAGEOFF
	ldp	q0, q1, [x8]
	stp	q0, q1, [sp, #416]
	ldp	q0, q1, [x8, #32]
	stp	q0, q1, [sp, #448]
	adrp	x20, lCPI15_0@PAGE
Lloh29:
	adrp	x21, l_constinit.8@PAGE
Lloh30:
	add	x21, x21, l_constinit.8@PAGEOFF
	cmp	x23, #129
	b.lo	LBB15_6
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	x25, #0                         ; =0x0
	ldr	d0, [x20, lCPI15_0@PAGEOFF]
	add	x24, sp, #200
	str	d0, [sp, #200]
	ldp	q0, q1, [x21]
	stur	q0, [x24, #8]
	stur	q1, [x24, #24]
	ldp	q0, q1, [x21, #32]
	stur	q0, [x24, #40]
	stur	q1, [x24, #56]
	movi.2d	v0, #0000000000000000
	stur	q0, [x24, #72]
	stur	q0, [x24, #88]
	stur	q0, [x24, #104]
	stur	q0, [x24, #120]
	stur	q0, [x24, #136]
	stur	q0, [x24, #152]
	stur	q0, [x24, #168]
	stur	q0, [x24, #184]
	stp	xzr, xzr, [sp, #400]
	ldur	q0, [x24, #8]
	ldur	q1, [x24, #24]
	stp	q0, q1, [sp, #608]
	ldur	q0, [x24, #40]
	ldur	q1, [x24, #56]
	stp	q0, q1, [sp, #640]
	ldur	q0, [x24, #136]
	ldur	q1, [x24, #152]
	stp	q0, q1, [x29, #-144]
	ldur	q0, [x24, #168]
	ldur	q1, [x24, #184]
	stp	q0, q1, [x29, #-112]
	ldur	q0, [x24, #72]
	ldur	q1, [x24, #88]
	stp	q0, q1, [x29, #-208]
	ldur	q0, [x24, #104]
	ldur	q1, [x24, #120]
	sub	x26, x29, #208
	stp	q0, q1, [x29, #-176]
	b	LBB15_3
LBB15_2:                                ;   in Loop: Header=BB15_3 Depth=1
	add	x25, x25, #1
	cmp	x23, x25
	b.eq	LBB15_5
LBB15_3:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x7f
	ldrb	w10, [x22, x25]
	strb	w10, [x26, x9]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB15_2
; %bb.4:                                ;   in Loop: Header=BB15_3 Depth=1
	add	x0, sp, #608
	sub	x1, x29, #208
	bl	_mk_fn36
	mov	x8, #0                          ; =0x0
	b	LBB15_2
LBB15_5:
	ldp	q0, q1, [sp, #608]
	stur	q0, [x24, #8]
	stur	q1, [x24, #24]
	ldp	q0, q1, [sp, #640]
	stur	q0, [x24, #40]
	stur	q1, [x24, #56]
	ldp	q0, q1, [x29, #-144]
	stur	q0, [x24, #136]
	stur	q1, [x24, #152]
	ldp	q0, q1, [x29, #-112]
	stur	q0, [x24, #168]
	stur	q1, [x24, #184]
	ldp	q0, q1, [x29, #-208]
	stur	q0, [x24, #72]
	stur	q1, [x24, #88]
	ldp	q0, q1, [x29, #-176]
	stur	q0, [x24, #104]
	stur	q1, [x24, #120]
	str	x23, [sp, #400]
	add	x0, sp, #416
	add	x1, sp, #200
	bl	_mk_fn33
LBB15_6:
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #608]
	stp	q0, q0, [sp, #640]
	stp	q0, q0, [sp, #672]
	stp	q0, q0, [sp, #704]
	stp	q0, q0, [sp, #480]
	stp	q0, q0, [sp, #512]
	stp	q0, q0, [sp, #544]
	stp	q0, q0, [sp, #576]
	cmp	x23, #128
	b.ls	LBB15_12
; %bb.7:
	mov	x8, #0                          ; =0x0
	add	x9, sp, #416
	mov	w10, #54                        ; =0x36
	add	x11, sp, #608
	mov	w12, #92                        ; =0x5c
	add	x13, sp, #480
	b	LBB15_10
LBB15_8:                                ;   in Loop: Header=BB15_10 Depth=1
	ldrb	w14, [x9, x8]
LBB15_9:                                ;   in Loop: Header=BB15_10 Depth=1
	eor	w15, w14, w10
	strb	w15, [x11, x8]
	eor	w14, w14, w12
	strb	w14, [x13, x8]
	add	x8, x8, #1
	cmp	x8, #128
	b.eq	LBB15_17
LBB15_10:                               ; =>This Inner Loop Header: Depth=1
	cmp	x8, #63
	b.ls	LBB15_8
; %bb.11:                               ;   in Loop: Header=BB15_10 Depth=1
	mov	w14, #0                         ; =0x0
	b	LBB15_9
LBB15_12:
	mov	x8, #0                          ; =0x0
	mov	w9, #54                         ; =0x36
	add	x10, sp, #608
	mov	w11, #92                        ; =0x5c
	add	x12, sp, #480
	b	LBB15_15
LBB15_13:                               ;   in Loop: Header=BB15_15 Depth=1
	ldrb	w13, [x22, x8]
LBB15_14:                               ;   in Loop: Header=BB15_15 Depth=1
	eor	w14, w13, w9
	strb	w14, [x10, x8]
	eor	w13, w13, w11
	strb	w13, [x12, x8]
	add	x8, x8, #1
	cmp	x8, #128
	b.eq	LBB15_17
LBB15_15:                               ; =>This Inner Loop Header: Depth=1
	cmp	x8, x23
	b.lo	LBB15_13
; %bb.16:                               ;   in Loop: Header=BB15_15 Depth=1
	mov	w13, #0                         ; =0x0
	b	LBB15_14
LBB15_17:
	mov	x8, #0                          ; =0x0
	mov	x22, #0                         ; =0x0
	ldp	q0, q1, [x21]
	stp	q0, q1, [sp, #128]
	ldp	q2, q3, [x21, #32]
	stp	q2, q3, [sp, #160]
	stp	q0, q1, [sp, #736]
	stp	q2, q3, [sp, #768]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [x29, #-208]
	stp	q0, q0, [x29, #-176]
	stp	q0, q0, [x29, #-144]
	add	x21, sp, #608
	sub	x23, x29, #208
	stp	q0, q0, [x29, #-112]
	b	LBB15_19
LBB15_18:                               ;   in Loop: Header=BB15_19 Depth=1
	add	x22, x22, #1
	cmp	x22, #128
	b.eq	LBB15_21
LBB15_19:                               ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x7f
	ldrb	w10, [x21, x22]
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB15_18
; %bb.20:                               ;   in Loop: Header=BB15_19 Depth=1
	add	x0, sp, #736
	sub	x1, x29, #208
	bl	_mk_fn36
	mov	x8, #0                          ; =0x0
	b	LBB15_18
LBB15_21:
	ldp	q0, q1, [sp, #736]
	stp	q0, q1, [sp, #128]
	ldp	q0, q1, [sp, #768]
	stp	q0, q1, [sp, #160]
	ldp	q0, q1, [x29, #-208]
	ldp	q2, q3, [x29, #-176]
	ldp	q4, q5, [x29, #-144]
	ldp	q6, q7, [x29, #-112]
	ldp	q16, q17, [sp, #480]
	ldp	q18, q19, [sp, #512]
	stp	q18, q19, [sp, #32]
	stp	q16, q17, [sp]
	ldp	q16, q17, [sp, #544]
	ldp	q18, q19, [sp, #576]
	stp	q18, q19, [sp, #96]
	stp	q16, q17, [sp, #64]
	ldr	d16, [x20, lCPI15_0@PAGEOFF]
	str	d16, [x19]
	ldp	q16, q17, [sp, #128]
	ldp	q18, q19, [sp, #160]
	stur	q19, [x19, #56]
	stur	q18, [x19, #40]
	stur	q17, [x19, #24]
	stur	q16, [x19, #8]
	stur	q0, [x19, #72]
	stur	q1, [x19, #88]
	stur	q2, [x19, #104]
	stur	q3, [x19, #120]
	stur	q4, [x19, #136]
	stur	q5, [x19, #152]
	stur	q6, [x19, #168]
	stur	q7, [x19, #184]
Lloh31:
	adrp	x8, lCPI15_1@PAGE
Lloh32:
	ldr	q0, [x8, lCPI15_1@PAGEOFF]
	stur	q0, [x19, #200]
	add	x8, x19, #216
	ldp	q0, q1, [sp]
	ldp	q2, q3, [sp, #32]
	stur	q2, [x19, #248]
	stur	q1, [x19, #232]
	stur	q0, [x19, #216]
	ldp	q0, q1, [sp, #64]
	ldp	q2, q4, [sp, #96]
	stp	q2, q4, [x8, #96]
	stp	q0, q1, [x8, #64]
	str	q3, [x8, #48]
	add	sp, sp, #928
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #48]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #32]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #96             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh29, Lloh30
	.loh AdrpAdd	Lloh27, Lloh28
	.loh AdrpLdr	Lloh31, Lloh32
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_11hmac_sha512_update ; -- Begin function makoto_4hmac_11hmac_sha512_update
	.p2align	2
_makoto_4hmac_11hmac_sha512_update:     ; @makoto_4hmac_11hmac_sha512_update
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #272
	stp	x28, x27, [sp, #192]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #208]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #224]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #240]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #256]            ; 16-byte Folded Spill
	add	x29, sp, #256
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
	mov	x19, x0
	ldp	x21, x20, [x1]
	ldur	q0, [x0, #8]
	ldur	q1, [x0, #24]
	stp	q0, q1, [sp]
	ldur	q0, [x0, #40]
	ldur	q1, [x0, #56]
	stp	q0, q1, [sp, #32]
	ldur	q0, [x0, #136]
	ldur	q1, [x0, #152]
	stp	q0, q1, [sp, #128]
	ldur	q0, [x0, #168]
	ldur	q1, [x0, #184]
	stp	q0, q1, [sp, #160]
	ldur	q0, [x0, #72]
	ldur	q1, [x0, #88]
	stp	q0, q1, [sp, #64]
	ldur	q0, [x0, #104]
	ldur	q1, [x0, #120]
	stp	q0, q1, [sp, #96]
	ldr	x22, [x0, #200]
	cbz	x20, LBB16_5
; %bb.1:
	and	x8, x22, #0x7f
	add	x23, sp, #64
	mov	x24, x20
	b	LBB16_3
LBB16_2:                                ;   in Loop: Header=BB16_3 Depth=1
	subs	x24, x24, #1
	b.eq	LBB16_5
LBB16_3:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x7f
	ldrb	w10, [x21], #1
	strb	w10, [x23, x9]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB16_2
; %bb.4:                                ;   in Loop: Header=BB16_3 Depth=1
	mov	x0, sp
	add	x1, sp, #64
	bl	_mk_fn36
	mov	x8, #0                          ; =0x0
	b	LBB16_2
LBB16_5:
	ldp	q0, q1, [sp]
	stur	q0, [x19, #8]
	stur	q1, [x19, #24]
	ldp	q0, q1, [sp, #32]
	stur	q0, [x19, #40]
	stur	q1, [x19, #56]
	ldp	q0, q1, [sp, #128]
	stur	q0, [x19, #136]
	stur	q1, [x19, #152]
	ldp	q0, q1, [sp, #160]
	stur	q0, [x19, #168]
	stur	q1, [x19, #184]
	ldp	q0, q1, [sp, #64]
	stur	q0, [x19, #72]
	stur	q1, [x19, #88]
	ldp	q0, q1, [sp, #96]
	stur	q0, [x19, #104]
	stur	q1, [x19, #120]
	adds	x8, x22, x20
	b.lo	LBB16_7
; %bb.6:
	ldr	x9, [x19, #208]
	add	x9, x9, #1
	str	x9, [x19, #208]
LBB16_7:
	str	x8, [x19, #200]
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #256]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #240]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #224]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #208]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #192]            ; 16-byte Folded Reload
	add	sp, sp, #272
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_11hmac_sha512_finalize ; -- Begin function makoto_4hmac_11hmac_sha512_finalize
	.p2align	2
_makoto_4hmac_11hmac_sha512_finalize:   ; @makoto_4hmac_11hmac_sha512_finalize
	.cfi_startproc
; %bb.0:
	mov	x1, x0
	mov	x0, x8
	b	_mk_fn61
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal8,8byte_literals
	.p2align	3, 0x0                          ; -- Begin function mk_fn61
lCPI18_0:
	.long	1                               ; 0x1
	.long	0                               ; 0x0
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn61:                               ; @mk_fn61
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-80]!           ; 16-byte Folded Spill
	stp	x24, x23, [sp, #16]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #32]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #48]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #64]             ; 16-byte Folded Spill
	add	x29, sp, #64
	sub	sp, sp, #480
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
	mov	x20, x1
	mov	x19, x0
	sub	x21, x29, #256
	add	x22, sp, #8
	add	x0, sp, #224
	bl	_mk_fn33
	mov	x8, #0                          ; =0x0
	mov	x23, #0                         ; =0x0
Lloh33:
	adrp	x9, lCPI18_0@PAGE
Lloh34:
	ldr	d0, [x9, lCPI18_0@PAGEOFF]
	str	d0, [sp, #8]
Lloh35:
	adrp	x9, l_constinit.8@PAGE
Lloh36:
	add	x9, x9, l_constinit.8@PAGEOFF
	ldp	q0, q3, [x9]
	ldp	q1, q2, [x9, #32]
	stp	q3, q1, [sp, #32]
	stur	q0, [sp, #16]
	movi.2d	v1, #0000000000000000
	stp	q2, q1, [sp, #64]
	stp	q1, q1, [sp, #96]
	stur	q1, [sp, #128]
	stur	q1, [x22, #136]
	stur	q1, [x22, #152]
	stur	q1, [x22, #168]
	stur	q1, [x22, #184]
	stp	xzr, xzr, [sp, #208]
	add	x20, x20, #216
	ldur	q1, [sp, #32]
	stp	q0, q1, [x21]
	ldp	q0, q1, [sp, #48]
	stp	q0, q1, [x21, #32]
	ldur	q0, [x22, #136]
	ldur	q1, [x22, #152]
	stp	q0, q1, [x21, #128]
	ldur	q0, [x22, #168]
	ldur	q1, [x22, #184]
	stp	q0, q1, [x21, #160]
	ldp	q0, q1, [sp, #80]
	stp	q0, q1, [x21, #64]
	ldp	q0, q1, [sp, #112]
	sub	x24, x29, #192
	stp	q0, q1, [x21, #96]
	b	LBB18_2
LBB18_1:                                ;   in Loop: Header=BB18_2 Depth=1
	add	x23, x23, #1
	cmp	x23, #128
	b.eq	LBB18_4
LBB18_2:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x7f
	ldrb	w10, [x20, x23]
	strb	w10, [x24, x9]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB18_1
; %bb.3:                                ;   in Loop: Header=BB18_2 Depth=1
	sub	x0, x29, #256
	sub	x1, x29, #192
	bl	_mk_fn36
	mov	x8, #0                          ; =0x0
	b	LBB18_1
LBB18_4:
	mov	x8, #0                          ; =0x0
	mov	x20, #0                         ; =0x0
	ldp	q0, q1, [x21]
	stur	q0, [x22, #8]
	stur	q1, [x22, #24]
	ldp	q0, q1, [x21, #32]
	stur	q0, [x22, #40]
	stur	q1, [x22, #56]
	ldp	q0, q1, [x21, #128]
	stur	q0, [x22, #136]
	stur	q1, [x22, #152]
	ldp	q0, q1, [x21, #160]
	stur	q0, [x22, #168]
	stur	q1, [x22, #184]
	ldp	q0, q1, [x21, #64]
	stur	q0, [x22, #72]
	stur	q1, [x22, #88]
	ldp	q0, q1, [x21, #96]
	stur	q0, [x22, #104]
	stur	q1, [x22, #120]
	ldur	q0, [x22, #8]
	ldur	q1, [x22, #24]
	stp	q0, q1, [x21]
	ldur	q0, [x22, #40]
	ldur	q1, [x22, #56]
	stp	q0, q1, [x21, #32]
	ldur	q0, [x22, #136]
	ldur	q1, [x22, #152]
	stp	q0, q1, [x21, #128]
	ldur	q0, [x22, #168]
	ldur	q1, [x22, #184]
	stp	q0, q1, [x21, #160]
	ldur	q0, [x22, #72]
	ldur	q1, [x22, #88]
	stp	q0, q1, [x21, #64]
	ldur	q0, [x22, #104]
	ldur	q1, [x22, #120]
	add	x23, sp, #224
	sub	x24, x29, #192
	stp	q0, q1, [x21, #96]
	b	LBB18_6
LBB18_5:                                ;   in Loop: Header=BB18_6 Depth=1
	add	x20, x20, #1
	cmp	x20, #64
	b.eq	LBB18_8
LBB18_6:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x7f
	ldrb	w10, [x23, x20]
	strb	w10, [x24, x9]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB18_5
; %bb.7:                                ;   in Loop: Header=BB18_6 Depth=1
	sub	x0, x29, #256
	sub	x1, x29, #192
	bl	_mk_fn36
	mov	x8, #0                          ; =0x0
	b	LBB18_5
LBB18_8:
	ldp	q0, q1, [x21]
	stur	q0, [x22, #8]
	stur	q1, [x22, #24]
	ldp	q0, q1, [x21, #32]
	stur	q0, [x22, #40]
	stur	q1, [x22, #56]
	ldp	q0, q1, [x21, #128]
	stur	q0, [x22, #136]
	stur	q1, [x22, #152]
	ldp	q0, q1, [x21, #160]
	stur	q0, [x22, #168]
	stur	q1, [x22, #184]
	ldp	q0, q1, [x21, #64]
	stur	q0, [x22, #72]
	stur	q1, [x22, #88]
	ldp	q0, q1, [x21, #96]
	stur	q0, [x22, #104]
	stur	q1, [x22, #120]
	mov	w8, #192                        ; =0xc0
	str	x8, [sp, #208]
	sub	x0, x29, #192
	add	x1, sp, #8
	bl	_mk_fn33
	ldp	q0, q1, [x21, #64]
	stp	q0, q1, [x19]
	ldp	q0, q1, [x21, #96]
	stp	q0, q1, [x19, #32]
	add	sp, sp, #480
	ldp	x29, x30, [sp, #64]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #48]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #32]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #80             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh35, Lloh36
	.loh AdrpAdrp	Lloh33, Lloh35
	.loh AdrpLdr	Lloh33, Lloh34
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_11hmac_sha512_authenticate ; -- Begin function makoto_4hmac_11hmac_sha512_authenticate
	.p2align	2
_makoto_4hmac_11hmac_sha512_authenticate: ; @makoto_4hmac_11hmac_sha512_authenticate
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
	mov	x9, x0
	mov	x19, x8
	add	x21, sp, #352
	add	x20, sp, #8
	ldp	x23, x22, [x1]
	add	x0, sp, #8
	mov	x1, x9
	bl	_mk_fn59
	ldp	q0, q1, [sp, #16]
	stp	q0, q1, [x21]
	ldp	q0, q1, [sp, #48]
	stp	q0, q1, [x21, #32]
	ldur	q0, [x20, #136]
	ldur	q1, [x20, #152]
	stp	q0, q1, [x21, #128]
	ldur	q0, [x20, #168]
	ldur	q1, [x20, #184]
	stp	q0, q1, [x21, #160]
	ldp	q0, q1, [sp, #80]
	stp	q0, q1, [x21, #64]
	ldp	q0, q1, [sp, #112]
	stp	q0, q1, [x21, #96]
	ldr	x24, [sp, #208]
	cbz	x22, LBB19_5
; %bb.1:
	and	x8, x24, #0x7f
	sub	x25, x29, #208
	mov	x26, x22
	b	LBB19_3
LBB19_2:                                ;   in Loop: Header=BB19_3 Depth=1
	subs	x26, x26, #1
	b.eq	LBB19_5
LBB19_3:                                ; =>This Inner Loop Header: Depth=1
	and	x9, x8, #0x7f
	ldrb	w10, [x23], #1
	strb	w10, [x25, x9]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB19_2
; %bb.4:                                ;   in Loop: Header=BB19_3 Depth=1
	add	x0, sp, #352
	sub	x1, x29, #208
	bl	_mk_fn36
	mov	x8, #0                          ; =0x0
	b	LBB19_2
LBB19_5:
	ldp	q0, q1, [x21]
	stur	q0, [x20, #8]
	stur	q1, [x20, #24]
	ldp	q0, q1, [x21, #32]
	stur	q0, [x20, #40]
	stur	q1, [x20, #56]
	ldp	q0, q1, [x21, #128]
	stur	q0, [x20, #136]
	stur	q1, [x20, #152]
	ldp	q0, q1, [x21, #160]
	stur	q0, [x20, #168]
	stur	q1, [x20, #184]
	ldp	q0, q1, [x21, #64]
	stur	q0, [x20, #72]
	stur	q1, [x20, #88]
	ldp	q0, q1, [x21, #96]
	stur	q0, [x20, #104]
	stur	q1, [x20, #120]
	adds	x8, x24, x22
	b.lo	LBB19_7
; %bb.6:
	ldr	x9, [sp, #216]
	add	x9, x9, #1
	str	x9, [sp, #216]
LBB19_7:
	str	x8, [sp, #208]
	add	x1, sp, #8
	mov	x0, x19
	bl	_mk_fn61
	add	sp, sp, #544
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #48]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #32]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #96             ; 16-byte Folded Reload
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_4hmac_11hmac_sha512_verify ; -- Begin function makoto_4hmac_11hmac_sha512_verify
	.p2align	2
_makoto_4hmac_11hmac_sha512_verify:     ; @makoto_4hmac_11hmac_sha512_verify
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
	mov	x8, x0
	ldp	x19, x20, [x1]
	mov	x0, sp
	mov	x1, x8
	bl	_mk_fn61
	cmp	x20, #64
	b.ne	LBB20_2
; %bb.1:
	ldp	q0, q18, [sp]
	ushll2.8h	v1, v0, #0
	ushll.4s	v2, v1, #0
	ushll.2d	v3, v2, #0
	ushll.8h	v0, v0, #0
	ushll.4s	v4, v0, #0
	ushll.2d	v5, v4, #0
	ushll2.4s	v1, v1, #0
	ushll.2d	v6, v1, #0
	ushll2.4s	v0, v0, #0
	ushll.2d	v7, v0, #0
	ushll2.2d	v2, v2, #0
	ushll2.2d	v4, v4, #0
	ushll2.2d	v1, v1, #0
	ushll2.2d	v16, v0, #0
	mov	w8, #256                        ; =0x100
	dup.2d	v0, x8
	orr.16b	v16, v16, v0
	orr.16b	v1, v1, v0
	orr.16b	v4, v4, v0
	orr.16b	v2, v2, v0
	orr.16b	v7, v7, v0
	orr.16b	v6, v6, v0
	orr.16b	v5, v5, v0
	orr.16b	v3, v3, v0
	ldp	q19, q17, [x19]
	ushll.8h	v20, v19, #0
	ushll2.4s	v21, v20, #0
	ushll2.8h	v19, v19, #0
	ushll2.4s	v22, v19, #0
	ushll.4s	v20, v20, #0
	ushll.4s	v19, v19, #0
	usubw.2d	v23, v3, v19
	usubw.2d	v24, v5, v20
	usubw.2d	v3, v6, v22
	usubw.2d	v25, v7, v21
	usubw2.2d	v2, v2, v19
	usubw2.2d	v4, v4, v20
	usubw2.2d	v1, v1, v22
	usubw2.2d	v5, v16, v21
	cmeq.2d	v5, v5, v0
	mov	w8, #1                          ; =0x1
	dup.2d	v19, x8
	bic.16b	v16, v19, v5
	cmeq.2d	v1, v1, v0
	bic.16b	v7, v19, v1
	cmeq.2d	v1, v4, v0
	bic.16b	v6, v19, v1
	cmeq.2d	v1, v2, v0
	bic.16b	v5, v19, v1
	cmeq.2d	v1, v25, v0
	bic.16b	v4, v19, v1
	cmeq.2d	v1, v3, v0
	bic.16b	v3, v19, v1
	cmeq.2d	v1, v24, v0
	bic.16b	v2, v19, v1
	cmeq.2d	v1, v23, v0
	bic.16b	v1, v19, v1
	ushll2.8h	v19, v18, #0
	ushll.4s	v20, v19, #0
	ushll.2d	v21, v20, #0
	ushll.8h	v18, v18, #0
	ushll.4s	v22, v18, #0
	ushll.2d	v23, v22, #0
	ushll2.4s	v19, v19, #0
	ushll.2d	v24, v19, #0
	ushll2.4s	v18, v18, #0
	ushll.2d	v25, v18, #0
	ushll2.2d	v20, v20, #0
	ushll2.2d	v22, v22, #0
	ushll2.2d	v19, v19, #0
	ushll2.2d	v18, v18, #0
	orr.16b	v18, v18, v0
	orr.16b	v19, v19, v0
	orr.16b	v22, v22, v0
	orr.16b	v20, v20, v0
	orr.16b	v25, v25, v0
	orr.16b	v24, v24, v0
	orr.16b	v23, v23, v0
	orr.16b	v21, v21, v0
	ushll.8h	v26, v17, #0
	ushll2.4s	v27, v26, #0
	ushll2.8h	v17, v17, #0
	ushll2.4s	v28, v17, #0
	ushll.4s	v26, v26, #0
	ushll.4s	v17, v17, #0
	usubw.2d	v21, v21, v17
	usubw.2d	v23, v23, v26
	usubw.2d	v24, v24, v28
	usubw.2d	v25, v25, v27
	usubw2.2d	v17, v20, v17
	usubw2.2d	v20, v22, v26
	usubw2.2d	v19, v19, v28
	usubw2.2d	v18, v18, v27
	cmeq.2d	v18, v18, v0
	mvn.16b	v18, v18
	cmeq.2d	v19, v19, v0
	mvn.16b	v19, v19
	cmeq.2d	v20, v20, v0
	mvn.16b	v20, v20
	cmeq.2d	v17, v17, v0
	mvn.16b	v17, v17
	cmeq.2d	v22, v25, v0
	mvn.16b	v22, v22
	cmeq.2d	v24, v24, v0
	mvn.16b	v24, v24
	cmeq.2d	v23, v23, v0
	mvn.16b	v23, v23
	cmeq.2d	v21, v21, v0
	mvn.16b	v21, v21
	sub.2d	v1, v1, v21
	sub.2d	v2, v2, v23
	sub.2d	v3, v3, v24
	sub.2d	v4, v4, v22
	sub.2d	v5, v5, v17
	sub.2d	v6, v6, v20
	sub.2d	v7, v7, v19
	sub.2d	v16, v16, v18
	ldp	q17, q18, [sp, #32]
	ushll.8h	v19, v17, #0
	ushll2.4s	v20, v19, #0
	ushll2.2d	v21, v20, #0
	ushll2.8h	v17, v17, #0
	ushll2.4s	v22, v17, #0
	ushll2.2d	v23, v22, #0
	ushll.4s	v19, v19, #0
	ushll2.2d	v24, v19, #0
	ushll.4s	v25, v17, #0
	ushll.2d	v17, v20, #0
	ushll.2d	v20, v22, #0
	orr.16b	v20, v20, v0
	orr.16b	v22, v17, v0
	orr.16b	v23, v23, v0
	orr.16b	v21, v21, v0
	ldp	q26, q17, [x19, #32]
	ushll2.8h	v27, v26, #0
	ushll.8h	v26, v26, #0
	ushll2.4s	v28, v26, #0
	usubw2.2d	v21, v21, v28
	usubw.2d	v22, v22, v28
	ushll2.4s	v28, v27, #0
	usubw2.2d	v23, v23, v28
	usubw.2d	v20, v20, v28
	ushll2.2d	v28, v25, #0
	ushll.2d	v19, v19, #0
	ushll.2d	v25, v25, #0
	orr.16b	v25, v25, v0
	orr.16b	v19, v19, v0
	orr.16b	v28, v28, v0
	orr.16b	v24, v24, v0
	ushll.4s	v27, v27, #0
	ushll.4s	v26, v26, #0
	usubw2.2d	v24, v24, v26
	usubw2.2d	v28, v28, v27
	usubw.2d	v19, v19, v26
	usubw.2d	v25, v25, v27
	cmeq.2d	v25, v25, v0
	mvn.16b	v25, v25
	cmeq.2d	v19, v19, v0
	mvn.16b	v19, v19
	cmeq.2d	v20, v20, v0
	mvn.16b	v20, v20
	cmeq.2d	v22, v22, v0
	mvn.16b	v22, v22
	cmeq.2d	v26, v28, v0
	mvn.16b	v26, v26
	cmeq.2d	v24, v24, v0
	mvn.16b	v24, v24
	cmeq.2d	v23, v23, v0
	mvn.16b	v23, v23
	cmeq.2d	v21, v21, v0
	mvn.16b	v21, v21
	sub.2d	v16, v16, v21
	sub.2d	v7, v7, v23
	sub.2d	v6, v6, v24
	sub.2d	v5, v5, v26
	sub.2d	v4, v4, v22
	sub.2d	v3, v3, v20
	sub.2d	v2, v2, v19
	sub.2d	v1, v1, v25
	ushll2.8h	v19, v18, #0
	ushll.4s	v20, v19, #0
	ushll.2d	v21, v20, #0
	ushll.8h	v18, v18, #0
	ushll.4s	v22, v18, #0
	ushll.2d	v23, v22, #0
	ushll2.4s	v19, v19, #0
	ushll.2d	v24, v19, #0
	ushll2.4s	v18, v18, #0
	ushll.2d	v25, v18, #0
	ushll2.2d	v20, v20, #0
	ushll2.2d	v22, v22, #0
	ushll2.2d	v19, v19, #0
	ushll2.2d	v18, v18, #0
	orr.16b	v18, v18, v0
	orr.16b	v19, v19, v0
	orr.16b	v22, v22, v0
	orr.16b	v20, v20, v0
	orr.16b	v25, v25, v0
	orr.16b	v24, v24, v0
	orr.16b	v23, v23, v0
	orr.16b	v21, v21, v0
	ushll.8h	v26, v17, #0
	ushll2.4s	v27, v26, #0
	ushll2.8h	v17, v17, #0
	ushll2.4s	v28, v17, #0
	ushll.4s	v26, v26, #0
	ushll.4s	v17, v17, #0
	usubw.2d	v21, v21, v17
	usubw.2d	v23, v23, v26
	usubw.2d	v24, v24, v28
	usubw.2d	v25, v25, v27
	usubw2.2d	v17, v20, v17
	usubw2.2d	v20, v22, v26
	usubw2.2d	v19, v19, v28
	usubw2.2d	v18, v18, v27
	cmeq.2d	v18, v18, v0
	mvn.16b	v18, v18
	cmeq.2d	v19, v19, v0
	mvn.16b	v19, v19
	cmeq.2d	v20, v20, v0
	mvn.16b	v20, v20
	cmeq.2d	v17, v17, v0
	mvn.16b	v17, v17
	cmeq.2d	v22, v25, v0
	mvn.16b	v22, v22
	cmeq.2d	v24, v24, v0
	mvn.16b	v24, v24
	cmeq.2d	v23, v23, v0
	mvn.16b	v23, v23
	cmeq.2d	v0, v21, v0
	mvn.16b	v0, v0
	sub.2d	v0, v1, v0
	sub.2d	v1, v2, v23
	sub.2d	v2, v3, v24
	sub.2d	v3, v4, v22
	sub.2d	v4, v5, v17
	sub.2d	v5, v6, v20
	sub.2d	v6, v7, v19
	sub.2d	v7, v16, v18
	add.2d	v6, v7, v6
	add.2d	v4, v5, v4
	add.2d	v4, v4, v6
	add.2d	v2, v3, v2
	add.2d	v0, v1, v0
	add.2d	v0, v0, v2
	add.2d	v0, v0, v4
	addp.2d	d0, v0
	fmov	x8, d0
	cmp	x8, #0
	cset	w0, eq
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB20_2:
	mov	w0, #0                          ; =0x0
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function mk_fn19
lCPI21_0:
	.long	1116352408                      ; 0x428a2f98
	.long	1899447441                      ; 0x71374491
	.long	3049323471                      ; 0xb5c0fbcf
	.long	3921009573                      ; 0xe9b5dba5
lCPI21_1:
	.long	961987163                       ; 0x3956c25b
	.long	1508970993                      ; 0x59f111f1
	.long	2453635748                      ; 0x923f82a4
	.long	2870763221                      ; 0xab1c5ed5
lCPI21_2:
	.long	3624381080                      ; 0xd807aa98
	.long	310598401                       ; 0x12835b01
	.long	607225278                       ; 0x243185be
	.long	1426881987                      ; 0x550c7dc3
lCPI21_3:
	.long	1925078388                      ; 0x72be5d74
	.long	2162078206                      ; 0x80deb1fe
	.long	2614888103                      ; 0x9bdc06a7
	.long	3248222580                      ; 0xc19bf174
lCPI21_4:
	.long	3835390401                      ; 0xe49b69c1
	.long	4022224774                      ; 0xefbe4786
	.long	264347078                       ; 0xfc19dc6
	.long	604807628                       ; 0x240ca1cc
lCPI21_5:
	.long	770255983                       ; 0x2de92c6f
	.long	1249150122                      ; 0x4a7484aa
	.long	1555081692                      ; 0x5cb0a9dc
	.long	1996064986                      ; 0x76f988da
lCPI21_6:
	.long	2554220882                      ; 0x983e5152
	.long	2821834349                      ; 0xa831c66d
	.long	2952996808                      ; 0xb00327c8
	.long	3210313671                      ; 0xbf597fc7
lCPI21_7:
	.long	3336571891                      ; 0xc6e00bf3
	.long	3584528711                      ; 0xd5a79147
	.long	113926993                       ; 0x6ca6351
	.long	338241895                       ; 0x14292967
lCPI21_8:
	.long	666307205                       ; 0x27b70a85
	.long	773529912                       ; 0x2e1b2138
	.long	1294757372                      ; 0x4d2c6dfc
	.long	1396182291                      ; 0x53380d13
lCPI21_9:
	.long	1695183700                      ; 0x650a7354
	.long	1986661051                      ; 0x766a0abb
	.long	2177026350                      ; 0x81c2c92e
	.long	2456956037                      ; 0x92722c85
lCPI21_10:
	.long	2730485921                      ; 0xa2bfe8a1
	.long	2820302411                      ; 0xa81a664b
	.long	3259730800                      ; 0xc24b8b70
	.long	3345764771                      ; 0xc76c51a3
lCPI21_11:
	.long	3516065817                      ; 0xd192e819
	.long	3600352804                      ; 0xd6990624
	.long	4094571909                      ; 0xf40e3585
	.long	275423344                       ; 0x106aa070
lCPI21_12:
	.long	430227734                       ; 0x19a4c116
	.long	506948616                       ; 0x1e376c08
	.long	659060556                       ; 0x2748774c
	.long	883997877                       ; 0x34b0bcb5
lCPI21_13:
	.long	958139571                       ; 0x391c0cb3
	.long	1322822218                      ; 0x4ed8aa4a
	.long	1537002063                      ; 0x5b9cca4f
	.long	1747873779                      ; 0x682e6ff3
lCPI21_14:
	.long	1955562222                      ; 0x748f82ee
	.long	2024104815                      ; 0x78a5636f
	.long	2227730452                      ; 0x84c87814
	.long	2361852424                      ; 0x8cc70208
lCPI21_15:
	.long	2428436474                      ; 0x90befffa
	.long	2756734187                      ; 0xa4506ceb
	.long	3204031479                      ; 0xbef9a3f7
	.long	3329325298                      ; 0xc67178f2
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn19:                               ; @mk_fn19
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #80
	stp	d9, d8, [sp, #64]               ; 16-byte Folded Spill
	.cfi_def_cfa_offset 80
	.cfi_offset b8, -8
	.cfi_offset b9, -16
	ldp	q0, q1, [x0]
	ldp	q2, q3, [x0, #32]
	stp	q2, q3, [sp]
	ldp	q2, q3, [x0, #64]
	stp	q2, q3, [sp, #32]
	ldr	x8, [x0, #96]
	cbz	x2, LBB21_5
; %bb.1:
Lloh37:
	adrp	x9, lCPI21_0@PAGE
Lloh38:
	ldr	q2, [x9, lCPI21_0@PAGEOFF]
	and	x9, x8, #0x3f
Lloh39:
	adrp	x10, lCPI21_1@PAGE
Lloh40:
	ldr	q3, [x10, lCPI21_1@PAGEOFF]
	mov	x10, sp
Lloh41:
	adrp	x11, lCPI21_2@PAGE
Lloh42:
	ldr	q4, [x11, lCPI21_2@PAGEOFF]
Lloh43:
	adrp	x11, lCPI21_3@PAGE
Lloh44:
	ldr	q5, [x11, lCPI21_3@PAGEOFF]
Lloh45:
	adrp	x11, lCPI21_4@PAGE
Lloh46:
	ldr	q6, [x11, lCPI21_4@PAGEOFF]
Lloh47:
	adrp	x11, lCPI21_5@PAGE
Lloh48:
	ldr	q7, [x11, lCPI21_5@PAGEOFF]
Lloh49:
	adrp	x11, lCPI21_6@PAGE
Lloh50:
	ldr	q16, [x11, lCPI21_6@PAGEOFF]
Lloh51:
	adrp	x11, lCPI21_7@PAGE
Lloh52:
	ldr	q17, [x11, lCPI21_7@PAGEOFF]
Lloh53:
	adrp	x11, lCPI21_8@PAGE
Lloh54:
	ldr	q18, [x11, lCPI21_8@PAGEOFF]
Lloh55:
	adrp	x11, lCPI21_9@PAGE
Lloh56:
	ldr	q19, [x11, lCPI21_9@PAGEOFF]
Lloh57:
	adrp	x11, lCPI21_10@PAGE
Lloh58:
	ldr	q20, [x11, lCPI21_10@PAGEOFF]
Lloh59:
	adrp	x11, lCPI21_11@PAGE
Lloh60:
	ldr	q21, [x11, lCPI21_11@PAGEOFF]
Lloh61:
	adrp	x11, lCPI21_12@PAGE
Lloh62:
	ldr	q22, [x11, lCPI21_12@PAGEOFF]
Lloh63:
	adrp	x11, lCPI21_13@PAGE
Lloh64:
	ldr	q23, [x11, lCPI21_13@PAGEOFF]
Lloh65:
	adrp	x11, lCPI21_14@PAGE
Lloh66:
	ldr	q24, [x11, lCPI21_14@PAGEOFF]
Lloh67:
	adrp	x11, lCPI21_15@PAGE
Lloh68:
	ldr	q25, [x11, lCPI21_15@PAGEOFF]
	mov	x11, x2
	b	LBB21_3
LBB21_2:                                ;   in Loop: Header=BB21_3 Depth=1
	subs	x11, x11, #1
	b.eq	LBB21_5
LBB21_3:                                ; =>This Inner Loop Header: Depth=1
	and	x12, x9, #0x3f
	ldrb	w13, [x1], #1
	strb	w13, [x10, x12]
	add	x9, x9, #1
	cmp	x9, #64
	b.ne	LBB21_2
; %bb.4:                                ;   in Loop: Header=BB21_3 Depth=1
	mov	x9, #0                          ; =0x0
	ldp	q28, q26, [sp, #32]
	rev32.16b	v27, v26
	ldp	q26, q29, [sp]
	rev32.16b	v31, v26
	rev32.16b	v29, v29
	add.4s	v30, v31, v2
	sha256su0.4s	v31, v29
	rev32.16b	v28, v28
	sha256su1.4s	v31, v28, v27
	add.4s	v8, v29, v3
	sha256su0.4s	v29, v28
	sha256su1.4s	v29, v27, v31
	mov.16b	v9, v1
	sha256h2.4s	q9, q0, v30
	mov.16b	v26, v0
	sha256h.4s	q26, q1, v30
	mov.16b	v30, v9
	sha256h2.4s	q30, q26, v8
	sha256h.4s	q26, q9, v8
	add.4s	v8, v28, v4
	sha256su0.4s	v28, v27
	mov.16b	v9, v30
	sha256h2.4s	q9, q26, v8
	sha256h.4s	q26, q30, v8
	add.4s	v30, v27, v5
	sha256su0.4s	v27, v31
	sha256su1.4s	v28, v31, v29
	sha256su1.4s	v27, v29, v28
	mov.16b	v8, v9
	sha256h2.4s	q8, q26, v30
	sha256h.4s	q26, q9, v30
	add.4s	v30, v31, v6
	sha256su0.4s	v31, v29
	sha256su1.4s	v31, v28, v27
	mov.16b	v9, v8
	sha256h2.4s	q9, q26, v30
	sha256h.4s	q26, q8, v30
	add.4s	v30, v29, v7
	sha256su0.4s	v29, v28
	sha256su1.4s	v29, v27, v31
	mov.16b	v8, v9
	sha256h2.4s	q8, q26, v30
	sha256h.4s	q26, q9, v30
	add.4s	v30, v28, v16
	sha256su0.4s	v28, v27
	mov.16b	v9, v8
	sha256h2.4s	q9, q26, v30
	sha256h.4s	q26, q8, v30
	add.4s	v30, v27, v17
	sha256su0.4s	v27, v31
	sha256su1.4s	v28, v31, v29
	sha256su1.4s	v27, v29, v28
	mov.16b	v8, v9
	sha256h2.4s	q8, q26, v30
	sha256h.4s	q26, q9, v30
	add.4s	v30, v31, v18
	sha256su0.4s	v31, v29
	sha256su1.4s	v31, v28, v27
	mov.16b	v9, v8
	sha256h2.4s	q9, q26, v30
	sha256h.4s	q26, q8, v30
	add.4s	v30, v29, v19
	sha256su0.4s	v29, v28
	sha256su1.4s	v29, v27, v31
	mov.16b	v8, v9
	sha256h2.4s	q8, q26, v30
	sha256h.4s	q26, q9, v30
	add.4s	v30, v28, v20
	mov.16b	v9, v8
	sha256h2.4s	q9, q26, v30
	sha256h.4s	q26, q8, v30
	add.4s	v30, v27, v21
	mov.16b	v8, v9
	sha256h2.4s	q8, q26, v30
	sha256h.4s	q26, q9, v30
	add.4s	v30, v31, v22
	mov.16b	v9, v8
	sha256h2.4s	q9, q26, v30
	sha256h.4s	q26, q8, v30
	add.4s	v30, v29, v23
	mov.16b	v8, v9
	sha256h2.4s	q8, q26, v30
	sha256h.4s	q26, q9, v30
	sha256su0.4s	v28, v27
	sha256su0.4s	v27, v31
	sha256su1.4s	v28, v31, v29
	sha256su1.4s	v27, v29, v28
	add.4s	v28, v28, v24
	mov.16b	v29, v8
	sha256h2.4s	q29, q26, v28
	sha256h.4s	q26, q8, v28
	add.4s	v27, v27, v25
	mov.16b	v28, v26
	sha256h.4s	q28, q29, v27
	sha256h2.4s	q29, q26, v27
	add.4s	v0, v28, v0
	add.4s	v1, v29, v1
	b	LBB21_2
LBB21_5:
	stp	q0, q1, [x0]
	ldp	q0, q1, [sp]
	stp	q0, q1, [x0, #32]
	ldp	q0, q1, [sp, #32]
	stp	q0, q1, [x0, #64]
	add	x8, x8, x2
	str	x8, [x0, #96]
	ldp	d9, d8, [sp, #64]               ; 16-byte Folded Reload
	add	sp, sp, #80
	ret
	.loh AdrpLdr	Lloh67, Lloh68
	.loh AdrpAdrp	Lloh65, Lloh67
	.loh AdrpLdr	Lloh65, Lloh66
	.loh AdrpAdrp	Lloh63, Lloh65
	.loh AdrpLdr	Lloh63, Lloh64
	.loh AdrpAdrp	Lloh61, Lloh63
	.loh AdrpLdr	Lloh61, Lloh62
	.loh AdrpAdrp	Lloh59, Lloh61
	.loh AdrpLdr	Lloh59, Lloh60
	.loh AdrpAdrp	Lloh57, Lloh59
	.loh AdrpLdr	Lloh57, Lloh58
	.loh AdrpAdrp	Lloh55, Lloh57
	.loh AdrpLdr	Lloh55, Lloh56
	.loh AdrpAdrp	Lloh53, Lloh55
	.loh AdrpLdr	Lloh53, Lloh54
	.loh AdrpAdrp	Lloh51, Lloh53
	.loh AdrpLdr	Lloh51, Lloh52
	.loh AdrpAdrp	Lloh49, Lloh51
	.loh AdrpLdr	Lloh49, Lloh50
	.loh AdrpAdrp	Lloh47, Lloh49
	.loh AdrpLdr	Lloh47, Lloh48
	.loh AdrpAdrp	Lloh45, Lloh47
	.loh AdrpLdr	Lloh45, Lloh46
	.loh AdrpAdrp	Lloh43, Lloh45
	.loh AdrpLdr	Lloh43, Lloh44
	.loh AdrpAdrp	Lloh41, Lloh43
	.loh AdrpLdr	Lloh41, Lloh42
	.loh AdrpLdr	Lloh39, Lloh40
	.loh AdrpLdr	Lloh37, Lloh38
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function mk_fn20
lCPI22_0:
	.long	1116352408                      ; 0x428a2f98
	.long	1899447441                      ; 0x71374491
	.long	3049323471                      ; 0xb5c0fbcf
	.long	3921009573                      ; 0xe9b5dba5
lCPI22_1:
	.long	961987163                       ; 0x3956c25b
	.long	1508970993                      ; 0x59f111f1
	.long	2453635748                      ; 0x923f82a4
	.long	2870763221                      ; 0xab1c5ed5
lCPI22_2:
	.long	3624381080                      ; 0xd807aa98
	.long	310598401                       ; 0x12835b01
	.long	607225278                       ; 0x243185be
	.long	1426881987                      ; 0x550c7dc3
lCPI22_3:
	.long	1925078388                      ; 0x72be5d74
	.long	2162078206                      ; 0x80deb1fe
	.long	2614888103                      ; 0x9bdc06a7
	.long	3248222580                      ; 0xc19bf174
lCPI22_4:
	.long	3835390401                      ; 0xe49b69c1
	.long	4022224774                      ; 0xefbe4786
	.long	264347078                       ; 0xfc19dc6
	.long	604807628                       ; 0x240ca1cc
lCPI22_5:
	.long	770255983                       ; 0x2de92c6f
	.long	1249150122                      ; 0x4a7484aa
	.long	1555081692                      ; 0x5cb0a9dc
	.long	1996064986                      ; 0x76f988da
lCPI22_6:
	.long	2554220882                      ; 0x983e5152
	.long	2821834349                      ; 0xa831c66d
	.long	2952996808                      ; 0xb00327c8
	.long	3210313671                      ; 0xbf597fc7
lCPI22_7:
	.long	3336571891                      ; 0xc6e00bf3
	.long	3584528711                      ; 0xd5a79147
	.long	113926993                       ; 0x6ca6351
	.long	338241895                       ; 0x14292967
lCPI22_8:
	.long	666307205                       ; 0x27b70a85
	.long	773529912                       ; 0x2e1b2138
	.long	1294757372                      ; 0x4d2c6dfc
	.long	1396182291                      ; 0x53380d13
lCPI22_9:
	.long	1695183700                      ; 0x650a7354
	.long	1986661051                      ; 0x766a0abb
	.long	2177026350                      ; 0x81c2c92e
	.long	2456956037                      ; 0x92722c85
lCPI22_10:
	.long	2730485921                      ; 0xa2bfe8a1
	.long	2820302411                      ; 0xa81a664b
	.long	3259730800                      ; 0xc24b8b70
	.long	3345764771                      ; 0xc76c51a3
lCPI22_11:
	.long	3516065817                      ; 0xd192e819
	.long	3600352804                      ; 0xd6990624
	.long	4094571909                      ; 0xf40e3585
	.long	275423344                       ; 0x106aa070
lCPI22_12:
	.long	430227734                       ; 0x19a4c116
	.long	506948616                       ; 0x1e376c08
	.long	659060556                       ; 0x2748774c
	.long	883997877                       ; 0x34b0bcb5
lCPI22_13:
	.long	958139571                       ; 0x391c0cb3
	.long	1322822218                      ; 0x4ed8aa4a
	.long	1537002063                      ; 0x5b9cca4f
	.long	1747873779                      ; 0x682e6ff3
lCPI22_14:
	.long	1955562222                      ; 0x748f82ee
	.long	2024104815                      ; 0x78a5636f
	.long	2227730452                      ; 0x84c87814
	.long	2361852424                      ; 0x8cc70208
lCPI22_15:
	.long	2428436474                      ; 0x90befffa
	.long	2756734187                      ; 0xa4506ceb
	.long	3204031479                      ; 0xbef9a3f7
	.long	3329325298                      ; 0xc67178f2
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn20:                               ; @mk_fn20
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #192
	stp	x28, x27, [sp, #96]             ; 16-byte Folded Spill
	stp	x26, x25, [sp, #112]            ; 16-byte Folded Spill
	stp	x24, x23, [sp, #128]            ; 16-byte Folded Spill
	stp	x22, x21, [sp, #144]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #160]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #176]            ; 16-byte Folded Spill
	add	x29, sp, #176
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
	mov	x19, x0
	ldr	x20, [x1, #96]
	and	x28, x20, #0x3f
	ldp	q27, q26, [x1]
	ldp	q0, q1, [x1, #32]
	stp	q0, q1, [sp, #32]
	add	x8, sp, #32
	add	x8, x8, x28
	mov	w9, #128                        ; =0x80
	adrp	x7, lCPI22_0@PAGE
	adrp	x6, lCPI22_1@PAGE
	adrp	x5, lCPI22_2@PAGE
	adrp	x4, lCPI22_3@PAGE
	adrp	x3, lCPI22_4@PAGE
	adrp	x2, lCPI22_5@PAGE
	adrp	x0, lCPI22_6@PAGE
	adrp	x17, lCPI22_7@PAGE
	adrp	x27, lCPI22_8@PAGE
	ldp	q0, q1, [x1, #64]
	adrp	x26, lCPI22_9@PAGE
	adrp	x25, lCPI22_10@PAGE
	adrp	x24, lCPI22_11@PAGE
	adrp	x23, lCPI22_12@PAGE
	stp	q0, q1, [sp, #64]
	strb	w9, [x8]
	adrp	x22, lCPI22_13@PAGE
	adrp	x21, lCPI22_14@PAGE
	adrp	x9, lCPI22_15@PAGE
	cmp	x28, #63
	b.eq	LBB22_2
; %bb.1:
	add	x0, x8, #1
	eor	x1, x28, #0x3f
	stp	q27, q26, [sp]                  ; 32-byte Folded Spill
	bl	_bzero
	adrp	x7, lCPI22_0@PAGE
	adrp	x6, lCPI22_1@PAGE
	adrp	x5, lCPI22_2@PAGE
	adrp	x4, lCPI22_3@PAGE
	adrp	x3, lCPI22_4@PAGE
	adrp	x2, lCPI22_5@PAGE
	adrp	x0, lCPI22_6@PAGE
	adrp	x17, lCPI22_7@PAGE
	adrp	x9, lCPI22_15@PAGE
	ldp	q27, q26, [sp]                  ; 32-byte Folded Reload
	cmp	x28, #56
	b.lo	LBB22_3
LBB22_2:
	ldp	q1, q0, [sp, #64]
	rev32.16b	v16, v0
	ldp	q0, q2, [sp, #32]
	rev32.16b	v5, v0
	rev32.16b	v6, v2
	ldr	q0, [x7, lCPI22_0@PAGEOFF]
	add.4s	v0, v5, v0
	sha256su0.4s	v5, v6
	rev32.16b	v7, v1
	sha256su1.4s	v5, v7, v16
	ldr	q1, [x6, lCPI22_1@PAGEOFF]
	add.4s	v1, v6, v1
	sha256su0.4s	v6, v7
	sha256su1.4s	v6, v16, v5
	ldr	q2, [x5, lCPI22_2@PAGEOFF]
	add.4s	v2, v7, v2
	sha256su0.4s	v7, v16
	ldr	q3, [x4, lCPI22_3@PAGEOFF]
	add.4s	v3, v16, v3
	sha256su0.4s	v16, v5
	sha256su1.4s	v7, v5, v6
	sha256su1.4s	v16, v6, v7
	ldr	q4, [x3, lCPI22_4@PAGEOFF]
	add.4s	v4, v5, v4
	mov.16b	v18, v5
	sha256su0.4s	v18, v6
	sha256su1.4s	v18, v7, v16
	ldr	q5, [x2, lCPI22_5@PAGEOFF]
	add.4s	v5, v6, v5
	mov.16b	v19, v6
	sha256su0.4s	v19, v7
	sha256su1.4s	v19, v16, v18
	ldr	q6, [x0, lCPI22_6@PAGEOFF]
	add.4s	v6, v7, v6
	mov.16b	v20, v7
	sha256su0.4s	v20, v16
	ldr	q7, [x17, lCPI22_7@PAGEOFF]
	add.4s	v17, v16, v7
	mov.16b	v21, v16
	sha256su0.4s	v21, v18
	sha256su1.4s	v20, v18, v19
	sha256su1.4s	v21, v19, v20
	ldr	q7, [x27, lCPI22_8@PAGEOFF]
	add.4s	v22, v18, v7
	mov.16b	v7, v18
	sha256su0.4s	v7, v19
	sha256su1.4s	v7, v20, v21
	ldr	q16, [x26, lCPI22_9@PAGEOFF]
	add.4s	v18, v19, v16
	mov.16b	v16, v19
	sha256su0.4s	v16, v20
	sha256su1.4s	v16, v21, v7
	ldr	q19, [x25, lCPI22_10@PAGEOFF]
	add.4s	v19, v20, v19
	sha256su0.4s	v20, v21
	ldr	q23, [x24, lCPI22_11@PAGEOFF]
	add.4s	v23, v21, v23
	sha256su0.4s	v21, v7
	sha256su1.4s	v20, v7, v16
	sha256su1.4s	v21, v16, v20
	mov.16b	v24, v26
	sha256h2.4s	q24, q27, v0
	mov.16b	v25, v27
	sha256h.4s	q25, q26, v0
	mov.16b	v0, v24
	sha256h2.4s	q0, q25, v1
	sha256h.4s	q25, q24, v1
	mov.16b	v1, v0
	sha256h2.4s	q1, q25, v2
	sha256h.4s	q25, q0, v2
	mov.16b	v0, v1
	sha256h2.4s	q0, q25, v3
	sha256h.4s	q25, q1, v3
	mov.16b	v1, v0
	sha256h2.4s	q1, q25, v4
	sha256h.4s	q25, q0, v4
	mov.16b	v0, v1
	sha256h2.4s	q0, q25, v5
	sha256h.4s	q25, q1, v5
	mov.16b	v1, v0
	sha256h2.4s	q1, q25, v6
	sha256h.4s	q25, q0, v6
	mov.16b	v0, v1
	sha256h2.4s	q0, q25, v17
	sha256h.4s	q25, q1, v17
	mov.16b	v1, v0
	sha256h2.4s	q1, q25, v22
	sha256h.4s	q25, q0, v22
	mov.16b	v0, v1
	sha256h2.4s	q0, q25, v18
	sha256h.4s	q25, q1, v18
	mov.16b	v1, v0
	sha256h2.4s	q1, q25, v19
	sha256h.4s	q25, q0, v19
	mov.16b	v0, v1
	sha256h2.4s	q0, q25, v23
	sha256h.4s	q25, q1, v23
	ldr	q1, [x23, lCPI22_12@PAGEOFF]
	add.4s	v1, v7, v1
	mov.16b	v2, v0
	sha256h2.4s	q2, q25, v1
	sha256h.4s	q25, q0, v1
	ldr	q0, [x22, lCPI22_13@PAGEOFF]
	add.4s	v0, v16, v0
	mov.16b	v1, v2
	sha256h2.4s	q1, q25, v0
	sha256h.4s	q25, q2, v0
	ldr	q0, [x21, lCPI22_14@PAGEOFF]
	add.4s	v0, v20, v0
	mov.16b	v2, v1
	sha256h2.4s	q2, q25, v0
	sha256h.4s	q25, q1, v0
	ldr	q0, [x9, lCPI22_15@PAGEOFF]
	add.4s	v0, v21, v0
	mov.16b	v1, v25
	sha256h.4s	q1, q2, v0
	sha256h2.4s	q2, q25, v0
	add.4s	v27, v1, v27
	add.4s	v26, v2, v26
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #32]
	str	q0, [sp, #64]
	str	d0, [sp, #80]
LBB22_3:
	lsl	x8, x20, #3
	rev	x8, x8
	str	x8, [sp, #88]
	ldp	q2, q0, [sp, #64]
	rev32.16b	v0, v0
	ldp	q1, q3, [sp, #32]
	rev32.16b	v6, v1
	rev32.16b	v7, v3
	ldr	q1, [x7, lCPI22_0@PAGEOFF]
	add.4s	v1, v6, v1
	sha256su0.4s	v6, v7
	rev32.16b	v16, v2
	sha256su1.4s	v6, v16, v0
	ldr	q2, [x6, lCPI22_1@PAGEOFF]
	add.4s	v2, v7, v2
	sha256su0.4s	v7, v16
	sha256su1.4s	v7, v0, v6
	ldr	q3, [x5, lCPI22_2@PAGEOFF]
	add.4s	v3, v16, v3
	sha256su0.4s	v16, v0
	ldr	q4, [x4, lCPI22_3@PAGEOFF]
	add.4s	v4, v0, v4
	sha256su0.4s	v0, v6
	sha256su1.4s	v16, v6, v7
	sha256su1.4s	v0, v7, v16
	ldr	q5, [x3, lCPI22_4@PAGEOFF]
	add.4s	v5, v6, v5
	mov.16b	v17, v6
	sha256su0.4s	v17, v7
	sha256su1.4s	v17, v16, v0
	ldr	q6, [x2, lCPI22_5@PAGEOFF]
	add.4s	v6, v7, v6
	mov.16b	v19, v7
	sha256su0.4s	v19, v16
	sha256su1.4s	v19, v0, v17
	ldr	q7, [x0, lCPI22_6@PAGEOFF]
	add.4s	v7, v16, v7
	mov.16b	v20, v16
	sha256su0.4s	v20, v0
	ldr	q16, [x17, lCPI22_7@PAGEOFF]
	add.4s	v18, v0, v16
	sha256su0.4s	v0, v17
	sha256su1.4s	v20, v17, v19
	sha256su1.4s	v0, v19, v20
	ldr	q16, [x27, lCPI22_8@PAGEOFF]
	add.4s	v21, v17, v16
	mov.16b	v16, v17
	sha256su0.4s	v16, v19
	sha256su1.4s	v16, v20, v0
	ldr	q17, [x26, lCPI22_9@PAGEOFF]
	add.4s	v22, v19, v17
	mov.16b	v17, v19
	sha256su0.4s	v17, v20
	sha256su1.4s	v17, v0, v16
	ldr	q19, [x25, lCPI22_10@PAGEOFF]
	add.4s	v19, v20, v19
	sha256su0.4s	v20, v0
	ldr	q23, [x24, lCPI22_11@PAGEOFF]
	add.4s	v23, v0, v23
	mov.16b	v24, v0
	sha256su0.4s	v24, v16
	sha256su1.4s	v20, v16, v17
	sha256su1.4s	v24, v17, v20
	mov.16b	v25, v26
	sha256h2.4s	q25, q27, v1
	mov.16b	v0, v27
	sha256h.4s	q0, q26, v1
	mov.16b	v1, v25
	sha256h2.4s	q1, q0, v2
	sha256h.4s	q0, q25, v2
	mov.16b	v2, v1
	sha256h2.4s	q2, q0, v3
	sha256h.4s	q0, q1, v3
	mov.16b	v1, v2
	sha256h2.4s	q1, q0, v4
	sha256h.4s	q0, q2, v4
	mov.16b	v2, v1
	sha256h2.4s	q2, q0, v5
	sha256h.4s	q0, q1, v5
	mov.16b	v1, v2
	sha256h2.4s	q1, q0, v6
	sha256h.4s	q0, q2, v6
	mov.16b	v2, v1
	sha256h2.4s	q2, q0, v7
	sha256h.4s	q0, q1, v7
	mov.16b	v1, v2
	sha256h2.4s	q1, q0, v18
	sha256h.4s	q0, q2, v18
	mov.16b	v2, v1
	sha256h2.4s	q2, q0, v21
	sha256h.4s	q0, q1, v21
	mov.16b	v1, v2
	sha256h2.4s	q1, q0, v22
	sha256h.4s	q0, q2, v22
	mov.16b	v2, v1
	sha256h2.4s	q2, q0, v19
	sha256h.4s	q0, q1, v19
	mov.16b	v1, v2
	sha256h2.4s	q1, q0, v23
	sha256h.4s	q0, q2, v23
	ldr	q2, [x23, lCPI22_12@PAGEOFF]
	add.4s	v2, v16, v2
	mov.16b	v3, v1
	sha256h2.4s	q3, q0, v2
	sha256h.4s	q0, q1, v2
	ldr	q1, [x22, lCPI22_13@PAGEOFF]
	add.4s	v1, v17, v1
	mov.16b	v2, v3
	sha256h2.4s	q2, q0, v1
	sha256h.4s	q0, q3, v1
	ldr	q1, [x21, lCPI22_14@PAGEOFF]
	add.4s	v3, v20, v1
	mov.16b	v1, v2
	sha256h2.4s	q1, q0, v3
	ldr	q4, [x9, lCPI22_15@PAGEOFF]
	sha256h.4s	q0, q2, v3
	add.4s	v2, v24, v4
	mov.16b	v3, v0
	sha256h.4s	q3, q1, v2
	add.4s	v3, v3, v27
	fmov	w8, s3
	lsr	x9, x8, #24
	strb	w9, [x19]
	lsr	x9, x8, #16
	strb	w9, [x19, #1]
	lsr	x8, x8, #8
	strb	w8, [x19, #2]
	stur	b3, [x19, #3]
	mov.s	w8, v3[1]
	lsr	x9, x8, #24
	strb	w9, [x19, #4]
	lsr	x9, x8, #16
	strb	w9, [x19, #5]
	lsr	x9, x8, #8
	strb	w9, [x19, #6]
	mov.s	w9, v3[2]
	strb	w8, [x19, #7]
	lsr	x8, x9, #24
	strb	w8, [x19, #8]
	lsr	x8, x9, #16
	strb	w8, [x19, #9]
	lsr	x8, x9, #8
	strb	w8, [x19, #10]
	strb	w9, [x19, #11]
	mov.s	w8, v3[3]
	lsr	x9, x8, #24
	strb	w9, [x19, #12]
	lsr	x9, x8, #16
	strb	w9, [x19, #13]
	lsr	x9, x8, #8
	strb	w9, [x19, #14]
	strb	w8, [x19, #15]
	sha256h2.4s	q1, q0, v2
	add.4s	v0, v1, v26
	fmov	w8, s0
	lsr	x9, x8, #24
	strb	w9, [x19, #16]
	lsr	x9, x8, #16
	strb	w9, [x19, #17]
	lsr	x8, x8, #8
	strb	w8, [x19, #18]
	stur	b0, [x19, #19]
	mov.s	w8, v0[1]
	lsr	x9, x8, #24
	strb	w9, [x19, #20]
	lsr	x9, x8, #16
	strb	w9, [x19, #21]
	lsr	x9, x8, #8
	strb	w9, [x19, #22]
	strb	w8, [x19, #23]
	mov.s	w8, v0[2]
	lsr	x9, x8, #24
	strb	w9, [x19, #24]
	lsr	x9, x8, #16
	strb	w9, [x19, #25]
	lsr	x9, x8, #8
	strb	w9, [x19, #26]
	strb	w8, [x19, #27]
	mov.s	w8, v0[3]
	lsr	x9, x8, #24
	strb	w9, [x19, #28]
	lsr	x9, x8, #16
	strb	w9, [x19, #29]
	lsr	x9, x8, #8
	strb	w9, [x19, #30]
	strb	w8, [x19, #31]
	ldp	x29, x30, [sp, #176]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #160]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #144]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #128]            ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #112]            ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #96]             ; 16-byte Folded Reload
	add	sp, sp, #192
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn8
_mk_fn8:                                ; @mk_fn8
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
	ldr	q2, [x1]
	ldr	w8, [x1, #16]
	str	w8, [sp, #80]
	ldur	q0, [x1, #20]
	ldur	q1, [x1, #36]
	stp	q0, q1, [sp]
	ldur	q0, [x1, #52]
	ldur	q1, [x1, #68]
	str	q0, [sp, #32]
	stp	q1, q2, [sp, #48]
	ldr	x20, [x1, #88]
	and	x21, x20, #0x3f
	mov	x8, sp
	add	x8, x8, x21
	mov	w9, #128                        ; =0x80
	strb	w9, [x8]
	cmp	x21, #63
	b.eq	LBB23_2
; %bb.1:
	add	x0, x8, #1
	eor	x1, x21, #0x3f
	bl	_bzero
	cmp	x21, #56
	b.lo	LBB23_3
LBB23_2:
	add	x0, sp, #64
	mov	x1, sp
	bl	_mk_fn11
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	str	q0, [sp, #32]
	str	d0, [sp, #48]
LBB23_3:
	lsl	x8, x20, #3
	rev	x8, x8
	str	x8, [sp, #56]
	add	x0, sp, #64
	mov	x1, sp
	bl	_mk_fn11
	ldp	w8, w9, [sp, #64]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [x19]
	ldp	w8, w9, [sp, #72]
	rev	w8, w8
	rev	w9, w9
	stp	w8, w9, [x19, #8]
	ldr	w8, [sp, #80]
	rev	w8, w8
	str	w8, [x19, #16]
	ldp	x29, x30, [sp, #128]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #112]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #96]             ; 16-byte Folded Reload
	add	sp, sp, #144
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn11
_mk_fn11:                               ; @mk_fn11
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #352
	stp	x22, x21, [sp, #320]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #336]            ; 16-byte Folded Spill
	.cfi_def_cfa_offset 352
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	mov	x8, #0                          ; =0x0
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #64]
	stp	q0, q0, [sp, #96]
	stp	q0, q0, [sp, #128]
	stp	q0, q0, [sp, #160]
	stp	q0, q0, [sp, #192]
	stp	q0, q0, [sp, #224]
	stp	q0, q0, [sp, #256]
	ldp	w9, w10, [x1]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp]
	ldp	w9, w10, [x1, #8]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #8]
	ldp	w9, w10, [x1, #16]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #16]
	ldp	w9, w10, [x1, #24]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #24]
	ldp	w9, w10, [x1, #32]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #32]
	ldp	w9, w10, [x1, #40]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #40]
	ldp	w9, w10, [x1, #48]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #48]
	ldp	w9, w10, [x1, #56]
	rev	w9, w9
	rev	w10, w10
	stp	w9, w10, [sp, #56]
	mov	x9, sp
	stp	q0, q0, [sp, #288]
LBB24_1:                                ; =>This Inner Loop Header: Depth=1
	add	x10, x9, x8
	ldr	w11, [x10, #52]
	ldr	w12, [x10, #32]
	eor	w11, w12, w11
	ldr	w12, [x10, #8]
	ldr	w13, [x10]
	eor	w12, w12, w13
	eor	w11, w11, w12
	ror	w11, w11, #31
	str	w11, [x10, #64]
	add	x8, x8, #4
	cmp	x8, #256
	b.ne	LBB24_1
; %bb.2:
	mov	x12, #0                         ; =0x0
	ldp	w10, w11, [x0]
	ldp	w8, w9, [x0, #8]
	mov	w15, #49622                     ; =0xc1d6
	movk	w15, #51810, lsl #16
	mov	w16, #48348                     ; =0xbcdc
	movk	w16, #36635, lsl #16
	mov	w1, #60321                      ; =0xeba1
	movk	w1, #28377, lsl #16
	mov	w2, #31129                      ; =0x7999
	movk	w2, #23170, lsl #16
	mov	x3, sp
	mov	x5, x10
	ldr	w13, [x0, #16]
	mov	x4, x11
	mov	x6, x8
	mov	x17, x9
	mov	x14, x13
LBB24_3:                                ; =>This Inner Loop Header: Depth=1
	mov	x7, x14
	mov	x14, x17
	mov	x17, x6
	mov	x6, x4
	mov	x4, x5
	cmp	x12, #59
	eor	w5, w17, w14
	eor	w5, w5, w6
	add	w19, w5, w15
	orr	w20, w17, w14
	and	w20, w20, w6
	and	w21, w17, w14
	orr	w20, w20, w21
	add	w20, w20, w16
	csel	w19, w19, w20, hi
	add	w5, w5, w1
	cmp	x12, #39
	csel	w5, w19, w5, hi
	and	w19, w6, w17
	bic	w20, w14, w6
	orr	w19, w19, w20
	add	w19, w19, w2
	cmp	x12, #19
	csel	w5, w5, w19, hi
	ror	w19, w4, #27
	ldr	w20, [x3, x12, lsl #2]
	add	w7, w19, w7
	add	w5, w7, w5
	add	w5, w5, w20
	ror	w6, w6, #2
	add	x12, x12, #1
	cmp	x12, #80
	b.ne	LBB24_3
; %bb.4:
	add	w10, w5, w10
	add	w11, w4, w11
	stp	w10, w11, [x0]
	add	w8, w6, w8
	add	w9, w17, w9
	stp	w8, w9, [x0, #8]
	add	w8, w14, w13
	str	w8, [x0, #16]
	ldp	x20, x19, [sp, #336]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #320]            ; 16-byte Folded Reload
	add	sp, sp, #352
	ret
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function mk_fn33
lCPI25_0:
	.quad	-40                             ; 0xffffffffffffffd8
	.quad	-32                             ; 0xffffffffffffffe0
lCPI25_1:
	.quad	-56                             ; 0xffffffffffffffc8
	.quad	-48                             ; 0xffffffffffffffd0
lCPI25_2:
	.quad	-8                              ; 0xfffffffffffffff8
	.quad	0                               ; 0x0
lCPI25_3:
	.quad	-24                             ; 0xffffffffffffffe8
	.quad	-16                             ; 0xfffffffffffffff0
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn33:                               ; @mk_fn33
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #240
	stp	x22, x21, [sp, #192]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #208]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #224]            ; 16-byte Folded Spill
	add	x29, sp, #224
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	mov	x20, x1
	mov	x19, x0
	ldur	q0, [x1, #8]
	ldur	q1, [x1, #24]
	stp	q0, q1, [sp]
	ldur	q0, [x1, #40]
	ldur	q1, [x1, #56]
	stp	q0, q1, [sp, #32]
	ldur	q0, [x1, #136]
	ldur	q1, [x1, #152]
	stp	q0, q1, [sp, #128]
	ldur	q0, [x1, #168]
	ldur	q1, [x1, #184]
	stp	q0, q1, [sp, #160]
	ldur	q0, [x1, #72]
	ldur	q1, [x1, #88]
	stp	q0, q1, [sp, #64]
	ldur	q0, [x1, #104]
	ldur	q1, [x1, #120]
	ldr	x21, [x1, #200]
	and	x22, x21, #0x7f
	add	x8, sp, #64
	stp	q0, q1, [sp, #96]
	add	x8, x8, x22
	mov	w9, #128                        ; =0x80
	strb	w9, [x8]
	cmp	x22, #127
	b.eq	LBB25_2
; %bb.1:
	add	x0, x8, #1
	eor	x1, x22, #0x7f
	bl	_bzero
	cmp	x22, #112
	b.lo	LBB25_3
LBB25_2:
	mov	x0, sp
	add	x1, sp, #64
	bl	_mk_fn36
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #64]
	stp	q0, q0, [sp, #96]
	stp	q0, q0, [sp, #128]
	str	q0, [sp, #160]
LBB25_3:
	ldr	x8, [x20, #208]
	extr	x8, x8, x21, #61
	strb	w8, [sp, #183]
	lsl	x9, x21, #3
	strb	w9, [sp, #191]
	lsr	x9, x8, #8
	strb	w9, [sp, #182]
	lsr	x9, x21, #5
	strb	w9, [sp, #190]
	lsr	x9, x8, #16
	strb	w9, [sp, #181]
	lsr	x9, x21, #13
	strb	w9, [sp, #189]
	lsr	x9, x8, #24
	strb	w9, [sp, #180]
	lsr	x9, x21, #21
	strb	w9, [sp, #188]
	lsr	x9, x8, #32
	strb	w9, [sp, #179]
	lsr	x9, x21, #29
	strb	w9, [sp, #187]
	lsr	x9, x8, #40
	strb	w9, [sp, #178]
	lsr	x9, x21, #37
	strb	w9, [sp, #186]
	lsr	x9, x8, #48
	strb	w9, [sp, #177]
	lsr	x9, x21, #45
	strb	w9, [sp, #185]
	lsr	x8, x8, #56
	strb	w8, [sp, #176]
	lsr	x8, x21, #53
	strb	w8, [sp, #184]
	mov	x20, sp
	mov	x0, sp
	add	x1, sp, #64
	bl	_mk_fn36
	ld1r.2d	{ v4 }, [x20]
Lloh69:
	adrp	x8, lCPI25_0@PAGE
Lloh70:
	ldr	q0, [x8, lCPI25_0@PAGEOFF]
	ushl.2d	v5, v4, v0
Lloh71:
	adrp	x8, lCPI25_1@PAGE
Lloh72:
	ldr	q1, [x8, lCPI25_1@PAGEOFF]
	ushl.2d	v6, v4, v1
Lloh73:
	adrp	x8, lCPI25_2@PAGE
Lloh74:
	ldr	q2, [x8, lCPI25_2@PAGEOFF]
	ushl.2d	v7, v4, v2
Lloh75:
	adrp	x8, lCPI25_3@PAGE
Lloh76:
	ldr	q3, [x8, lCPI25_3@PAGEOFF]
	ushl.2d	v4, v4, v3
	uzp1.4s	v4, v4, v7
	uzp1.4s	v5, v6, v5
	uzp1.8h	v4, v5, v4
	orr	x8, x20, #0x8
	ld1r.2d	{ v5 }, [x8]
	ushl.2d	v6, v5, v2
	ushl.2d	v7, v5, v3
	uzp1.4s	v6, v7, v6
	movi.2d	v7, #0000000000000000
	stp	q7, q7, [x19]
	xtn.8b	v4, v4
	stp	q7, q7, [x19, #32]
	ushl.2d	v7, v5, v0
	ushl.2d	v5, v5, v1
	uzp1.4s	v5, v5, v7
	uzp1.8h	v5, v5, v6
	xtn.8b	v5, v5
	stp	d4, d5, [x19]
	add	x8, x20, #16
	ld1r.2d	{ v4 }, [x8]
	ushl.2d	v5, v4, v0
	ushl.2d	v6, v4, v1
	ushl.2d	v7, v4, v2
	ushl.2d	v4, v4, v3
	uzp1.4s	v4, v4, v7
	uzp1.4s	v5, v6, v5
	uzp1.8h	v4, v5, v4
	xtn.8b	v4, v4
	add	x8, x20, #24
	ld1r.2d	{ v5 }, [x8]
	ushl.2d	v6, v5, v2
	ushl.2d	v7, v5, v3
	uzp1.4s	v6, v7, v6
	ushl.2d	v7, v5, v0
	ushl.2d	v5, v5, v1
	uzp1.4s	v5, v5, v7
	uzp1.8h	v5, v5, v6
	xtn.8b	v5, v5
	stp	d4, d5, [x19, #16]
	add	x8, x20, #32
	ld1r.2d	{ v4 }, [x8]
	ushl.2d	v5, v4, v0
	ushl.2d	v6, v4, v1
	ushl.2d	v7, v4, v2
	ushl.2d	v4, v4, v3
	uzp1.4s	v4, v4, v7
	uzp1.4s	v5, v6, v5
	uzp1.8h	v4, v5, v4
	xtn.8b	v4, v4
	add	x8, x20, #40
	ld1r.2d	{ v5 }, [x8]
	ushl.2d	v6, v5, v2
	ushl.2d	v7, v5, v3
	uzp1.4s	v6, v7, v6
	ushl.2d	v7, v5, v0
	ushl.2d	v5, v5, v1
	uzp1.4s	v5, v5, v7
	uzp1.8h	v5, v5, v6
	xtn.8b	v5, v5
	stp	d4, d5, [x19, #32]
	add	x8, x20, #48
	ld1r.2d	{ v4 }, [x8]
	ushl.2d	v5, v4, v0
	ushl.2d	v6, v4, v1
	ushl.2d	v7, v4, v2
	ushl.2d	v4, v4, v3
	uzp1.4s	v4, v4, v7
	uzp1.4s	v5, v6, v5
	uzp1.8h	v4, v5, v4
	xtn.8b	v4, v4
	add	x8, x20, #56
	ld1r.2d	{ v5 }, [x8]
	ushl.2d	v0, v5, v0
	ushl.2d	v1, v5, v1
	ushl.2d	v2, v5, v2
	ushl.2d	v3, v5, v3
	uzp1.4s	v2, v3, v2
	uzp1.4s	v0, v1, v0
	uzp1.8h	v0, v0, v2
	xtn.8b	v0, v0
	stp	d4, d0, [x19, #48]
	ldp	x29, x30, [sp, #224]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #208]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #192]            ; 16-byte Folded Reload
	add	sp, sp, #240
	ret
	.loh AdrpLdr	Lloh75, Lloh76
	.loh AdrpAdrp	Lloh73, Lloh75
	.loh AdrpLdr	Lloh73, Lloh74
	.loh AdrpAdrp	Lloh71, Lloh73
	.loh AdrpLdr	Lloh71, Lloh72
	.loh AdrpAdrp	Lloh69, Lloh71
	.loh AdrpLdr	Lloh69, Lloh70
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn36
_mk_fn36:                               ; @mk_fn36
	.cfi_startproc
; %bb.0:
	stp	x28, x27, [sp, #-64]!           ; 16-byte Folded Spill
	stp	x24, x23, [sp, #16]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #32]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #48]             ; 16-byte Folded Spill
	sub	sp, sp, #640
	.cfi_def_cfa_offset 704
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w27, -56
	.cfi_offset w28, -64
	mov	x8, #0                          ; =0x0
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp]
	stp	q0, q0, [sp, #32]
	stp	q0, q0, [sp, #64]
	stp	q0, q0, [sp, #96]
	stp	q0, q0, [sp, #128]
	stp	q0, q0, [sp, #160]
	stp	q0, q0, [sp, #192]
	stp	q0, q0, [sp, #224]
	stp	q0, q0, [sp, #256]
	stp	q0, q0, [sp, #288]
	stp	q0, q0, [sp, #320]
	stp	q0, q0, [sp, #352]
	stp	q0, q0, [sp, #384]
	stp	q0, q0, [sp, #416]
	stp	q0, q0, [sp, #448]
	stp	q0, q0, [sp, #480]
	stp	q0, q0, [sp, #512]
	stp	q0, q0, [sp, #544]
	stp	q0, q0, [sp, #576]
	mov	x9, sp
	stp	q0, q0, [sp, #608]
LBB26_1:                                ; =>This Inner Loop Header: Depth=1
	and	x10, x8, #0xfffffffffffffff8
	ldr	x11, [x9, x10]
	ldrb	w12, [x1, x8]
	orr	x11, x12, x11, lsl #8
	str	x11, [x9, x10]
	add	x8, x8, #1
	cmp	x8, #128
	b.ne	LBB26_1
; %bb.2:
	ldr	x10, [sp]
	mov	x9, sp
LBB26_3:                                ; =>This Inner Loop Header: Depth=1
	add	x11, x9, x8
	ldur	x12, [x11, #-120]
	ldur	x13, [x11, #-16]
	ror	x14, x12, #1
	eor	x14, x14, x12, ror #8
	eor	x14, x14, x12, lsr #7
	ror	x15, x13, #19
	eor	x15, x15, x13, ror #61
	eor	x13, x15, x13, lsr #6
	ldur	x15, [x11, #-56]
	add	x10, x10, x15
	add	x10, x14, x10
	add	x10, x10, x13
	str	x10, [x11]
	add	x8, x8, #8
	mov	x10, x12
	cmp	x8, #640
	b.ne	LBB26_3
; %bb.4:
	mov	x12, #0                         ; =0x0
	ldp	x10, x11, [x0]
	ldp	x8, x9, [x0, #16]
Lloh77:
	adrp	x3, _mk_table1@PAGE
Lloh78:
	add	x3, x3, _mk_table1@PAGEOFF
	ldp	x14, x13, [x0, #32]
	mov	x5, sp
	mov	x7, x10
	mov	x6, x11
	mov	x4, x8
	mov	x19, x9
	ldp	x16, x15, [x0, #48]
	mov	x20, x14
	mov	x2, x13
	mov	x1, x16
	mov	x17, x15
LBB26_5:                                ; =>This Inner Loop Header: Depth=1
	mov	x21, x17
	mov	x17, x1
	mov	x1, x2
	mov	x2, x20
	ror	x20, x20, #14
	eor	x20, x20, x2, ror #18
	eor	x20, x20, x2, ror #41
	and	x22, x2, x1
	bic	x23, x17, x2
	orr	x22, x22, x23
	ldr	x23, [x3, x12]
	ldr	x24, [x5, x12]
	add	x21, x22, x21
	add	x20, x21, x20
	add	x21, x23, x24
	add	x21, x20, x21
	add	x20, x21, x19
	mov	x19, x4
	mov	x4, x6
	mov	x6, x7
	ror	x7, x7, #28
	eor	x7, x7, x6, ror #34
	eor	x7, x7, x6, ror #39
	eor	x22, x4, x19
	and	x22, x6, x22
	and	x23, x4, x19
	eor	x22, x22, x23
	add	x7, x7, x22
	add	x7, x7, x21
	add	x12, x12, #8
	cmp	x12, #640
	b.ne	LBB26_5
; %bb.6:
	add	x10, x7, x10
	add	x11, x6, x11
	stp	x10, x11, [x0]
	add	x8, x4, x8
	add	x9, x19, x9
	stp	x8, x9, [x0, #16]
	add	x8, x20, x14
	add	x9, x2, x13
	stp	x8, x9, [x0, #32]
	add	x8, x1, x16
	add	x9, x17, x15
	stp	x8, x9, [x0, #48]
	add	sp, sp, #640
	ldp	x20, x19, [sp, #48]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #32]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #16]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp], #64             ; 16-byte Folded Reload
	ret
	.loh AdrpAdd	Lloh77, Lloh78
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__const
l_constinit:                            ; @constinit
	.ascii	"\343\260\304B\230\374\034\024\232\373\364\310\231o\271$'\256A\344d\233\223L\244\225\231\033xR\270U"

	.p2align	2, 0x0                          ; @constinit.1
l_constinit.1:
	.long	1779033703                      ; 0x6a09e667
	.long	3144134277                      ; 0xbb67ae85
	.long	1013904242                      ; 0x3c6ef372
	.long	2773480762                      ; 0xa54ff53a
	.long	1359893119                      ; 0x510e527f
	.long	2600822924                      ; 0x9b05688c
	.long	528734635                       ; 0x1f83d9ab
	.long	1541459225                      ; 0x5be0cd19

l_constinit.3:                          ; @constinit.3
	.ascii	"\3329\243\356^kK\r2U\277\357\225`\030\220\257\330\007\t"

	.p2align	2, 0x0                          ; @constinit.4
l_constinit.4:
	.long	1732584193                      ; 0x67452301
	.long	4023233417                      ; 0xefcdab89
	.long	2562383102                      ; 0x98badcfe
	.long	271733878                       ; 0x10325476
	.long	3285377520                      ; 0xc3d2e1f0

l_constinit.6:                          ; @constinit.6
	.ascii	"\317\203\3415~\357\270\275\361T(P\326m\200\007\326 \344\005\013W\025\334\203\364\251!\323l\351\316G\320\321<]\205\362\260\377\203\030\322\207~\354/c\2711\275GAz\201\24582z\371'\332>"

	.p2align	3, 0x0                          ; @constinit.8
l_constinit.8:
	.quad	7640891576956012808             ; 0x6a09e667f3bcc908
	.quad	-4942790177534073029            ; 0xbb67ae8584caa73b
	.quad	4354685564936845355             ; 0x3c6ef372fe94f82b
	.quad	-6534734903238641935            ; 0xa54ff53a5f1d36f1
	.quad	5840696475078001361             ; 0x510e527fade682d1
	.quad	-7276294671716946913            ; 0x9b05688c2b3e6c1f
	.quad	2270897969802886507             ; 0x1f83d9abfb41bd6b
	.quad	6620516959819538809             ; 0x5be0cd19137e2179

	.p2align	3, 0x0                          ; @mk_table1
_mk_table1:
	.quad	4794697086780616226             ; 0x428a2f98d728ae22
	.quad	8158064640168781261             ; 0x7137449123ef65cd
	.quad	-5349999486874862801            ; 0xb5c0fbcfec4d3b2f
	.quad	-1606136188198331460            ; 0xe9b5dba58189dbbc
	.quad	4131703408338449720             ; 0x3956c25bf348b538
	.quad	6480981068601479193             ; 0x59f111f1b605d019
	.quad	-7908458776815382629            ; 0x923f82a4af194f9b
	.quad	-6116909921290321640            ; 0xab1c5ed5da6d8118
	.quad	-2880145864133508542            ; 0xd807aa98a3030242
	.quad	1334009975649890238             ; 0x12835b0145706fbe
	.quad	2608012711638119052             ; 0x243185be4ee4b28c
	.quad	6128411473006802146             ; 0x550c7dc3d5ffb4e2
	.quad	8268148722764581231             ; 0x72be5d74f27b896f
	.quad	-9160688886553864527            ; 0x80deb1fe3b1696b1
	.quad	-7215885187991268811            ; 0x9bdc06a725c71235
	.quad	-4495734319001033068            ; 0xc19bf174cf692694
	.quad	-1973867731355612462            ; 0xe49b69c19ef14ad2
	.quad	-1171420211273849373            ; 0xefbe4786384f25e3
	.quad	1135362057144423861             ; 0xfc19dc68b8cd5b5
	.quad	2597628984639134821             ; 0x240ca1cc77ac9c65
	.quad	3308224258029322869             ; 0x2de92c6f592b0275
	.quad	5365058923640841347             ; 0x4a7484aa6ea6e483
	.quad	6679025012923562964             ; 0x5cb0a9dcbd41fbd4
	.quad	8573033837759648693             ; 0x76f988da831153b5
	.quad	-7476448914759557205            ; 0x983e5152ee66dfab
	.quad	-6327057829258317296            ; 0xa831c66d2db43210
	.quad	-5763719355590565569            ; 0xb00327c898fb213f
	.quad	-4658551843659510044            ; 0xbf597fc7beef0ee4
	.quad	-4116276920077217854            ; 0xc6e00bf33da88fc2
	.quad	-3051310485924567259            ; 0xd5a79147930aa725
	.quad	489312712824947311              ; 0x6ca6351e003826f
	.quad	1452737877330783856             ; 0x142929670a0e6e70
	.quad	2861767655752347644             ; 0x27b70a8546d22ffc
	.quad	3322285676063803686             ; 0x2e1b21385c26c926
	.quad	5560940570517711597             ; 0x4d2c6dfc5ac42aed
	.quad	5996557281743188959             ; 0x53380d139d95b3df
	.quad	7280758554555802590             ; 0x650a73548baf63de
	.quad	8532644243296465576             ; 0x766a0abb3c77b2a8
	.quad	-9096487096722542874            ; 0x81c2c92e47edaee6
	.quad	-7894198246740708037            ; 0x92722c851482353b
	.quad	-6719396339535248540            ; 0xa2bfe8a14cf10364
	.quad	-6333637450476146687            ; 0xa81a664bbc423001
	.quad	-4446306890439682159            ; 0xc24b8b70d0f89791
	.quad	-4076793802049405392            ; 0xc76c51a30654be30
	.quad	-3345356375505022440            ; 0xd192e819d6ef5218
	.quad	-2983346525034927856            ; 0xd69906245565a910
	.quad	-860691631967231958             ; 0xf40e35855771202a
	.quad	1182934255886127544             ; 0x106aa07032bbd1b8
	.quad	1847814050463011016             ; 0x19a4c116b8d2d0c8
	.quad	2177327727835720531             ; 0x1e376c085141ab53
	.quad	2830643537854262169             ; 0x2748774cdf8eeb99
	.quad	3796741975233480872             ; 0x34b0bcb5e19b48a8
	.quad	4115178125766777443             ; 0x391c0cb3c5c95a63
	.quad	5681478168544905931             ; 0x4ed8aa4ae3418acb
	.quad	6601373596472566643             ; 0x5b9cca4f7763e373
	.quad	7507060721942968483             ; 0x682e6ff3d6b2b8a3
	.quad	8399075790359081724             ; 0x748f82ee5defb2fc
	.quad	8693463985226723168             ; 0x78a5636f43172f60
	.quad	-8878714635349349518            ; 0x84c87814a1f0ab72
	.quad	-8302665154208450068            ; 0x8cc702081a6439ec
	.quad	-8016688836872298968            ; 0x90befffa23631e28
	.quad	-6606660893046293015            ; 0xa4506cebde82bde9
	.quad	-4685533653050689259            ; 0xbef9a3f7b2c67915
	.quad	-4147400797238176981            ; 0xc67178f2e372532b
	.quad	-3880063495543823972            ; 0xca273eceea26619c
	.quad	-3348786107499101689            ; 0xd186b8c721c0c207
	.quad	-1523767162380948706            ; 0xeada7dd6cde0eb1e
	.quad	-757361751448694408             ; 0xf57d4f7fee6ed178
	.quad	500013540394364858              ; 0x6f067aa72176fba
	.quad	748580250866718886              ; 0xa637dc5a2c898a6
	.quad	1242879168328830382             ; 0x113f9804bef90dae
	.quad	1977374033974150939             ; 0x1b710b35131c471b
	.quad	2944078676154940804             ; 0x28db77f523047d84
	.quad	3659926193048069267             ; 0x32caab7b40c72493
	.quad	4368137639120453308             ; 0x3c9ebe0a15c9bebc
	.quad	4836135668995329356             ; 0x431d67c49c100d4c
	.quad	5532061633213252278             ; 0x4cc5d4becb3e42b6
	.quad	6448918945643986474             ; 0x597f299cfc657e2a
	.quad	6902733635092675308             ; 0x5fcb6fab3ad6faec
	.quad	7801388544844847127             ; 0x6c44198c4a475817

.subsections_via_symbols
