	.build_version macos, 14, 0	sdk_version 27, 2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_mk_fn25                        ; -- Begin function mk_fn25
	.p2align	2
_mk_fn25:                               ; @mk_fn25
	.cfi_startproc
; %bb.0:
	mov	w8, w0
	sub	w9, w0, #91
	sub	w10, w8, #123
	sub	w11, w8, #58
	cmp	w8, #47
	mov	w12, #63                        ; =0x3f
	cinc	x12, x12, ne
	cmp	w8, #43
	mov	w13, #62                        ; =0x3e
	csel	x12, x13, x12, eq
	and	x13, x8, #0xf
	add	x13, x13, #52
	cmn	w11, #10
	csel	x11, x12, x13, lo
	add	w12, w8, #57
	and	x12, x12, #0x3f
	cmn	w10, #26
	csel	x10, x11, x12, lo
	add	w8, w8, #191
	and	x8, x8, #0xff
	cmn	w9, #26
	csel	x0, x10, x8, lo
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_mk_fn38                        ; -- Begin function mk_fn38
	.p2align	2
_mk_fn38:                               ; @mk_fn38
	.cfi_startproc
; %bb.0:
	mov	x10, #0                         ; =0x0
	mov	w8, #0                          ; =0x0
	mov	w14, #0                         ; =0x0
	mov	w9, #0                          ; =0x0
	ldp	x11, x12, [x0]
	cmp	x12, #1
	csinc	x13, x12, xzr, hi
Lloh0:
	adrp	x15, l_constinit@PAGE
Lloh1:
	add	x15, x15, l_constinit@PAGEOFF
	mov	w16, #1                         ; =0x1
	b	LBB1_3
LBB1_1:                                 ;   in Loop: Header=BB1_3 Depth=1
	ldrb	w17, [x11, x17]
	tst	w14, #0xff
	b.eq	LBB1_5
; %bb.2:                                ;   in Loop: Header=BB1_3 Depth=1
	cmp	w17, #0
	csinc	w8, w8, wzr, eq
	add	x10, x10, #1
	add	x1, x1, #1
	cmp	x10, #32
	b.eq	LBB1_6
LBB1_3:                                 ; =>This Inner Loop Header: Depth=1
	mov	x17, x1
	cmp	x1, x12
	b.lo	LBB1_1
; %bb.4:                                ;   in Loop: Header=BB1_3 Depth=1
	udiv	x17, x1, x13
	msub	x17, x17, x13, x1
	b	LBB1_1
LBB1_5:                                 ;   in Loop: Header=BB1_3 Depth=1
	ldrb	w14, [x15, x10]
	cmp	w17, w14
	csel	w9, w16, w9, lo
	cset	w14, hi
	csel	w14, w16, w14, lo
	cmp	w17, #0
	csinc	w8, w8, wzr, eq
	add	x10, x10, #1
	add	x1, x1, #1
	cmp	x10, #32
	b.ne	LBB1_3
LBB1_6:
	tst	w8, #0xff
	csel	w8, wzr, w9, eq
	and	w0, w8, #0xff
	ret
	.loh AdrpAdd	Lloh0, Lloh1
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_decode        ; -- Begin function makoto_3pem_3pem_decode
	.p2align	2
_makoto_3pem_3pem_decode:               ; @makoto_3pem_3pem_decode
	.cfi_startproc
; %bb.0:
	b	_mk_fn6
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn6
_mk_fn6:                                ; @mk_fn6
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
	ldp	x9, x19, [x1]
	ldp	x12, x13, [x2]
	ldr	q0, [x0]
	stur	q0, [x29, #-32]
	sub	x10, x19, #1
	mov	w0, #1                          ; =0x1
	mov	w1, #1                          ; =0x1
	cmp	x10, #63
	b.hi	LBB3_15
; %bb.1:
	ldrb	w11, [x9]
	mov	w0, #1                          ; =0x1
	cmp	w11, #45
	b.eq	LBB3_14
; %bb.2:
	sub	w11, w11, #127
	mov	w1, #1                          ; =0x1
	cmn	w11, #94
	b.lo	LBB3_15
; %bb.3:
	add	x11, x9, x19
	ldurb	w11, [x11, #-1]
	mov	w0, #1                          ; =0x1
	cmp	w11, #45
	b.eq	LBB3_61
; %bb.4:
	sub	w11, w11, #33
	mov	w1, #1                          ; =0x1
	cmp	w11, #93
	b.hi	LBB3_15
; %bb.5:
	cmp	x19, #2
	b.lo	LBB3_16
; %bb.6:
	add	x11, x9, #1
	mov	w0, #1                          ; =0x1
	b	LBB3_8
LBB3_7:                                 ;   in Loop: Header=BB3_8 Depth=1
	add	x11, x11, #1
	subs	x10, x10, #1
	b.eq	LBB3_16
LBB3_8:                                 ; =>This Inner Loop Header: Depth=1
	ldrb	w14, [x11]
	cmp	w14, #45
	b.eq	LBB3_10
; %bb.9:                                ;   in Loop: Header=BB3_8 Depth=1
	sub	w15, w14, #127
	cmn	w15, #95
	b.hi	LBB3_7
LBB3_10:                                ;   in Loop: Header=BB3_8 Depth=1
	cmp	w14, #45
	b.eq	LBB3_12
; %bb.11:                               ;   in Loop: Header=BB3_8 Depth=1
	cmp	w14, #32
	b.ne	LBB3_61
LBB3_12:                                ;   in Loop: Header=BB3_8 Depth=1
	ldurb	w14, [x11, #-1]
	cmp	w14, #45
	b.eq	LBB3_61
; %bb.13:                               ;   in Loop: Header=BB3_8 Depth=1
	sub	w14, w14, #127
	mov	w1, #1                          ; =0x1
	cmn	w14, #94
	b.hs	LBB3_7
	b	LBB3_15
LBB3_14:
	mov	w1, #1                          ; =0x1
LBB3_15:
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB3_16:
	ldur	x10, [x29, #-24]
	lsl	x11, x19, #1
	add	x11, x11, #37
	cmp	x10, x11
	b.lo	LBB3_60
; %bb.17:
	ldur	x11, [x29, #-32]
	ldrb	w14, [x11]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.18:
	ldrb	w14, [x11, #1]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.19:
	ldrb	w14, [x11, #2]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.20:
	ldrb	w14, [x11, #3]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.21:
	ldrb	w14, [x11, #4]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.22:
	ldrb	w14, [x11, #5]
	cmp	w14, #66
	b.ne	LBB3_60
; %bb.23:
	ldrb	w14, [x11, #6]
	cmp	w14, #69
	b.ne	LBB3_60
; %bb.24:
	ldrb	w14, [x11, #7]
	cmp	w14, #71
	b.ne	LBB3_60
; %bb.25:
	ldrb	w14, [x11, #8]
	cmp	w14, #73
	b.ne	LBB3_60
; %bb.26:
	stp	x12, x13, [sp, #8]              ; 16-byte Folded Spill
	ldrb	w12, [x11, #9]
	cmp	w12, #78
	b.ne	LBB3_60
; %bb.27:
	ldrb	w12, [x11, #10]
	cmp	w12, #32
	b.ne	LBB3_60
; %bb.28:
	mov	x12, #0                         ; =0x0
	add	x13, x11, #11
	mov	w0, #1                          ; =0x1
	mov	x14, x19
LBB3_29:                                ; =>This Inner Loop Header: Depth=1
	ldrb	w15, [x13, x12]
	ldrb	w16, [x9, x12]
	cmp	w15, w16
	b.ne	LBB3_61
; %bb.30:                               ;   in Loop: Header=BB3_29 Depth=1
	add	x12, x12, #1
	cmp	x14, x12
	b.ne	LBB3_29
; %bb.31:
	add	x12, x11, x14
	ldrb	w13, [x12, #11]
	cmp	w13, #45
	b.ne	LBB3_60
; %bb.32:
	ldrb	w13, [x12, #12]
	cmp	w13, #45
	b.ne	LBB3_60
; %bb.33:
	ldrb	w13, [x12, #13]
	cmp	w13, #45
	b.ne	LBB3_60
; %bb.34:
	ldrb	w13, [x12, #14]
	cmp	w13, #45
	b.ne	LBB3_60
; %bb.35:
	ldrb	w13, [x12, #15]
	cmp	w13, #45
	b.ne	LBB3_60
; %bb.36:
	ldrb	w12, [x12, #16]
	cmp	w12, #10
	b.ne	LBB3_60
; %bb.37:
	sub	x12, x10, x19
	sub	x20, x12, #15
	add	x13, x11, x20
	ldrb	w14, [x13]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.38:
	ldrb	w14, [x13, #1]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.39:
	ldrb	w14, [x13, #2]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.40:
	ldrb	w14, [x13, #3]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.41:
	ldrb	w14, [x13, #4]
	cmp	w14, #45
	b.ne	LBB3_60
; %bb.42:
	ldrb	w14, [x13, #5]
	cmp	w14, #69
	b.ne	LBB3_60
; %bb.43:
	ldrb	w14, [x13, #6]
	cmp	w14, #78
	b.ne	LBB3_60
; %bb.44:
	ldrb	w14, [x13, #7]
	cmp	w14, #68
	b.ne	LBB3_60
; %bb.45:
	ldrb	w13, [x13, #8]
	cmp	w13, #32
	b.ne	LBB3_60
; %bb.46:
	sub	x12, x12, #6
	mov	w0, #1                          ; =0x1
	mov	w1, #1                          ; =0x1
	subs	x12, x10, x12
	b.lo	LBB3_15
; %bb.47:
	cmp	x19, x12
	b.hi	LBB3_15
; %bb.48:
	neg	x12, x19
	add	x13, x10, x11
	sub	x13, x13, #6
	mov	w0, #1                          ; =0x1
LBB3_49:                                ; =>This Inner Loop Header: Depth=1
	ldrb	w14, [x13, x12]
	ldrb	w15, [x9], #1
	cmp	w14, w15
	b.ne	LBB3_61
; %bb.50:                               ;   in Loop: Header=BB3_49 Depth=1
	adds	x12, x12, #1
	b.lo	LBB3_49
; %bb.51:
	add	x9, x11, x10
	ldurb	w10, [x9, #-6]
	cmp	w10, #45
	b.ne	LBB3_60
; %bb.52:
	ldurb	w10, [x9, #-5]
	cmp	w10, #45
	b.ne	LBB3_60
; %bb.53:
	ldurb	w10, [x9, #-4]
	cmp	w10, #45
	b.ne	LBB3_60
; %bb.54:
	ldurb	w10, [x9, #-3]
	cmp	w10, #45
	b.ne	LBB3_60
; %bb.55:
	ldurb	w10, [x9, #-2]
	cmp	w10, #45
	b.ne	LBB3_60
; %bb.56:
	ldurb	w9, [x9, #-1]
	cmp	w9, #10
	b.ne	LBB3_60
; %bb.57:
	add	x0, sp, #24
	add	x2, x19, #17
	mov	x1, x8
	mov	x3, x20
	bl	_mk_fn28
	ldrb	w8, [sp, #24]
	cbz	w8, LBB3_62
; %bb.58:
	ldp	x3, x8, [sp, #32]
	lsr	x9, x3, #2
	add	x9, x9, x9, lsl #1
	sub	x10, x9, x8
	ldr	x9, [sp, #16]                   ; 8-byte Folded Reload
	cmp	x10, x9
	b.ls	LBB3_63
; %bb.59:
	mov	w0, #1                          ; =0x1
	mov	w1, #5                          ; =0x5
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB3_60:
	mov	x1, #0                          ; =0x0
	mov	w0, #1                          ; =0x1
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB3_61:
	mov	w1, #1                          ; =0x1
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB3_62:
	ldr	w1, [sp, #28]
	mov	w0, #1                          ; =0x1
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB3_63:
	mov	x8, x10
	sub	x0, x29, #32
	add	x1, x19, #17
	mov	x2, x20
	ldp	x4, x5, [sp, #8]                ; 16-byte Folded Reload
	mov	x19, x10
	mov	x6, x8
	bl	_mk_fn29
	mov	x1, x19
	mov	x0, #0                          ; =0x0
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_encoded_len   ; -- Begin function makoto_3pem_3pem_encoded_len
	.p2align	2
_makoto_3pem_3pem_encoded_len:          ; @makoto_3pem_3pem_encoded_len
	.cfi_startproc
; %bb.0:
	sub	x8, x0, #1
	sub	x9, x1, #1
	cmp	x8, #63
	lsr	x8, x9, #24
	ccmp	x8, #0, #0, ls
	b.eq	LBB4_2
; %bb.1:
	mov	x0, #0                          ; =0x0
	ret
LBB4_2:
	add	w8, w1, #2
	mov	w9, #43691                      ; =0xaaab
	movk	w9, #43690, lsl #16
	umull	x8, w8, w9
	lsr	x8, x8, #32
	lsl	w8, w8, #1
	and	w8, w8, #0xfffffffc
	add	x9, x8, x0, lsl #1
	add	w8, w8, #63
	lsr	w8, w8, #6
	add	x8, x9, x8
	add	x0, x8, #32
	ret
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal8,8byte_literals
	.p2align	3, 0x0                          ; -- Begin function makoto_3pem_3pem_encode
lCPI5_0:
	.byte	45                              ; 0x2d
	.byte	45                              ; 0x2d
	.byte	45                              ; 0x2d
	.byte	45                              ; 0x2d
	.byte	45                              ; 0x2d
	.byte	66                              ; 0x42
	.byte	69                              ; 0x45
	.byte	71                              ; 0x47
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_3pem_3pem_encode
	.p2align	2
_makoto_3pem_3pem_encode:               ; @makoto_3pem_3pem_encode
	.cfi_startproc
; %bb.0:
	mov	x8, x1
	mov	x9, x0
	ldr	x10, [x0, #8]
	sub	x11, x10, #1
	mov	w0, #1                          ; =0x1
	mov	w1, #1                          ; =0x1
	cmp	x11, #63
	b.hi	LBB5_16
; %bb.1:
	stp	x20, x19, [sp, #-16]!           ; 16-byte Folded Spill
	.cfi_def_cfa_offset 16
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	ldr	x9, [x9]
	ldrb	w12, [x9]
	mov	w0, #1                          ; =0x1
	cmp	w12, #45
	b.eq	LBB5_14
; %bb.2:
	sub	w12, w12, #127
	mov	w1, #1                          ; =0x1
	cmn	w12, #94
	b.lo	LBB5_15
; %bb.3:
	add	x12, x9, x10
	ldurb	w12, [x12, #-1]
	mov	w0, #1                          ; =0x1
	cmp	w12, #45
	b.eq	LBB5_14
; %bb.4:
	sub	w12, w12, #33
	mov	w1, #1                          ; =0x1
	cmp	w12, #93
	b.hi	LBB5_15
; %bb.5:
	ldp	x16, x12, [x8]
	ldp	x8, x13, [x2]
	cmp	x10, #2
	b.lo	LBB5_17
; %bb.6:
	add	x14, x9, #1
	mov	w0, #1                          ; =0x1
	b	LBB5_8
LBB5_7:                                 ;   in Loop: Header=BB5_8 Depth=1
	add	x14, x14, #1
	subs	x11, x11, #1
	b.eq	LBB5_17
LBB5_8:                                 ; =>This Inner Loop Header: Depth=1
	ldrb	w15, [x14]
	cmp	w15, #45
	b.eq	LBB5_10
; %bb.9:                                ;   in Loop: Header=BB5_8 Depth=1
	sub	w17, w15, #127
	cmn	w17, #95
	b.hi	LBB5_7
LBB5_10:                                ;   in Loop: Header=BB5_8 Depth=1
	cmp	w15, #45
	b.eq	LBB5_12
; %bb.11:                               ;   in Loop: Header=BB5_8 Depth=1
	cmp	w15, #32
	b.ne	LBB5_14
LBB5_12:                                ;   in Loop: Header=BB5_8 Depth=1
	ldurb	w15, [x14, #-1]
	cmp	w15, #45
	b.eq	LBB5_14
; %bb.13:                               ;   in Loop: Header=BB5_8 Depth=1
	sub	w15, w15, #127
	mov	w1, #1                          ; =0x1
	cmn	w15, #94
	b.hs	LBB5_7
	b	LBB5_15
LBB5_14:
	mov	w1, #1                          ; =0x1
LBB5_15:
	ldp	x20, x19, [sp], #16             ; 16-byte Folded Reload
LBB5_16:
	ret
LBB5_17:
	sub	x11, x12, #1
	lsr	x11, x11, #24
	cbnz	x11, LBB5_20
; %bb.18:
	add	w11, w12, #2
	mov	w14, #43691                     ; =0xaaab
	movk	w14, #43690, lsl #16
	umull	x11, w11, w14
	lsr	x11, x11, #32
	lsl	w11, w11, #1
	and	w11, w11, #0xfffffffc
	add	x14, x11, x10, lsl #1
	add	w11, w11, #63
	lsr	w11, w11, #6
	add	x11, x14, x11
	add	x1, x11, #32
	cmp	x1, x13
	b.ls	LBB5_21
; %bb.19:
	mov	w0, #1                          ; =0x1
	mov	w1, #5                          ; =0x5
	b	LBB5_15
LBB5_20:
	mov	w0, #1                          ; =0x1
	mov	w1, #7                          ; =0x7
	b	LBB5_15
LBB5_21:
Lloh2:
	adrp	x11, lCPI5_0@PAGE
Lloh3:
	ldr	d0, [x11, lCPI5_0@PAGEOFF]
	str	d0, [x8]
	mov	w11, #20041                     ; =0x4e49
	strh	w11, [x8, #8]
	mov	w11, #32                        ; =0x20
	strb	w11, [x8, #10]
	mov	w11, #11                        ; =0xb
	mov	x13, x10
	mov	x14, x9
	b	LBB5_23
LBB5_22:                                ;   in Loop: Header=BB5_23 Depth=1
	add	x14, x14, #1
	subs	x13, x13, #1
	b.eq	LBB5_25
LBB5_23:                                ; =>This Inner Loop Header: Depth=1
	cmp	x11, x1
	b.hs	LBB5_22
; %bb.24:                               ;   in Loop: Header=BB5_23 Depth=1
	ldrb	w15, [x14]
	strb	w15, [x8, x11]
	add	x11, x11, #1
	b	LBB5_22
LBB5_25:
	cmp	x11, x1
	b.hs	LBB5_32
; %bb.26:
	mov	w13, #45                        ; =0x2d
	strb	w13, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_33
LBB5_27:
	cmp	x11, x1
	b.hs	LBB5_34
LBB5_28:
	mov	w13, #45                        ; =0x2d
	strb	w13, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_35
LBB5_29:
	cmp	x11, x1
	b.hs	LBB5_36
LBB5_30:
	mov	w13, #45                        ; =0x2d
	strb	w13, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_37
LBB5_31:
	cbnz	x12, LBB5_38
	b	LBB5_89
LBB5_32:
	cmp	x11, x1
	b.hs	LBB5_27
LBB5_33:
	mov	w13, #45                        ; =0x2d
	strb	w13, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_28
LBB5_34:
	cmp	x11, x1
	b.hs	LBB5_29
LBB5_35:
	mov	w13, #45                        ; =0x2d
	strb	w13, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_30
LBB5_36:
	cmp	x11, x1
	b.hs	LBB5_31
LBB5_37:
	mov	w13, #10                        ; =0xa
	strb	w13, [x8, x11]
	add	x11, x11, #1
	cbz	x12, LBB5_89
LBB5_38:
	mov	x13, #0                         ; =0x0
	add	x14, x12, #2
	mov	x15, #-6148914691236517206      ; =0xaaaaaaaaaaaaaaaa
	movk	x15, #43691
	umulh	x14, x14, x15
	lsr	x14, x14, #1
	cmp	x14, #1
	csinc	x15, x14, xzr, hi
	add	x16, x16, #2
	mov	w17, #2                         ; =0x2
	mov	w0, #47                         ; =0x2f
	mov	w2, #43                         ; =0x2b
	mov	w3, #10                         ; =0xa
	b	LBB5_40
LBB5_39:                                ;   in Loop: Header=BB5_40 Depth=1
	add	x13, x13, #1
	add	x16, x16, #3
	add	x17, x17, #3
	cmp	x15, x13
	b.eq	LBB5_86
LBB5_40:                                ; =>This Inner Loop Header: Depth=1
	sub	x4, x17, #2
	cmp	x4, x12
	b.hs	LBB5_46
; %bb.41:                               ;   in Loop: Header=BB5_40 Depth=1
	ldurb	w6, [x16, #-2]
	sub	x19, x17, #1
	cmp	x19, x12
	b.lo	LBB5_47
LBB5_42:                                ;   in Loop: Header=BB5_40 Depth=1
	mov	w7, #0                          ; =0x0
	cmp	x17, x12
	b.lo	LBB5_48
LBB5_43:                                ;   in Loop: Header=BB5_40 Depth=1
	mov	w5, #0                          ; =0x0
	lsr	w4, w6, #2
	cmp	w6, #103
	b.ls	LBB5_49
LBB5_44:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w6, #207
	b.hi	LBB5_60
; %bb.45:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w4, w4, #71
	b	LBB5_50
LBB5_46:                                ;   in Loop: Header=BB5_40 Depth=1
	mov	w6, #0                          ; =0x0
	sub	x19, x17, #1
	cmp	x19, x12
	b.hs	LBB5_42
LBB5_47:                                ;   in Loop: Header=BB5_40 Depth=1
	ldurb	w7, [x16, #-1]
	cmp	x17, x12
	b.hs	LBB5_43
LBB5_48:                                ;   in Loop: Header=BB5_40 Depth=1
	ldrb	w5, [x16]
	lsr	w4, w6, #2
	cmp	w6, #103
	b.hi	LBB5_44
LBB5_49:                                ;   in Loop: Header=BB5_40 Depth=1
	add	w4, w4, #65
LBB5_50:                                ;   in Loop: Header=BB5_40 Depth=1
	lsr	w20, w7, #4
	bfi	w20, w6, #4, #2
	cmp	w20, #25
	b.hi	LBB5_55
; %bb.51:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w6, w20, #65
	cmp	x19, x12
	b.hs	LBB5_57
LBB5_52:                                ;   in Loop: Header=BB5_40 Depth=1
	lsr	w19, w5, #6
	bfi	w19, w7, #2, #4
	cmp	w19, #25
	b.hi	LBB5_62
; %bb.53:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w7, w19, #65
	cmp	x17, x12
	b.lo	LBB5_58
LBB5_54:                                ;   in Loop: Header=BB5_40 Depth=1
	mov	w5, #61                         ; =0x3d
	cmp	x11, x1
	b.lo	LBB5_80
	b	LBB5_74
LBB5_55:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w20, #51
	b.hi	LBB5_64
; %bb.56:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w6, w20, #71
	cmp	x19, x12
	b.lo	LBB5_52
LBB5_57:                                ;   in Loop: Header=BB5_40 Depth=1
	mov	w7, #61                         ; =0x3d
	cmp	x17, x12
	b.hs	LBB5_54
LBB5_58:                                ;   in Loop: Header=BB5_40 Depth=1
	and	w5, w5, #0x3f
	cmp	w5, #25
	b.hi	LBB5_66
; %bb.59:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w5, w5, #65
	cmp	x11, x1
	b.lo	LBB5_80
	b	LBB5_74
LBB5_60:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w6, #247
	b.hi	LBB5_68
; %bb.61:                               ;   in Loop: Header=BB5_40 Depth=1
	sub	w4, w4, #4
	b	LBB5_50
LBB5_62:                                ;   in Loop: Header=BB5_40 Depth=1
	ubfiz	w7, w7, #2, #4
	cmp	w7, #51
	b.hi	LBB5_69
; %bb.63:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w7, w19, #71
	cmp	x17, x12
	b.hs	LBB5_54
	b	LBB5_58
LBB5_64:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w20, #61
	b.hi	LBB5_71
; %bb.65:                               ;   in Loop: Header=BB5_40 Depth=1
	sub	w6, w20, #4
	cmp	x19, x12
	b.lo	LBB5_52
	b	LBB5_57
LBB5_66:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w5, #51
	b.hi	LBB5_72
; %bb.67:                               ;   in Loop: Header=BB5_40 Depth=1
	add	w5, w5, #71
	cmp	x11, x1
	b.lo	LBB5_80
	b	LBB5_74
LBB5_68:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w4, #62
	csel	w4, w2, w0, eq
	b	LBB5_50
LBB5_69:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w19, #61
	b.hi	LBB5_78
; %bb.70:                               ;   in Loop: Header=BB5_40 Depth=1
	sub	w7, w19, #4
	cmp	x17, x12
	b.lo	LBB5_58
	b	LBB5_54
LBB5_71:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w20, #62
	csel	w6, w2, w0, eq
	cmp	x19, x12
	b.hs	LBB5_57
	b	LBB5_52
LBB5_72:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w5, #61
	b.hi	LBB5_79
; %bb.73:                               ;   in Loop: Header=BB5_40 Depth=1
	sub	w5, w5, #4
	cmp	x11, x1
	b.lo	LBB5_80
LBB5_74:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	x11, x1
	b.hs	LBB5_81
LBB5_75:                                ;   in Loop: Header=BB5_40 Depth=1
	strb	w6, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_82
LBB5_76:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	x11, x1
	b.hs	LBB5_83
LBB5_77:                                ;   in Loop: Header=BB5_40 Depth=1
	strb	w5, [x8, x11]
	add	x11, x11, #1
	mvn	w4, w13
	tst	x4, #0xf
	b.eq	LBB5_84
	b	LBB5_39
LBB5_78:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w19, #62
	csel	w7, w2, w0, eq
	cmp	x17, x12
	b.hs	LBB5_54
	b	LBB5_58
LBB5_79:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	w5, #62
	csel	w5, w2, w0, eq
	cmp	x11, x1
	b.hs	LBB5_74
LBB5_80:                                ;   in Loop: Header=BB5_40 Depth=1
	strb	w4, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_75
LBB5_81:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	x11, x1
	b.hs	LBB5_76
LBB5_82:                                ;   in Loop: Header=BB5_40 Depth=1
	strb	w7, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_77
LBB5_83:                                ;   in Loop: Header=BB5_40 Depth=1
	mvn	w4, w13
	tst	x4, #0xf
	b.ne	LBB5_39
LBB5_84:                                ;   in Loop: Header=BB5_40 Depth=1
	cmp	x11, x1
	b.hs	LBB5_39
; %bb.85:                               ;   in Loop: Header=BB5_40 Depth=1
	strb	w3, [x8, x11]
	add	x11, x11, #1
	b	LBB5_39
LBB5_86:
	tst	x14, #0xf
	b.eq	LBB5_89
; %bb.87:
	cmp	x11, x1
	b.hs	LBB5_89
; %bb.88:
	mov	w12, #10                        ; =0xa
	strb	w12, [x8, x11]
	add	x11, x11, #1
LBB5_89:
	cmp	x11, x1
	b.hs	LBB5_98
; %bb.90:
	mov	w12, #45                        ; =0x2d
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_99
LBB5_91:
	cmp	x11, x1
	b.hs	LBB5_100
LBB5_92:
	mov	w12, #45                        ; =0x2d
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_101
LBB5_93:
	cmp	x11, x1
	b.hs	LBB5_102
LBB5_94:
	mov	w12, #45                        ; =0x2d
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_103
LBB5_95:
	cmp	x11, x1
	b.hs	LBB5_104
LBB5_96:
	mov	w12, #78                        ; =0x4e
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_105
LBB5_97:
	cmp	x11, x1
	b.hs	LBB5_108
	b	LBB5_106
LBB5_98:
	cmp	x11, x1
	b.hs	LBB5_91
LBB5_99:
	mov	w12, #45                        ; =0x2d
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_92
LBB5_100:
	cmp	x11, x1
	b.hs	LBB5_93
LBB5_101:
	mov	w12, #45                        ; =0x2d
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_94
LBB5_102:
	cmp	x11, x1
	b.hs	LBB5_95
LBB5_103:
	mov	w12, #69                        ; =0x45
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_96
LBB5_104:
	cmp	x11, x1
	b.hs	LBB5_97
LBB5_105:
	mov	w12, #68                        ; =0x44
	strb	w12, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.hs	LBB5_108
LBB5_106:
	mov	w12, #32                        ; =0x20
	strb	w12, [x8, x11]
	add	x11, x11, #1
	b	LBB5_108
LBB5_107:                               ;   in Loop: Header=BB5_108 Depth=1
	add	x9, x9, #1
	subs	x10, x10, #1
	b.eq	LBB5_110
LBB5_108:                               ; =>This Inner Loop Header: Depth=1
	cmp	x11, x1
	b.hs	LBB5_107
; %bb.109:                              ;   in Loop: Header=BB5_108 Depth=1
	ldrb	w12, [x9]
	strb	w12, [x8, x11]
	add	x11, x11, #1
	b	LBB5_107
LBB5_110:
	cmp	x11, x1
	b.hs	LBB5_117
; %bb.111:
	mov	w9, #45                         ; =0x2d
	strb	w9, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_118
LBB5_112:
	cmp	x11, x1
	b.hs	LBB5_119
LBB5_113:
	mov	w9, #45                         ; =0x2d
	strb	w9, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_120
LBB5_114:
	cmp	x11, x1
	b.hs	LBB5_121
LBB5_115:
	mov	w9, #45                         ; =0x2d
	strb	w9, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_122
LBB5_116:
	mov	x0, #0                          ; =0x0
	b	LBB5_15
LBB5_117:
	cmp	x11, x1
	b.hs	LBB5_112
LBB5_118:
	mov	w9, #45                         ; =0x2d
	strb	w9, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_113
LBB5_119:
	cmp	x11, x1
	b.hs	LBB5_114
LBB5_120:
	mov	w9, #45                         ; =0x2d
	strb	w9, [x8, x11]
	add	x11, x11, #1
	cmp	x11, x1
	b.lo	LBB5_115
LBB5_121:
	cmp	x11, x1
	b.hs	LBB5_116
LBB5_122:
	mov	x0, #0                          ; =0x0
	mov	w9, #10                         ; =0xa
	strb	w9, [x8, x11]
	b	LBB5_15
	.loh AdrpLdr	Lloh2, Lloh3
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_read_tlv      ; -- Begin function makoto_3pem_3pem_read_tlv
	.p2align	2
_makoto_3pem_3pem_read_tlv:             ; @makoto_3pem_3pem_read_tlv
	.cfi_startproc
; %bb.0:
	subs	x15, x2, x1
	b.ls	LBB6_17
; %bb.1:
	ldr	x11, [x0, #8]
	cmp	x2, x11
	b.hi	LBB6_17
; %bb.2:
	cmp	x15, #1
	b.ls	LBB6_17
; %bb.3:
	ldr	x12, [x0]
	add	x10, x12, x1
	ldrb	w9, [x10]
	mov	w13, #31                        ; =0x1f
	bics	wzr, w13, w9
	b.eq	LBB6_17
; %bb.4:
	ldrsb	w13, [x10, #1]
	add	x10, x1, #2
	and	x14, x13, #0xff
	tbnz	w13, #31, LBB6_7
; %bb.5:
	sub	x11, x2, x10
	cmp	x14, x11
	b.hi	LBB6_17
LBB6_6:
	mov	w11, #1                         ; =0x1
	strb	w11, [x8]
	add	x11, x10, x14
	strb	w9, [x8, #1]
	stur	wzr, [x8, #2]
	strh	wzr, [x8, #6]
	stp	x10, x11, [x8, #8]
	ret
LBB6_7:
	and	x13, x14, #0x7f
	sub	x14, x13, #1
	sub	x15, x15, #2
	cmp	x15, x13
	ccmp	x14, #4, #2, hs
	b.hs	LBB6_17
; %bb.8:
	mov	x14, x10
	cmp	x10, x11
	b.lo	LBB6_10
; %bb.9:
	udiv	x14, x10, x11
	msub	x14, x14, x11, x10
LBB6_10:
	ldrb	w14, [x12, x14]
	cbz	w14, LBB6_17
; %bb.11:
	mov	x14, #0                         ; =0x0
	mov	x15, x10
	mov	x16, x13
	b	LBB6_13
LBB6_12:                                ;   in Loop: Header=BB6_13 Depth=1
	lsl	x14, x14, #8
	ldrb	w17, [x12, x17]
	orr	x14, x14, x17
	add	x15, x15, #1
	subs	x16, x16, #1
	b.eq	LBB6_15
LBB6_13:                                ; =>This Inner Loop Header: Depth=1
	mov	x17, x15
	cmp	x15, x11
	b.lo	LBB6_12
; %bb.14:                               ;   in Loop: Header=BB6_13 Depth=1
	udiv	x17, x15, x11
	msub	x17, x17, x11, x15
	b	LBB6_12
LBB6_15:
	cmp	x14, #127
	b.ls	LBB6_17
; %bb.16:
	add	x10, x13, x10
	sub	x11, x2, x10
	cmp	x14, x11
	b.ls	LBB6_6
LBB6_17:
	stp	xzr, xzr, [x8]
	str	xzr, [x8, #16]
	ret
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn9
_mk_fn9:                                ; @mk_fn9
	.cfi_startproc
; %bb.0:
	cmp	x4, x2
	b.hi	LBB7_19
; %bb.1:
	subs	x12, x4, x3
	b.ls	LBB7_19
; %bb.2:
	cmp	x12, #1
	b.ls	LBB7_19
; %bb.3:
	ldrb	w8, [x1, x3]
	mov	w9, #31                         ; =0x1f
	bics	wzr, w9, w8
	b.eq	LBB7_19
; %bb.4:
	add	x9, x3, #1
	cmp	x9, x2
	b.lo	LBB7_6
; %bb.5:
	udiv	x10, x9, x2
	msub	x9, x10, x2, x9
LBB7_6:
	ldrsb	w10, [x1, x9]
	add	x9, x3, #2
	and	x11, x10, #0xff
	tbnz	w10, #31, LBB7_9
; %bb.7:
	sub	x10, x4, x9
	cmp	x11, x10
	b.hi	LBB7_19
LBB7_8:
	mov	w10, #1                         ; =0x1
	strb	w10, [x0]
	add	x10, x9, x11
	strb	w8, [x0, #1]
	stur	wzr, [x0, #2]
	strh	wzr, [x0, #6]
	stp	x9, x10, [x0, #8]
	ret
LBB7_9:
	and	x10, x11, #0x7f
	sub	x11, x10, #1
	sub	x12, x12, #2
	cmp	x12, x10
	ccmp	x11, #4, #2, hs
	b.hs	LBB7_19
; %bb.10:
	mov	x11, x9
	cmp	x9, x2
	b.lo	LBB7_12
; %bb.11:
	udiv	x11, x9, x2
	msub	x11, x11, x2, x9
LBB7_12:
	ldrb	w11, [x1, x11]
	cbz	w11, LBB7_19
; %bb.13:
	mov	x11, #0                         ; =0x0
	mov	x12, x10
	mov	x13, x9
	b	LBB7_15
LBB7_14:                                ;   in Loop: Header=BB7_15 Depth=1
	lsl	x11, x11, #8
	ldrb	w14, [x1, x14]
	orr	x11, x11, x14
	add	x13, x13, #1
	subs	x12, x12, #1
	b.eq	LBB7_17
LBB7_15:                                ; =>This Inner Loop Header: Depth=1
	mov	x14, x13
	cmp	x13, x2
	b.lo	LBB7_14
; %bb.16:                               ;   in Loop: Header=BB7_15 Depth=1
	udiv	x14, x13, x2
	msub	x14, x14, x2, x13
	b	LBB7_14
LBB7_17:
	cmp	x11, #127
	b.ls	LBB7_19
; %bb.18:
	add	x9, x10, x9
	sub	x10, x4, x9
	cmp	x11, x10
	b.ls	LBB7_8
LBB7_19:
	stp	xzr, xzr, [x0]
	str	xzr, [x0, #16]
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_ed25519_public ; -- Begin function makoto_3pem_3pem_ed25519_public
	.p2align	2
_makoto_3pem_3pem_ed25519_public:       ; @makoto_3pem_3pem_ed25519_public
	.cfi_startproc
; %bb.0:
	b	_mk_fn10
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn10
_mk_fn10:                               ; @mk_fn10
	.cfi_startproc
; %bb.0:
	ldr	x8, [x0, #8]
	cmp	x8, #44
	b.ne	LBB9_14
; %bb.1:
	ldr	x8, [x0]
	ldrb	w9, [x8]
	cmp	w9, #48
	b.ne	LBB9_13
; %bb.2:
	ldrb	w9, [x8, #1]
	cmp	w9, #42
	b.ne	LBB9_13
; %bb.3:
	ldrb	w9, [x8, #2]
	cmp	w9, #48
	b.ne	LBB9_13
; %bb.4:
	ldrb	w9, [x8, #3]
	cmp	w9, #5
	b.ne	LBB9_13
; %bb.5:
	ldrb	w9, [x8, #4]
	cmp	w9, #6
	b.ne	LBB9_13
; %bb.6:
	ldrb	w9, [x8, #5]
	cmp	w9, #3
	b.ne	LBB9_13
; %bb.7:
	ldrb	w9, [x8, #6]
	cmp	w9, #43
	b.ne	LBB9_13
; %bb.8:
	ldrb	w9, [x8, #7]
	cmp	w9, #101
	b.ne	LBB9_13
; %bb.9:
	ldrb	w9, [x8, #8]
	cmp	w9, #112
	b.ne	LBB9_13
; %bb.10:
	ldrb	w9, [x8, #9]
	cmp	w9, #3
	b.ne	LBB9_13
; %bb.11:
	ldrb	w9, [x8, #10]
	cmp	w9, #33
	b.ne	LBB9_13
; %bb.12:
	ldrb	w9, [x8, #11]
	cbz	w9, LBB9_15
LBB9_13:
	mov	w1, #9                          ; =0x9
	mov	w0, #1                          ; =0x1
	ret
LBB9_14:
	mov	w1, #7                          ; =0x7
	mov	w0, #1                          ; =0x1
	ret
LBB9_15:
	ldr	x9, [x1, #8]
	cmp	x9, #32
	b.hs	LBB9_17
; %bb.16:
	mov	w1, #5                          ; =0x5
	mov	w0, #1                          ; =0x1
	ret
LBB9_17:
	mov	x0, #0                          ; =0x0
	ldr	x9, [x1]
	ldrb	w10, [x8, #12]
	strb	w10, [x9]
	ldrb	w10, [x8, #13]
	strb	w10, [x9, #1]
	ldrb	w10, [x8, #14]
	strb	w10, [x9, #2]
	ldrb	w10, [x8, #15]
	strb	w10, [x9, #3]
	ldrb	w10, [x8, #16]
	strb	w10, [x9, #4]
	ldrb	w10, [x8, #17]
	strb	w10, [x9, #5]
	ldrb	w10, [x8, #18]
	strb	w10, [x9, #6]
	ldrb	w10, [x8, #19]
	strb	w10, [x9, #7]
	ldrb	w10, [x8, #20]
	strb	w10, [x9, #8]
	ldrb	w10, [x8, #21]
	strb	w10, [x9, #9]
	ldrb	w10, [x8, #22]
	strb	w10, [x9, #10]
	ldrb	w10, [x8, #23]
	strb	w10, [x9, #11]
	ldrb	w10, [x8, #24]
	strb	w10, [x9, #12]
	ldrb	w10, [x8, #25]
	strb	w10, [x9, #13]
	ldrb	w10, [x8, #26]
	strb	w10, [x9, #14]
	ldrb	w10, [x8, #27]
	strb	w10, [x9, #15]
	ldrb	w10, [x8, #28]
	strb	w10, [x9, #16]
	ldrb	w10, [x8, #29]
	strb	w10, [x9, #17]
	ldrb	w10, [x8, #30]
	strb	w10, [x9, #18]
	ldrb	w10, [x8, #31]
	strb	w10, [x9, #19]
	ldrb	w10, [x8, #32]
	strb	w10, [x9, #20]
	ldrb	w10, [x8, #33]
	strb	w10, [x9, #21]
	ldrb	w10, [x8, #34]
	strb	w10, [x9, #22]
	ldrb	w10, [x8, #35]
	strb	w10, [x9, #23]
	ldrb	w10, [x8, #36]
	strb	w10, [x9, #24]
	ldrb	w10, [x8, #37]
	strb	w10, [x9, #25]
	ldrb	w10, [x8, #38]
	strb	w10, [x9, #26]
	ldrb	w10, [x8, #39]
	strb	w10, [x9, #27]
	ldrb	w10, [x8, #40]
	strb	w10, [x9, #28]
	ldrb	w10, [x8, #41]
	strb	w10, [x9, #29]
	ldrb	w10, [x8, #42]
	strb	w10, [x9, #30]
	ldrb	w8, [x8, #43]
	strb	w8, [x9, #31]
	mov	w1, #32                         ; =0x20
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_ed25519_private ; -- Begin function makoto_3pem_3pem_ed25519_private
	.p2align	2
_makoto_3pem_3pem_ed25519_private:      ; @makoto_3pem_3pem_ed25519_private
	.cfi_startproc
; %bb.0:
	b	_mk_fn11
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn11
_mk_fn11:                               ; @mk_fn11
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #160
	stp	x28, x27, [sp, #64]             ; 16-byte Folded Spill
	stp	x26, x25, [sp, #80]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #96]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #112]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #128]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #144]            ; 16-byte Folded Spill
	.cfi_def_cfa_offset 160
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
	ldp	x8, x11, [x0]
	ldp	x9, x10, [x1]
	cmp	x11, #48
	b.eq	LBB11_22
; %bb.1:
	cmp	x11, #83
	b.ne	LBB11_41
; %bb.2:
	ldrb	w11, [x8]
	cmp	w11, #48
	b.ne	LBB11_40
; %bb.3:
	ldrb	w11, [x8, #1]
	cmp	w11, #81
	b.ne	LBB11_40
; %bb.4:
	ldrb	w11, [x8, #2]
	cmp	w11, #2
	b.ne	LBB11_40
; %bb.5:
	ldrb	w11, [x8, #3]
	cmp	w11, #1
	b.ne	LBB11_40
; %bb.6:
	ldrb	w11, [x8, #4]
	cmp	w11, #1
	b.ne	LBB11_40
; %bb.7:
	ldrb	w11, [x8, #5]
	cmp	w11, #48
	b.ne	LBB11_40
; %bb.8:
	ldrb	w11, [x8, #6]
	cmp	w11, #5
	b.ne	LBB11_40
; %bb.9:
	ldrb	w11, [x8, #7]
	cmp	w11, #6
	b.ne	LBB11_40
; %bb.10:
	ldrb	w11, [x8, #8]
	cmp	w11, #3
	b.ne	LBB11_40
; %bb.11:
	ldrb	w11, [x8, #9]
	cmp	w11, #43
	b.ne	LBB11_40
; %bb.12:
	ldrb	w11, [x8, #10]
	cmp	w11, #101
	b.ne	LBB11_40
; %bb.13:
	ldrb	w11, [x8, #11]
	cmp	w11, #112
	b.ne	LBB11_40
; %bb.14:
	ldrb	w11, [x8, #12]
	cmp	w11, #4
	b.ne	LBB11_40
; %bb.15:
	ldrb	w11, [x8, #13]
	cmp	w11, #34
	b.ne	LBB11_40
; %bb.16:
	ldrb	w11, [x8, #14]
	cmp	w11, #4
	b.ne	LBB11_40
; %bb.17:
	ldrb	w11, [x8, #15]
	cmp	w11, #32
	b.ne	LBB11_40
; %bb.18:
	ldrb	w11, [x8, #48]
	cmp	w11, #129
	b.ne	LBB11_21
; %bb.19:
	ldrb	w11, [x8, #49]
	cmp	w11, #33
	b.ne	LBB11_21
; %bb.20:
	ldrb	w11, [x8, #50]
	cbz	w11, LBB11_46
LBB11_21:
	mov	w1, #11                         ; =0xb
	b	LBB11_42
LBB11_22:
	ldrb	w11, [x8]
	cmp	w11, #48
	b.ne	LBB11_40
; %bb.23:
	ldrb	w11, [x8, #1]
	cmp	w11, #46
	b.ne	LBB11_40
; %bb.24:
	ldrb	w11, [x8, #2]
	cmp	w11, #2
	b.ne	LBB11_40
; %bb.25:
	ldrb	w11, [x8, #3]
	cmp	w11, #1
	b.ne	LBB11_40
; %bb.26:
	ldrb	w11, [x8, #4]
	cbnz	w11, LBB11_40
; %bb.27:
	ldrb	w11, [x8, #5]
	cmp	w11, #48
	b.ne	LBB11_40
; %bb.28:
	ldrb	w11, [x8, #6]
	cmp	w11, #5
	b.ne	LBB11_40
; %bb.29:
	ldrb	w11, [x8, #7]
	cmp	w11, #6
	b.ne	LBB11_40
; %bb.30:
	ldrb	w11, [x8, #8]
	cmp	w11, #3
	b.ne	LBB11_40
; %bb.31:
	ldrb	w11, [x8, #9]
	cmp	w11, #43
	b.ne	LBB11_40
; %bb.32:
	ldrb	w11, [x8, #10]
	cmp	w11, #101
	b.ne	LBB11_40
; %bb.33:
	ldrb	w11, [x8, #11]
	cmp	w11, #112
	b.ne	LBB11_40
; %bb.34:
	ldrb	w11, [x8, #12]
	cmp	w11, #4
	b.ne	LBB11_40
; %bb.35:
	ldrb	w11, [x8, #13]
	cmp	w11, #34
	b.ne	LBB11_40
; %bb.36:
	ldrb	w11, [x8, #14]
	cmp	w11, #4
	b.ne	LBB11_40
; %bb.37:
	ldrb	w11, [x8, #15]
	cmp	w11, #32
	b.ne	LBB11_40
; %bb.38:
	cmp	x10, #32
	b.hs	LBB11_44
; %bb.39:
	mov	w1, #5                          ; =0x5
	b	LBB11_42
LBB11_40:
	mov	w1, #9                          ; =0x9
	b	LBB11_42
LBB11_41:
	mov	w1, #7                          ; =0x7
LBB11_42:
	mov	w0, #1                          ; =0x1
LBB11_43:
	ldp	x29, x30, [sp, #144]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #128]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #112]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #96]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #80]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #160
	ret
LBB11_44:
	mov	x1, #0                          ; =0x0
	mov	w10, #47                        ; =0x2f
	str	x10, [sp, #56]                  ; 8-byte Folded Spill
	mov	w10, #46                        ; =0x2e
	str	x10, [sp, #48]                  ; 8-byte Folded Spill
	mov	w10, #45                        ; =0x2d
	str	x10, [sp, #40]                  ; 8-byte Folded Spill
	mov	w10, #44                        ; =0x2c
	str	x10, [sp, #32]                  ; 8-byte Folded Spill
	mov	w10, #43                        ; =0x2b
	str	x10, [sp, #24]                  ; 8-byte Folded Spill
	mov	w10, #42                        ; =0x2a
	str	x10, [sp, #16]                  ; 8-byte Folded Spill
	mov	w10, #41                        ; =0x29
	str	x10, [sp, #8]                   ; 8-byte Folded Spill
	mov	w17, #40                        ; =0x28
	mov	w2, #39                         ; =0x27
	mov	w3, #38                         ; =0x26
	mov	w4, #37                         ; =0x25
	mov	w5, #36                         ; =0x24
	mov	w6, #35                         ; =0x23
	mov	w7, #34                         ; =0x22
	mov	w19, #33                        ; =0x21
	mov	w20, #32                        ; =0x20
	mov	w21, #31                        ; =0x1f
	mov	w22, #30                        ; =0x1e
	mov	w23, #29                        ; =0x1d
	mov	w24, #28                        ; =0x1c
	mov	w25, #27                        ; =0x1b
	mov	w26, #26                        ; =0x1a
	mov	w27, #25                        ; =0x19
	mov	w28, #24                        ; =0x18
	mov	w30, #23                        ; =0x17
	mov	w10, #22                        ; =0x16
	mov	w11, #21                        ; =0x15
	mov	w12, #20                        ; =0x14
	mov	w13, #19                        ; =0x13
	mov	w14, #18                        ; =0x12
	mov	w15, #17                        ; =0x11
	mov	w16, #16                        ; =0x10
LBB11_45:
	mov	x0, #0                          ; =0x0
	ldrb	w16, [x8, x16]
	strb	w16, [x9]
	ldrb	w15, [x8, x15]
	strb	w15, [x9, #1]
	ldrb	w14, [x8, x14]
	strb	w14, [x9, #2]
	ldrb	w13, [x8, x13]
	strb	w13, [x9, #3]
	ldrb	w12, [x8, x12]
	strb	w12, [x9, #4]
	ldrb	w11, [x8, x11]
	strb	w11, [x9, #5]
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #6]
	ldrb	w10, [x8, x30]
	strb	w10, [x9, #7]
	ldrb	w10, [x8, x28]
	strb	w10, [x9, #8]
	ldrb	w10, [x8, x27]
	strb	w10, [x9, #9]
	ldrb	w10, [x8, x26]
	strb	w10, [x9, #10]
	ldrb	w10, [x8, x25]
	strb	w10, [x9, #11]
	ldrb	w10, [x8, x24]
	strb	w10, [x9, #12]
	ldrb	w10, [x8, x23]
	strb	w10, [x9, #13]
	ldrb	w10, [x8, x22]
	strb	w10, [x9, #14]
	ldrb	w10, [x8, x21]
	strb	w10, [x9, #15]
	ldrb	w10, [x8, x20]
	strb	w10, [x9, #16]
	ldrb	w10, [x8, x19]
	strb	w10, [x9, #17]
	ldrb	w10, [x8, x7]
	strb	w10, [x9, #18]
	ldrb	w10, [x8, x6]
	strb	w10, [x9, #19]
	ldrb	w10, [x8, x5]
	strb	w10, [x9, #20]
	ldrb	w10, [x8, x4]
	strb	w10, [x9, #21]
	ldrb	w10, [x8, x3]
	strb	w10, [x9, #22]
	ldrb	w10, [x8, x2]
	strb	w10, [x9, #23]
	ldrb	w10, [x8, x17]
	strb	w10, [x9, #24]
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #25]
	ldr	x10, [sp, #16]                  ; 8-byte Folded Reload
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #26]
	ldr	x10, [sp, #24]                  ; 8-byte Folded Reload
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #27]
	ldr	x10, [sp, #32]                  ; 8-byte Folded Reload
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #28]
	ldr	x10, [sp, #40]                  ; 8-byte Folded Reload
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #29]
	ldr	x10, [sp, #48]                  ; 8-byte Folded Reload
	ldrb	w10, [x8, x10]
	strb	w10, [x9, #30]
	ldr	x10, [sp, #56]                  ; 8-byte Folded Reload
	ldrb	w8, [x8, x10]
	strb	w8, [x9, #31]
	b	LBB11_43
LBB11_46:
	mov	w1, #5                          ; =0x5
	mov	w0, #1                          ; =0x1
	cmp	x10, #32
	b.lo	LBB11_43
; %bb.47:
	ldr	x10, [x2, #8]
	cmp	x10, #32
	b.lo	LBB11_43
; %bb.48:
	ldr	x0, [x2]
	ldrb	w10, [x8, #16]
	strb	w10, [x9]
	ldrb	w10, [x8, #17]
	strb	w10, [x9, #1]
	ldrb	w10, [x8, #18]
	strb	w10, [x9, #2]
	ldrb	w10, [x8, #19]
	strb	w10, [x9, #3]
	ldrb	w10, [x8, #20]
	strb	w10, [x9, #4]
	ldrb	w10, [x8, #21]
	strb	w10, [x9, #5]
	ldrb	w10, [x8, #22]
	strb	w10, [x9, #6]
	ldrb	w10, [x8, #23]
	strb	w10, [x9, #7]
	ldrb	w10, [x8, #24]
	strb	w10, [x9, #8]
	ldrb	w10, [x8, #25]
	strb	w10, [x9, #9]
	ldrb	w10, [x8, #26]
	strb	w10, [x9, #10]
	ldrb	w10, [x8, #27]
	strb	w10, [x9, #11]
	ldrb	w10, [x8, #28]
	strb	w10, [x9, #12]
	ldrb	w10, [x8, #29]
	strb	w10, [x9, #13]
	ldrb	w10, [x8, #30]
	strb	w10, [x9, #14]
	ldrb	w10, [x8, #31]
	strb	w10, [x9, #15]
	ldrb	w10, [x8, #32]
	strb	w10, [x9, #16]
	ldrb	w10, [x8, #33]
	strb	w10, [x9, #17]
	ldrb	w10, [x8, #34]
	strb	w10, [x9, #18]
	ldrb	w10, [x8, #35]
	strb	w10, [x9, #19]
	ldrb	w10, [x8, #36]
	strb	w10, [x9, #20]
	ldrb	w10, [x8, #37]
	strb	w10, [x9, #21]
	ldrb	w10, [x8, #38]
	strb	w10, [x9, #22]
	ldrb	w10, [x8, #39]
	strb	w10, [x9, #23]
	ldrb	w10, [x8, #40]
	strb	w10, [x9, #24]
	ldrb	w10, [x8, #41]
	strb	w10, [x9, #25]
	ldrb	w10, [x8, #42]
	strb	w10, [x9, #26]
	ldrb	w10, [x8, #43]
	strb	w10, [x9, #27]
	ldrb	w10, [x8, #44]
	strb	w10, [x9, #28]
	ldrb	w10, [x8, #45]
	strb	w10, [x9, #29]
	mov	w1, #32                         ; =0x20
	mov	w10, #82                        ; =0x52
	str	x10, [sp, #56]                  ; 8-byte Folded Spill
	mov	w10, #81                        ; =0x51
	str	x10, [sp, #48]                  ; 8-byte Folded Spill
	mov	w10, #80                        ; =0x50
	str	x10, [sp, #40]                  ; 8-byte Folded Spill
	mov	w10, #79                        ; =0x4f
	str	x10, [sp, #32]                  ; 8-byte Folded Spill
	mov	w10, #78                        ; =0x4e
	str	x10, [sp, #24]                  ; 8-byte Folded Spill
	mov	w10, #77                        ; =0x4d
	str	x10, [sp, #16]                  ; 8-byte Folded Spill
	mov	w10, #76                        ; =0x4c
	str	x10, [sp, #8]                   ; 8-byte Folded Spill
	mov	w17, #75                        ; =0x4b
	mov	w2, #74                         ; =0x4a
	ldrb	w10, [x8, #46]
	mov	w3, #73                         ; =0x49
	mov	w4, #72                         ; =0x48
	mov	w5, #71                         ; =0x47
	mov	w6, #70                         ; =0x46
	strb	w10, [x9, #30]
	mov	w7, #69                         ; =0x45
	mov	w19, #68                        ; =0x44
	mov	w20, #67                        ; =0x43
	mov	w21, #66                        ; =0x42
	mov	w22, #65                        ; =0x41
	mov	w23, #64                        ; =0x40
	mov	w24, #63                        ; =0x3f
	mov	w25, #62                        ; =0x3e
	mov	w26, #61                        ; =0x3d
	mov	w27, #60                        ; =0x3c
	mov	w28, #59                        ; =0x3b
	mov	w30, #58                        ; =0x3a
	ldrb	w10, [x8, #47]
	strb	w10, [x9, #31]
	mov	w10, #57                        ; =0x39
	mov	w11, #56                        ; =0x38
	mov	w12, #55                        ; =0x37
	mov	w13, #54                        ; =0x36
	mov	x9, x0
	mov	w14, #53                        ; =0x35
	mov	w15, #52                        ; =0x34
	mov	w16, #51                        ; =0x33
	b	LBB11_45
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_p256_public   ; -- Begin function makoto_3pem_3pem_p256_public
	.p2align	2
_makoto_3pem_3pem_p256_public:          ; @makoto_3pem_3pem_p256_public
	.cfi_startproc
; %bb.0:
	b	_mk_fn12
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn12
_mk_fn12:                               ; @mk_fn12
	.cfi_startproc
; %bb.0:
	ldr	x8, [x0, #8]
	cmp	x8, #91
	b.ne	LBB13_30
; %bb.1:
	ldr	x8, [x0]
	ldrb	w9, [x8]
	cmp	w9, #48
	b.ne	LBB13_31
; %bb.2:
	ldrb	w9, [x8, #1]
	cmp	w9, #89
	b.ne	LBB13_31
; %bb.3:
	ldrb	w9, [x8, #2]
	cmp	w9, #48
	b.ne	LBB13_31
; %bb.4:
	ldrb	w9, [x8, #3]
	cmp	w9, #19
	b.ne	LBB13_31
; %bb.5:
	ldrb	w9, [x8, #4]
	cmp	w9, #6
	b.ne	LBB13_31
; %bb.6:
	ldrb	w9, [x8, #5]
	cmp	w9, #7
	b.ne	LBB13_31
; %bb.7:
	ldrb	w9, [x8, #6]
	cmp	w9, #42
	b.ne	LBB13_31
; %bb.8:
	ldrb	w9, [x8, #7]
	cmp	w9, #134
	b.ne	LBB13_31
; %bb.9:
	ldrb	w9, [x8, #8]
	cmp	w9, #72
	b.ne	LBB13_31
; %bb.10:
	ldrb	w9, [x8, #9]
	cmp	w9, #206
	b.ne	LBB13_31
; %bb.11:
	ldrb	w9, [x8, #10]
	cmp	w9, #61
	b.ne	LBB13_31
; %bb.12:
	ldrb	w9, [x8, #11]
	cmp	w9, #2
	b.ne	LBB13_31
; %bb.13:
	ldrb	w9, [x8, #12]
	cmp	w9, #1
	b.ne	LBB13_31
; %bb.14:
	ldrb	w9, [x8, #13]
	cmp	w9, #6
	b.ne	LBB13_31
; %bb.15:
	ldrb	w9, [x8, #14]
	cmp	w9, #8
	b.ne	LBB13_31
; %bb.16:
	ldrb	w9, [x8, #15]
	cmp	w9, #42
	b.ne	LBB13_31
; %bb.17:
	ldrb	w9, [x8, #16]
	cmp	w9, #134
	b.ne	LBB13_31
; %bb.18:
	ldrb	w9, [x8, #17]
	cmp	w9, #72
	b.ne	LBB13_31
; %bb.19:
	ldrb	w9, [x8, #18]
	cmp	w9, #206
	b.ne	LBB13_31
; %bb.20:
	ldrb	w9, [x8, #19]
	cmp	w9, #61
	b.ne	LBB13_31
; %bb.21:
	ldrb	w9, [x8, #20]
	cmp	w9, #3
	b.ne	LBB13_31
; %bb.22:
	ldrb	w9, [x8, #21]
	cmp	w9, #1
	b.ne	LBB13_31
; %bb.23:
	ldrb	w9, [x8, #22]
	cmp	w9, #7
	b.ne	LBB13_31
; %bb.24:
	ldrb	w9, [x8, #23]
	cmp	w9, #3
	b.ne	LBB13_31
; %bb.25:
	ldrb	w9, [x8, #24]
	cmp	w9, #66
	b.ne	LBB13_31
; %bb.26:
	ldrb	w9, [x8, #25]
	cbnz	w9, LBB13_31
; %bb.27:
	ldrb	w9, [x8, #26]
	cmp	w9, #4
	b.ne	LBB13_31
; %bb.28:
	ldr	x9, [x1, #8]
	cmp	x9, #65
	b.hs	LBB13_32
; %bb.29:
	mov	w1, #5                          ; =0x5
	mov	w0, #1                          ; =0x1
	ret
LBB13_30:
	mov	w1, #7                          ; =0x7
	mov	w0, #1                          ; =0x1
	ret
LBB13_31:
	mov	w1, #9                          ; =0x9
	mov	w0, #1                          ; =0x1
	ret
LBB13_32:
	mov	x0, #0                          ; =0x0
	ldr	x9, [x1]
	mov	w10, #4                         ; =0x4
	strb	w10, [x9]
	ldrb	w10, [x8, #27]
	strb	w10, [x9, #1]
	ldrb	w10, [x8, #28]
	strb	w10, [x9, #2]
	ldrb	w10, [x8, #29]
	strb	w10, [x9, #3]
	ldrb	w10, [x8, #30]
	strb	w10, [x9, #4]
	ldrb	w10, [x8, #31]
	strb	w10, [x9, #5]
	ldrb	w10, [x8, #32]
	strb	w10, [x9, #6]
	ldrb	w10, [x8, #33]
	strb	w10, [x9, #7]
	ldrb	w10, [x8, #34]
	strb	w10, [x9, #8]
	ldrb	w10, [x8, #35]
	strb	w10, [x9, #9]
	ldrb	w10, [x8, #36]
	strb	w10, [x9, #10]
	ldrb	w10, [x8, #37]
	strb	w10, [x9, #11]
	ldrb	w10, [x8, #38]
	strb	w10, [x9, #12]
	ldrb	w10, [x8, #39]
	strb	w10, [x9, #13]
	ldrb	w10, [x8, #40]
	strb	w10, [x9, #14]
	ldrb	w10, [x8, #41]
	strb	w10, [x9, #15]
	ldrb	w10, [x8, #42]
	strb	w10, [x9, #16]
	ldrb	w10, [x8, #43]
	strb	w10, [x9, #17]
	ldrb	w10, [x8, #44]
	strb	w10, [x9, #18]
	ldrb	w10, [x8, #45]
	strb	w10, [x9, #19]
	ldrb	w10, [x8, #46]
	strb	w10, [x9, #20]
	ldrb	w10, [x8, #47]
	strb	w10, [x9, #21]
	ldrb	w10, [x8, #48]
	strb	w10, [x9, #22]
	ldrb	w10, [x8, #49]
	strb	w10, [x9, #23]
	ldrb	w10, [x8, #50]
	strb	w10, [x9, #24]
	ldrb	w10, [x8, #51]
	strb	w10, [x9, #25]
	ldrb	w10, [x8, #52]
	strb	w10, [x9, #26]
	ldrb	w10, [x8, #53]
	strb	w10, [x9, #27]
	ldrb	w10, [x8, #54]
	strb	w10, [x9, #28]
	ldrb	w10, [x8, #55]
	strb	w10, [x9, #29]
	ldrb	w10, [x8, #56]
	strb	w10, [x9, #30]
	ldrb	w10, [x8, #57]
	strb	w10, [x9, #31]
	ldrb	w10, [x8, #58]
	strb	w10, [x9, #32]
	ldrb	w10, [x8, #59]
	strb	w10, [x9, #33]
	ldrb	w10, [x8, #60]
	strb	w10, [x9, #34]
	ldrb	w10, [x8, #61]
	strb	w10, [x9, #35]
	ldrb	w10, [x8, #62]
	strb	w10, [x9, #36]
	ldrb	w10, [x8, #63]
	strb	w10, [x9, #37]
	ldrb	w10, [x8, #64]
	strb	w10, [x9, #38]
	ldrb	w10, [x8, #65]
	strb	w10, [x9, #39]
	ldrb	w10, [x8, #66]
	strb	w10, [x9, #40]
	ldrb	w10, [x8, #67]
	strb	w10, [x9, #41]
	ldrb	w10, [x8, #68]
	strb	w10, [x9, #42]
	ldrb	w10, [x8, #69]
	strb	w10, [x9, #43]
	ldrb	w10, [x8, #70]
	strb	w10, [x9, #44]
	ldrb	w10, [x8, #71]
	strb	w10, [x9, #45]
	ldrb	w10, [x8, #72]
	strb	w10, [x9, #46]
	ldrb	w10, [x8, #73]
	strb	w10, [x9, #47]
	ldrb	w10, [x8, #74]
	strb	w10, [x9, #48]
	ldrb	w10, [x8, #75]
	strb	w10, [x9, #49]
	ldrb	w10, [x8, #76]
	strb	w10, [x9, #50]
	ldrb	w10, [x8, #77]
	strb	w10, [x9, #51]
	ldrb	w10, [x8, #78]
	strb	w10, [x9, #52]
	ldrb	w10, [x8, #79]
	strb	w10, [x9, #53]
	ldrb	w10, [x8, #80]
	strb	w10, [x9, #54]
	ldrb	w10, [x8, #81]
	strb	w10, [x9, #55]
	ldrb	w10, [x8, #82]
	strb	w10, [x9, #56]
	ldrb	w10, [x8, #83]
	strb	w10, [x9, #57]
	ldrb	w10, [x8, #84]
	strb	w10, [x9, #58]
	ldrb	w10, [x8, #85]
	strb	w10, [x9, #59]
	ldrb	w10, [x8, #86]
	strb	w10, [x9, #60]
	ldrb	w10, [x8, #87]
	strb	w10, [x9, #61]
	ldrb	w10, [x8, #88]
	strb	w10, [x9, #62]
	ldrb	w10, [x8, #89]
	strb	w10, [x9, #63]
	ldrb	w8, [x8, #90]
	strb	w8, [x9, #64]
	mov	w1, #65                         ; =0x41
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_p256_private  ; -- Begin function makoto_3pem_3pem_p256_private
	.p2align	2
_makoto_3pem_3pem_p256_private:         ; @makoto_3pem_3pem_p256_private
	.cfi_startproc
; %bb.0:
	b	_mk_fn13
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal8,8byte_literals
	.p2align	3, 0x0                          ; -- Begin function mk_fn13
lCPI15_0:
	.long	0                               ; 0x0
	.long	8                               ; 0x8
lCPI15_1:
	.long	0                               ; 0x0
	.long	10                              ; 0xa
lCPI15_2:
	.long	0                               ; 0x0
	.long	9                               ; 0x9
lCPI15_3:
	.long	0                               ; 0x0
	.long	6                               ; 0x6
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn13:                               ; @mk_fn13
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #160
	stp	x29, x30, [sp, #144]            ; 16-byte Folded Spill
	add	x29, sp, #144
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldr	q0, [x0]
	stur	q0, [x29, #-64]
	ldr	q1, [x1]
	ldr	q0, [x2]
	stp	q0, q1, [sp, #48]
	ldur	x8, [x29, #-56]
	cmp	x8, #67
	b.hs	LBB15_2
; %bb.1:
	mov	w1, #6                          ; =0x6
	mov	w0, #1                          ; =0x1
	ldp	x29, x30, [sp, #144]            ; 16-byte Folded Reload
	add	sp, sp, #160
	ret
LBB15_2:
	ldr	q0, [x0]
	stur	q0, [x29, #-16]
	ldur	x8, [x29, #-8]
	subs	x12, x8, #2
	b.lo	LBB15_4
; %bb.3:
	ldur	x1, [x29, #-16]
	ldrb	w9, [x1]
	mov	w10, #31                        ; =0x1f
	bics	wzr, w10, w9
	b.ne	LBB15_6
LBB15_4:
	stp	xzr, xzr, [sp, #16]
	str	xzr, [sp, #32]
Lloh4:
	adrp	x8, lCPI15_3@PAGE
Lloh5:
	ldr	d0, [x8, lCPI15_3@PAGEOFF]
LBB15_5:
	stur	d0, [x29, #-48]
	ldr	q0, [sp, #16]
	stur	q0, [x29, #-40]
	ldr	x8, [sp, #32]
	stur	x8, [x29, #-24]
	sub	x0, x29, #64
	sub	x1, x29, #48
	add	x2, sp, #64
	add	x3, sp, #48
	bl	_mk_fn41
	ldp	x29, x30, [sp, #144]            ; 16-byte Folded Reload
	add	sp, sp, #160
	ret
LBB15_6:
	ldrsb	w11, [x1, #1]
	and	x10, x11, #0xff
	tbnz	w11, #31, LBB15_22
; %bb.7:
	mov	w11, #2                         ; =0x2
	cmp	w9, #48
	b.ne	LBB15_4
LBB15_8:
	sub	x9, x8, x11
	cmp	x10, x9
	b.hi	LBB15_4
; %bb.9:
	add	x9, x11, x10
	cmp	x9, x8
	b.ne	LBB15_69
; %bb.10:
	subs	x13, x10, #2
	b.lo	LBB15_4
; %bb.11:
	cmp	x8, x11
	b.ls	LBB15_4
; %bb.12:
	ldrb	w10, [x1, x11]
	mov	w9, #31                         ; =0x1f
	bics	wzr, w9, w10
	b.eq	LBB15_4
; %bb.13:
	add	x9, x11, #1
	cmp	x9, x8
	b.lo	LBB15_15
; %bb.14:
	udiv	x12, x9, x8
	msub	x9, x12, x8, x9
LBB15_15:
	ldrsb	w12, [x1, x9]
	add	x9, x11, #2
	and	x11, x12, #0xff
	tbnz	w12, #31, LBB15_30
; %bb.16:
	sub	x12, x8, x9
	cmp	x11, x12
	ccmp	w10, #2, #0, ls
	b.ne	LBB15_4
LBB15_17:
	cmp	x11, #1
	b.ne	LBB15_21
; %bb.18:
	mov	x10, x9
	cmp	x8, x9
	b.hi	LBB15_20
; %bb.19:
	udiv	x10, x9, x8
	msub	x10, x10, x8, x9
LBB15_20:
	ldrb	w10, [x1, x10]
	cbz	w10, LBB15_39
LBB15_21:
	stp	xzr, xzr, [sp, #16]
	str	xzr, [sp, #32]
Lloh6:
	adrp	x8, lCPI15_1@PAGE
Lloh7:
	ldr	d0, [x8, lCPI15_1@PAGEOFF]
	b	LBB15_5
LBB15_22:
	and	x11, x10, #0x7f
	sub	x10, x11, #1
	cmp	x12, x11
	ccmp	x10, #3, #2, hs
	b.hi	LBB15_4
; %bb.23:
	mov	w10, #2                         ; =0x2
	cmp	x8, #2
	csel	x10, xzr, x10, eq
	ldrb	w10, [x1, x10]
	cbz	w10, LBB15_4
; %bb.24:
	mov	x10, #0                         ; =0x0
	mov	w12, #2                         ; =0x2
	mov	x13, x11
	b	LBB15_26
LBB15_25:                               ;   in Loop: Header=BB15_26 Depth=1
	lsl	x10, x10, #8
	ldrb	w14, [x1, x14]
	orr	x10, x10, x14
	add	x12, x12, #1
	subs	x13, x13, #1
	b.eq	LBB15_28
LBB15_26:                               ; =>This Inner Loop Header: Depth=1
	mov	x14, x12
	cmp	x12, x8
	b.lo	LBB15_25
; %bb.27:                               ;   in Loop: Header=BB15_26 Depth=1
	udiv	x14, x12, x8
	msub	x14, x14, x8, x12
	b	LBB15_25
LBB15_28:
	cmp	x10, #128
	b.lo	LBB15_4
; %bb.29:
	add	x11, x11, #2
	cmp	w9, #48
	b.eq	LBB15_8
	b	LBB15_4
LBB15_30:
	and	x12, x11, #0x7f
	cmp	x13, x12
	b.lo	LBB15_4
; %bb.31:
	sub	x11, x12, #1
	cmp	x11, #3
	b.hi	LBB15_4
; %bb.32:
	udiv	x11, x9, x8
	msub	x11, x11, x8, x9
	cmp	x9, x8
	csel	x11, x9, x11, lo
	ldrb	w11, [x1, x11]
	cbz	w11, LBB15_4
; %bb.33:
	mov	x11, #0                         ; =0x0
	mov	x13, x9
	mov	x14, x12
	b	LBB15_35
LBB15_34:                               ;   in Loop: Header=BB15_35 Depth=1
	lsl	x11, x11, #8
	ldrb	w15, [x1, x15]
	orr	x11, x11, x15
	add	x13, x13, #1
	subs	x14, x14, #1
	b.eq	LBB15_37
LBB15_35:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x13
	cmp	x13, x8
	b.lo	LBB15_34
; %bb.36:                               ;   in Loop: Header=BB15_35 Depth=1
	udiv	x15, x13, x8
	msub	x15, x15, x8, x13
	b	LBB15_34
LBB15_37:
	cmp	x11, #128
	b.lo	LBB15_4
; %bb.38:
	add	x9, x12, x9
	sub	x12, x8, x9
	cmp	x11, x12
	ccmp	w10, #2, #0, ls
	b.ne	LBB15_4
	b	LBB15_17
LBB15_39:
	add	x9, x9, x11
	subs	x10, x8, x9
	b.ls	LBB15_4
; %bb.40:
	subs	x12, x10, #2
	b.lo	LBB15_4
; %bb.41:
	add	x11, x1, x9
	ldrb	w10, [x11]
	mov	w13, #31                        ; =0x1f
	bics	wzr, w13, w10
	b.eq	LBB15_4
; %bb.42:
	str	x8, [sp, #8]                    ; 8-byte Folded Spill
	ldrsb	w11, [x11, #1]
	add	x8, x9, #2
	and	x9, x11, #0xff
	tbnz	w11, #31, LBB15_70
; %bb.43:
	ldr	x11, [sp, #8]                   ; 8-byte Folded Reload
	sub	x12, x11, x8
	cmp	x9, x12
	b.hi	LBB15_4
LBB15_44:
	cmp	w10, #48
	b.ne	LBB15_4
; %bb.45:
	cmp	x9, #19
	ccmp	x11, x8, #0, eq
	b.lo	LBB15_78
; %bb.46:
	add	x10, x1, x8
	ldrb	w11, [x10]
	cmp	w11, #6
	b.ne	LBB15_78
; %bb.47:
	ldrb	w11, [x10, #1]
	cmp	w11, #7
	b.ne	LBB15_78
; %bb.48:
	ldrb	w11, [x10, #2]
	cmp	w11, #42
	b.ne	LBB15_78
; %bb.49:
	ldrb	w11, [x10, #3]
	cmp	w11, #134
	b.ne	LBB15_78
; %bb.50:
	ldrb	w11, [x10, #4]
	cmp	w11, #72
	b.ne	LBB15_78
; %bb.51:
	ldrb	w11, [x10, #5]
	cmp	w11, #206
	b.ne	LBB15_78
; %bb.52:
	ldrb	w11, [x10, #6]
	cmp	w11, #61
	b.ne	LBB15_78
; %bb.53:
	ldrb	w11, [x10, #7]
	cmp	w11, #2
	b.ne	LBB15_78
; %bb.54:
	ldrb	w11, [x10, #8]
	cmp	w11, #1
	b.ne	LBB15_78
; %bb.55:
	ldrb	w11, [x10, #9]
	cmp	w11, #6
	b.ne	LBB15_78
; %bb.56:
	ldrb	w11, [x10, #10]
	cmp	w11, #8
	b.ne	LBB15_78
; %bb.57:
	ldrb	w11, [x10, #11]
	cmp	w11, #42
	b.ne	LBB15_78
; %bb.58:
	ldrb	w11, [x10, #12]
	cmp	w11, #134
	b.ne	LBB15_78
; %bb.59:
	ldrb	w11, [x10, #13]
	cmp	w11, #72
	b.ne	LBB15_78
; %bb.60:
	ldrb	w11, [x10, #14]
	cmp	w11, #206
	b.ne	LBB15_78
; %bb.61:
	ldrb	w11, [x10, #15]
	cmp	w11, #61
	b.ne	LBB15_78
; %bb.62:
	ldrb	w11, [x10, #16]
	cmp	w11, #3
	b.ne	LBB15_78
; %bb.63:
	ldrb	w11, [x10, #17]
	cmp	w11, #1
	b.ne	LBB15_78
; %bb.64:
	ldrb	w10, [x10, #18]
	cmp	w10, #7
	b.ne	LBB15_78
; %bb.65:
	sub	x0, x29, #48
	add	x3, x8, x9
	ldr	x2, [sp, #8]                    ; 8-byte Folded Reload
	mov	x4, x2
	bl	_mk_fn9
	ldurb	w8, [x29, #-48]
	cbz	w8, LBB15_4
; %bb.66:
	ldurb	w8, [x29, #-47]
	cmp	w8, #4
	b.ne	LBB15_4
; %bb.67:
	ldur	x9, [x29, #-32]
	ldr	x8, [sp, #8]                    ; 8-byte Folded Reload
	cmp	x9, x8
	b.ne	LBB15_69
; %bb.68:
	ldur	x2, [x29, #-40]
	sub	x0, x29, #48
	sub	x1, x29, #16
	ldr	x3, [sp, #8]                    ; 8-byte Folded Reload
	bl	_mk_fn40
	ldur	d0, [x29, #-48]
	ldur	q1, [x29, #-40]
	str	q1, [sp, #16]
	ldur	x8, [x29, #-24]
	str	x8, [sp, #32]
	b	LBB15_5
LBB15_69:
	stp	xzr, xzr, [sp, #16]
	str	xzr, [sp, #32]
Lloh8:
	adrp	x8, lCPI15_0@PAGE
Lloh9:
	ldr	d0, [x8, lCPI15_0@PAGEOFF]
	b	LBB15_5
LBB15_70:
	and	x11, x9, #0x7f
	sub	x9, x11, #1
	cmp	x12, x11
	ccmp	x9, #3, #2, hs
	ldr	x12, [sp, #8]                   ; 8-byte Folded Reload
	b.hi	LBB15_4
; %bb.71:
	mov	x9, x8
	cmp	x8, x12
	b.lo	LBB15_73
; %bb.72:
	ldr	x9, [sp, #8]                    ; 8-byte Folded Reload
	udiv	x12, x8, x9
	msub	x9, x12, x9, x8
LBB15_73:
	ldrb	w9, [x1, x9]
	ldr	x12, [sp, #8]                   ; 8-byte Folded Reload
	cbz	w9, LBB15_4
; %bb.74:
	mov	x9, #0                          ; =0x0
	mov	x13, x8
	mov	x14, x11
	b	LBB15_76
LBB15_75:                               ;   in Loop: Header=BB15_76 Depth=1
	lsl	x9, x9, #8
	ldrb	w15, [x1, x15]
	orr	x9, x9, x15
	add	x13, x13, #1
	subs	x14, x14, #1
	b.eq	LBB15_79
LBB15_76:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x13
	cmp	x13, x12
	b.lo	LBB15_75
; %bb.77:                               ;   in Loop: Header=BB15_76 Depth=1
	udiv	x15, x13, x12
	msub	x15, x15, x12, x13
	b	LBB15_75
LBB15_78:
	stp	xzr, xzr, [sp, #16]
	str	xzr, [sp, #32]
Lloh10:
	adrp	x8, lCPI15_2@PAGE
Lloh11:
	ldr	d0, [x8, lCPI15_2@PAGEOFF]
	b	LBB15_5
LBB15_79:
	cmp	x9, #128
	b.lo	LBB15_4
; %bb.80:
	add	x8, x11, x8
	ldr	x11, [sp, #8]                   ; 8-byte Folded Reload
	sub	x12, x11, x8
	cmp	x9, x12
	b.hi	LBB15_4
	b	LBB15_44
	.loh AdrpLdr	Lloh4, Lloh5
	.loh AdrpLdr	Lloh6, Lloh7
	.loh AdrpLdr	Lloh8, Lloh9
	.loh AdrpLdr	Lloh10, Lloh11
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_p256_sec1     ; -- Begin function makoto_3pem_3pem_p256_sec1
	.p2align	2
_makoto_3pem_3pem_p256_sec1:            ; @makoto_3pem_3pem_p256_sec1
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #96
	stp	x29, x30, [sp, #80]             ; 16-byte Folded Spill
	add	x29, sp, #80
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	ldr	q1, [x0]
	ldr	q0, [x1]
	stp	q0, q1, [x29, #-32]
	ldr	q0, [x2]
	str	q0, [sp, #32]
	ldur	x3, [x29, #-8]
	cmp	x3, #39
	b.hs	LBB16_2
; %bb.1:
	mov	w1, #6                          ; =0x6
	mov	w0, #1                          ; =0x1
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
LBB16_2:
	mov	x0, sp
	sub	x1, x29, #16
	mov	x2, #0                          ; =0x0
	bl	_mk_fn40
	sub	x0, x29, #16
	mov	x1, sp
	sub	x2, x29, #32
	add	x3, sp, #32
	bl	_mk_fn41
	ldp	x29, x30, [sp, #80]             ; 16-byte Folded Reload
	add	sp, sp, #96
	ret
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_ed25519_public_pem ; -- Begin function makoto_3pem_3pem_ed25519_public_pem
	.p2align	2
_makoto_3pem_3pem_ed25519_public_pem:   ; @makoto_3pem_3pem_ed25519_public_pem
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #368
	stp	x20, x19, [sp, #336]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #352]            ; 16-byte Folded Spill
	add	x29, sp, #352
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	ldr	q1, [x0]
	ldr	q0, [x1]
	stp	q0, q1, [x29, #-48]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #48]
	stp	q0, q0, [sp, #80]
	stp	q0, q0, [sp, #112]
	stp	q0, q0, [sp, #144]
	stp	q0, q0, [sp, #176]
	stp	q0, q0, [sp, #208]
	stp	q0, q0, [sp, #240]
	stp	q0, q0, [sp, #272]
Lloh12:
	adrp	x8, _mk_const9@PAGE
Lloh13:
	add	x8, x8, _mk_const9@PAGEOFF
	mov	w9, #10                         ; =0xa
	stp	x8, x9, [sp, #32]
	add	x19, sp, #48
	mov	w8, #256                        ; =0x100
	stp	x19, x8, [sp, #16]
	sub	x0, x29, #32
	add	x1, sp, #32
	add	x2, sp, #16
	bl	_mk_fn6
	cbz	w0, LBB17_2
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	w0, #1                          ; =0x1
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #352]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #336]            ; 16-byte Folded Reload
	add	sp, sp, #368
	ret
LBB17_2:
	mov	w8, #256                        ; =0x100
	cmp	x1, #256
	csel	x8, x1, x8, lo
	stp	x19, x8, [sp]
	mov	x0, sp
	sub	x1, x29, #48
	bl	_mk_fn10
	and	x8, x1, #0xffffffff00000000
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #352]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #336]            ; 16-byte Folded Reload
	add	sp, sp, #368
	ret
	.loh AdrpAdd	Lloh12, Lloh13
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_ed25519_private_pem ; -- Begin function makoto_3pem_3pem_ed25519_private_pem
	.p2align	2
_makoto_3pem_3pem_ed25519_private_pem:  ; @makoto_3pem_3pem_ed25519_private_pem
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #384
	stp	x20, x19, [sp, #352]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #368]            ; 16-byte Folded Spill
	add	x29, sp, #368
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	ldr	q1, [x0]
	ldr	q0, [x1]
	stp	q0, q1, [x29, #-48]
	ldr	q0, [x2]
	stur	q0, [x29, #-64]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #48]
	stp	q0, q0, [sp, #80]
	stp	q0, q0, [sp, #112]
	stp	q0, q0, [sp, #144]
	stp	q0, q0, [sp, #176]
	stp	q0, q0, [sp, #208]
	stp	q0, q0, [sp, #240]
	stp	q0, q0, [sp, #272]
Lloh14:
	adrp	x8, _mk_const10@PAGE
Lloh15:
	add	x8, x8, _mk_const10@PAGEOFF
	mov	w9, #11                         ; =0xb
	stp	x8, x9, [sp, #32]
	add	x19, sp, #48
	mov	w8, #256                        ; =0x100
	stp	x19, x8, [sp, #16]
	sub	x0, x29, #32
	add	x1, sp, #32
	add	x2, sp, #16
	bl	_mk_fn6
	cbz	w0, LBB18_2
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	w0, #1                          ; =0x1
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #368]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #352]            ; 16-byte Folded Reload
	add	sp, sp, #384
	ret
LBB18_2:
	mov	w8, #256                        ; =0x100
	cmp	x1, #256
	csel	x8, x1, x8, lo
	stp	x19, x8, [sp]
	mov	x0, sp
	sub	x1, x29, #48
	sub	x2, x29, #64
	bl	_mk_fn11
	and	x8, x1, #0xffffffff00000000
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #368]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #352]            ; 16-byte Folded Reload
	add	sp, sp, #384
	ret
	.loh AdrpAdd	Lloh14, Lloh15
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_p256_public_pem ; -- Begin function makoto_3pem_3pem_p256_public_pem
	.p2align	2
_makoto_3pem_3pem_p256_public_pem:      ; @makoto_3pem_3pem_p256_public_pem
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #368
	stp	x20, x19, [sp, #336]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #352]            ; 16-byte Folded Spill
	add	x29, sp, #352
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	ldr	q1, [x0]
	ldr	q0, [x1]
	stp	q0, q1, [x29, #-48]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #48]
	stp	q0, q0, [sp, #80]
	stp	q0, q0, [sp, #112]
	stp	q0, q0, [sp, #144]
	stp	q0, q0, [sp, #176]
	stp	q0, q0, [sp, #208]
	stp	q0, q0, [sp, #240]
	stp	q0, q0, [sp, #272]
Lloh16:
	adrp	x8, _mk_const9@PAGE
Lloh17:
	add	x8, x8, _mk_const9@PAGEOFF
	mov	w9, #10                         ; =0xa
	stp	x8, x9, [sp, #32]
	add	x19, sp, #48
	mov	w8, #256                        ; =0x100
	stp	x19, x8, [sp, #16]
	sub	x0, x29, #32
	add	x1, sp, #32
	add	x2, sp, #16
	bl	_mk_fn6
	cbz	w0, LBB19_2
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	w0, #1                          ; =0x1
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #352]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #336]            ; 16-byte Folded Reload
	add	sp, sp, #368
	ret
LBB19_2:
	mov	w8, #256                        ; =0x100
	cmp	x1, #256
	csel	x8, x1, x8, lo
	stp	x19, x8, [sp]
	mov	x0, sp
	sub	x1, x29, #48
	bl	_mk_fn12
	and	x8, x1, #0xffffffff00000000
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #352]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #336]            ; 16-byte Folded Reload
	add	sp, sp, #368
	ret
	.loh AdrpAdd	Lloh16, Lloh17
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_p256_private_pem ; -- Begin function makoto_3pem_3pem_p256_private_pem
	.p2align	2
_makoto_3pem_3pem_p256_private_pem:     ; @makoto_3pem_3pem_p256_private_pem
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #384
	stp	x20, x19, [sp, #352]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #368]            ; 16-byte Folded Spill
	add	x29, sp, #368
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	ldr	q1, [x0]
	ldr	q0, [x1]
	stp	q0, q1, [x29, #-48]
	ldr	q0, [x2]
	stur	q0, [x29, #-64]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #48]
	stp	q0, q0, [sp, #80]
	stp	q0, q0, [sp, #112]
	stp	q0, q0, [sp, #144]
	stp	q0, q0, [sp, #176]
	stp	q0, q0, [sp, #208]
	stp	q0, q0, [sp, #240]
	stp	q0, q0, [sp, #272]
Lloh18:
	adrp	x8, _mk_const10@PAGE
Lloh19:
	add	x8, x8, _mk_const10@PAGEOFF
	mov	w9, #11                         ; =0xb
	stp	x8, x9, [sp, #32]
	add	x19, sp, #48
	mov	w8, #256                        ; =0x100
	stp	x19, x8, [sp, #16]
	sub	x0, x29, #32
	add	x1, sp, #32
	add	x2, sp, #16
	bl	_mk_fn6
	cbz	w0, LBB20_2
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	w0, #1                          ; =0x1
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #368]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #352]            ; 16-byte Folded Reload
	add	sp, sp, #384
	ret
LBB20_2:
	mov	w8, #256                        ; =0x100
	cmp	x1, #256
	csel	x8, x1, x8, lo
	stp	x19, x8, [sp]
	mov	x0, sp
	sub	x1, x29, #48
	sub	x2, x29, #64
	bl	_mk_fn13
	and	x8, x1, #0xffffffff00000000
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #368]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #352]            ; 16-byte Folded Reload
	add	sp, sp, #384
	ret
	.loh AdrpAdd	Lloh18, Lloh19
	.cfi_endproc
                                        ; -- End function
	.globl	_makoto_3pem_3pem_p256_sec1_pem ; -- Begin function makoto_3pem_3pem_p256_sec1_pem
	.p2align	2
_makoto_3pem_3pem_p256_sec1_pem:        ; @makoto_3pem_3pem_p256_sec1_pem
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #416
	stp	x20, x19, [sp, #384]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #400]            ; 16-byte Folded Spill
	add	x29, sp, #400
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	ldr	q1, [x0]
	ldr	q0, [x1]
	stp	q0, q1, [x29, #-96]
	ldr	q0, [x2]
	stur	q0, [x29, #-112]
	movi.2d	v0, #0000000000000000
	stp	q0, q0, [sp, #32]
	stp	q0, q0, [sp, #64]
	stp	q0, q0, [sp, #96]
	stp	q0, q0, [sp, #128]
	stp	q0, q0, [sp, #160]
	stp	q0, q0, [sp, #192]
	stp	q0, q0, [sp, #224]
	stp	q0, q0, [sp, #256]
Lloh20:
	adrp	x8, _mk_const11@PAGE
Lloh21:
	add	x8, x8, _mk_const11@PAGEOFF
	mov	w9, #14                         ; =0xe
	stp	x8, x9, [sp, #16]
	add	x19, sp, #32
	mov	w8, #256                        ; =0x100
	stp	x19, x8, [sp]
	sub	x0, x29, #80
	add	x1, sp, #16
	mov	x2, sp
	bl	_mk_fn6
	cbz	w0, LBB21_2
; %bb.1:
	mov	x8, #0                          ; =0x0
	mov	w0, #1                          ; =0x1
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #400]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #384]            ; 16-byte Folded Reload
	add	sp, sp, #416
	ret
LBB21_2:
	mov	w8, #256                        ; =0x100
	cmp	x1, #256
	csel	x3, x1, x8, lo
	stp	x19, x3, [x29, #-32]
	cmp	x1, #39
	b.hs	LBB21_4
; %bb.3:
	mov	w1, #6                          ; =0x6
	mov	w0, #1                          ; =0x1
	b	LBB21_5
LBB21_4:
	sub	x0, x29, #64
	sub	x1, x29, #32
	mov	x2, #0                          ; =0x0
	bl	_mk_fn40
	sub	x0, x29, #32
	sub	x1, x29, #64
	sub	x2, x29, #96
	sub	x3, x29, #112
	bl	_mk_fn41
LBB21_5:
	and	x8, x1, #0xffffffff00000000
	mov	w9, w1
	orr	x1, x8, x9
	ldp	x29, x30, [sp, #400]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #384]            ; 16-byte Folded Reload
	add	sp, sp, #416
	ret
	.loh AdrpAdd	Lloh20, Lloh21
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal8,8byte_literals
	.p2align	3, 0x0                          ; -- Begin function mk_fn28
lCPI22_0:
	.long	0                               ; 0x0
	.long	3                               ; 0x3
lCPI22_1:
	.long	0                               ; 0x0
	.long	2                               ; 0x2
lCPI22_2:
	.long	0                               ; 0x0
	.long	4                               ; 0x4
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn28:                               ; @mk_fn28
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #128
	stp	x28, x27, [sp, #32]             ; 16-byte Folded Spill
	stp	x26, x25, [sp, #48]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #64]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #80]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #96]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #112]            ; 16-byte Folded Spill
	add	x29, sp, #112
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
	sub	x28, x3, x2
	cmp	x28, #5
	b.lo	LBB22_20
; %bb.1:
	ldp	x24, x26, [x1]
	sub	x8, x3, #1
	cmp	x8, x26
	b.lo	LBB22_3
; %bb.2:
	cmp	x26, #1
	csinc	x9, x26, xzr, hi
	udiv	x10, x8, x9
	msub	x8, x10, x9, x8
LBB22_3:
	ldrb	w8, [x24, x8]
	cmp	w8, #10
	b.ne	LBB22_20
; %bb.4:
	stp	x3, x2, [sp, #8]                ; 16-byte Folded Spill
	str	x0, [sp, #24]                   ; 8-byte Folded Spill
	mov	x23, #0                         ; =0x0
	mov	x20, #0                         ; =0x0
	mov	x19, #0                         ; =0x0
	mov	x25, #0                         ; =0x0
	cmp	x26, #1
	csinc	x27, x26, xzr, hi
	mov	x21, x2
	b	LBB22_7
LBB22_5:                                ;   in Loop: Header=BB22_7 Depth=1
	add	x20, x20, #1
	add	x8, x19, #1
	add	x23, x23, #1
LBB22_6:                                ;   in Loop: Header=BB22_7 Depth=1
	add	x21, x21, #1
	mov	x19, x8
	subs	x28, x28, #1
	b.eq	LBB22_22
LBB22_7:                                ; =>This Inner Loop Header: Depth=1
	mov	x8, x21
	cmp	x21, x26
	b.lo	LBB22_9
; %bb.8:                                ;   in Loop: Header=BB22_7 Depth=1
	udiv	x8, x21, x27
	msub	x8, x8, x27, x21
LBB22_9:                                ;   in Loop: Header=BB22_7 Depth=1
	ldrb	w22, [x24, x8]
	cmp	w22, #10
	b.ne	LBB22_13
; %bb.10:                               ;   in Loop: Header=BB22_7 Depth=1
	cbz	x19, LBB22_21
; %bb.11:                               ;   in Loop: Header=BB22_7 Depth=1
	mov	x8, #0                          ; =0x0
	add	x23, x23, #1
	cmp	x28, #1
	b.eq	LBB22_6
; %bb.12:                               ;   in Loop: Header=BB22_7 Depth=1
	cmp	x19, #64
	b.eq	LBB22_6
	b	LBB22_21
LBB22_13:                               ;   in Loop: Header=BB22_7 Depth=1
	cmp	x19, #64
	b.eq	LBB22_21
; %bb.14:                               ;   in Loop: Header=BB22_7 Depth=1
	cmp	w22, #61
	b.ne	LBB22_17
; %bb.15:                               ;   in Loop: Header=BB22_7 Depth=1
	cmp	x25, #2
	b.eq	LBB22_30
; %bb.16:                               ;   in Loop: Header=BB22_7 Depth=1
	add	x25, x25, #1
	b	LBB22_5
LBB22_17:                               ;   in Loop: Header=BB22_7 Depth=1
	cbnz	x25, LBB22_30
; %bb.18:                               ;   in Loop: Header=BB22_7 Depth=1
	mov	x0, x22
	bl	_mk_fn25
	cmp	x0, #64
	b.eq	LBB22_33
; %bb.19:                               ;   in Loop: Header=BB22_7 Depth=1
	mov	x25, #0                         ; =0x0
	b	LBB22_5
LBB22_20:
Lloh22:
	adrp	x8, lCPI22_1@PAGE
Lloh23:
	ldr	d0, [x8, lCPI22_1@PAGEOFF]
	str	d0, [x0]
	stp	xzr, xzr, [x0, #8]
	b	LBB22_32
LBB22_21:
Lloh24:
	adrp	x8, lCPI22_1@PAGE
Lloh25:
	ldr	d0, [x8, lCPI22_1@PAGEOFF]
	b	LBB22_31
LBB22_22:
	cmp	x20, #4
	b.lo	LBB22_30
; %bb.23:
	and	x8, x20, #0x3
	cbnz	x8, LBB22_30
; %bb.24:
	cmp	x25, #2
	b.eq	LBB22_35
; %bb.25:
	cmp	x25, #1
	ldr	x8, [sp, #16]                   ; 8-byte Folded Reload
	b.ne	LBB22_40
; %bb.26:
	sub	x9, x20, #2
	add	x8, x9, x8
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	sub	x10, x10, x8
	lsr	x9, x9, #6
	cmp	x9, x10
	b.hs	LBB22_40
; %bb.27:
	add	x8, x8, x9
	cmp	x8, x26
	b.lo	LBB22_29
; %bb.28:
	udiv	x9, x8, x27
	msub	x8, x9, x27, x8
LBB22_29:
	ldrb	w0, [x24, x8]
	bl	_mk_fn25
	tst	x0, #0x3
	b.ne	LBB22_39
	b	LBB22_40
LBB22_30:
Lloh26:
	adrp	x8, lCPI22_0@PAGE
Lloh27:
	ldr	d0, [x8, lCPI22_0@PAGEOFF]
LBB22_31:
	ldr	x8, [sp, #24]                   ; 8-byte Folded Reload
	str	d0, [x8]
	stp	xzr, xzr, [x8, #8]
LBB22_32:
	ldp	x29, x30, [sp, #112]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #96]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #80]             ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #64]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #48]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #32]             ; 16-byte Folded Reload
	add	sp, sp, #128
	ret
LBB22_33:
	ldr	x10, [sp, #24]                  ; 8-byte Folded Reload
	mov	x8, x10
	str	wzr, [x8], #8
	cmp	w22, #13
	b.ne	LBB22_41
; %bb.34:
	mov	w9, #2                          ; =0x2
	b	LBB22_42
LBB22_35:
	sub	x9, x20, #3
	ldp	x10, x8, [sp, #8]               ; 16-byte Folded Reload
	add	x8, x9, x8
	sub	x10, x10, x8
	lsr	x9, x9, #6
	cmp	x9, x10
	b.hs	LBB22_40
; %bb.36:
	add	x8, x8, x9
	cmp	x8, x26
	b.lo	LBB22_38
; %bb.37:
	udiv	x9, x8, x27
	msub	x8, x9, x27, x8
LBB22_38:
	ldrb	w0, [x24, x8]
	bl	_mk_fn25
	tst	x0, #0xf
	b.eq	LBB22_40
LBB22_39:
Lloh28:
	adrp	x8, lCPI22_2@PAGE
Lloh29:
	ldr	d0, [x8, lCPI22_2@PAGEOFF]
	b	LBB22_31
LBB22_40:
	mov	w8, #1                          ; =0x1
	ldr	x9, [sp, #24]                   ; 8-byte Folded Reload
	strb	w8, [x9]
	sturh	wzr, [x9, #1]
	strb	wzr, [x9, #3]
	mov	w8, #2                          ; =0x2
	str	w8, [x9, #4]
	stp	x20, x25, [x9, #8]
	b	LBB22_32
LBB22_41:
	mov	w9, #3                          ; =0x3
LBB22_42:
	str	w9, [x10, #4]
	stp	xzr, xzr, [x8]
	b	LBB22_32
	.loh AdrpLdr	Lloh22, Lloh23
	.loh AdrpLdr	Lloh24, Lloh25
	.loh AdrpLdr	Lloh26, Lloh27
	.loh AdrpLdr	Lloh28, Lloh29
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn29
_mk_fn29:                               ; @mk_fn29
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #160
	stp	x28, x27, [sp, #64]             ; 16-byte Folded Spill
	stp	x26, x25, [sp, #80]             ; 16-byte Folded Spill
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
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	stp	x4, x5, [sp, #32]               ; 16-byte Folded Spill
	str	x1, [sp, #24]                   ; 8-byte Folded Spill
	cmp	x3, #4
	b.hs	LBB23_2
LBB23_1:
	ldp	x29, x30, [sp, #144]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #128]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #112]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #96]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #80]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #160
	ret
LBB23_2:
	mov	x19, x6
	mov	x23, #0                         ; =0x0
	ldp	x9, x8, [x0]
	stp	x8, x9, [sp, #48]               ; 16-byte Folded Spill
	lsr	x26, x3, #2
	cmp	x8, #1
	csinc	x9, x8, xzr, hi
	ldr	x8, [sp, #40]                   ; 8-byte Folded Reload
	cmp	x8, #1
	csinc	x8, x8, xzr, hi
	stp	x8, x9, [sp, #8]                ; 16-byte Folded Spill
	ldr	x8, [sp, #24]                   ; 8-byte Folded Reload
	sub	x8, x2, x8
	sub	x22, x8, #3
	mov	w21, #2                         ; =0x2
	b	LBB23_5
LBB23_3:                                ;   in Loop: Header=BB23_5 Depth=1
	orr	w8, w8, w25, lsl #6
	ldr	x10, [sp, #32]                  ; 8-byte Folded Reload
	strb	w8, [x10, x9]
LBB23_4:                                ;   in Loop: Header=BB23_5 Depth=1
	add	x21, x21, #3
	add	x23, x23, #4
	sub	x22, x22, #4
	sub	x26, x26, #1
	cbz	x26, LBB23_1
LBB23_5:                                ; =>This Inner Loop Header: Depth=1
	lsr	x27, x23, #6
	ldr	x8, [sp, #24]                   ; 8-byte Folded Reload
	add	x24, x8, x27
	add	x8, x22, #3
	cmp	x27, x8
	b.hs	LBB23_12
; %bb.6:                                ;   in Loop: Header=BB23_5 Depth=1
	add	x8, x23, x24
	ldr	x9, [sp, #48]                   ; 8-byte Folded Reload
	cmp	x8, x9
	b.lo	LBB23_8
; %bb.7:                                ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #16]                  ; 8-byte Folded Reload
	udiv	x9, x8, x10
	msub	x8, x9, x10, x8
LBB23_8:                                ;   in Loop: Header=BB23_5 Depth=1
	ldr	x9, [sp, #56]                   ; 8-byte Folded Reload
	ldrb	w0, [x9, x8]
	bl	_mk_fn25
	lsl	w20, w0, #2
	add	x8, x22, #2
	cmp	x27, x8
	b.lo	LBB23_13
LBB23_9:                                ;   in Loop: Header=BB23_5 Depth=1
	mov	w28, #0                         ; =0x0
	add	x8, x22, #1
	cmp	x27, x8
	b.lo	LBB23_16
LBB23_10:                               ;   in Loop: Header=BB23_5 Depth=1
	mov	w25, #0                         ; =0x0
	cmp	x27, x22
	b.lo	LBB23_19
LBB23_11:                               ;   in Loop: Header=BB23_5 Depth=1
	mov	w8, #0                          ; =0x0
	sub	x9, x21, #2
	cmp	x9, x19
	b.lo	LBB23_22
	b	LBB23_25
LBB23_12:                               ;   in Loop: Header=BB23_5 Depth=1
	mov	w20, #0                         ; =0x0
	add	x8, x22, #2
	cmp	x27, x8
	b.hs	LBB23_9
LBB23_13:                               ;   in Loop: Header=BB23_5 Depth=1
	add	x8, x23, x24
	add	x8, x8, #1
	ldr	x9, [sp, #48]                   ; 8-byte Folded Reload
	cmp	x8, x9
	b.lo	LBB23_15
; %bb.14:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #16]                  ; 8-byte Folded Reload
	udiv	x9, x8, x10
	msub	x8, x9, x10, x8
LBB23_15:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x9, [sp, #56]                   ; 8-byte Folded Reload
	ldrb	w0, [x9, x8]
	bl	_mk_fn25
	and	w28, w0, #0x3f
	add	x8, x22, #1
	cmp	x27, x8
	b.hs	LBB23_10
LBB23_16:                               ;   in Loop: Header=BB23_5 Depth=1
	add	x8, x23, x24
	add	x8, x8, #2
	ldr	x9, [sp, #48]                   ; 8-byte Folded Reload
	cmp	x8, x9
	b.lo	LBB23_18
; %bb.17:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #16]                  ; 8-byte Folded Reload
	udiv	x9, x8, x10
	msub	x8, x9, x10, x8
LBB23_18:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x9, [sp, #56]                   ; 8-byte Folded Reload
	ldrb	w0, [x9, x8]
	bl	_mk_fn25
	and	w25, w0, #0x3f
	cmp	x27, x22
	b.hs	LBB23_11
LBB23_19:                               ;   in Loop: Header=BB23_5 Depth=1
	add	x8, x23, x24
	add	x8, x8, #3
	ldr	x9, [sp, #48]                   ; 8-byte Folded Reload
	cmp	x8, x9
	b.lo	LBB23_21
; %bb.20:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #16]                  ; 8-byte Folded Reload
	udiv	x9, x8, x10
	msub	x8, x9, x10, x8
LBB23_21:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x9, [sp, #56]                   ; 8-byte Folded Reload
	ldrb	w0, [x9, x8]
	bl	_mk_fn25
	and	w8, w0, #0x3f
	sub	x9, x21, #2
	cmp	x9, x19
	b.hs	LBB23_25
LBB23_22:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #40]                  ; 8-byte Folded Reload
	cmp	x9, x10
	b.lo	LBB23_24
; %bb.23:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x11, [sp, #8]                   ; 8-byte Folded Reload
	udiv	x10, x9, x11
	msub	x9, x10, x11, x9
LBB23_24:                               ;   in Loop: Header=BB23_5 Depth=1
	orr	w10, w20, w28, lsr #4
	ldr	x11, [sp, #32]                  ; 8-byte Folded Reload
	strb	w10, [x11, x9]
LBB23_25:                               ;   in Loop: Header=BB23_5 Depth=1
	sub	x9, x21, #1
	cmp	x9, x19
	b.lo	LBB23_27
; %bb.26:                               ;   in Loop: Header=BB23_5 Depth=1
	cmp	x21, x19
	b.hs	LBB23_4
	b	LBB23_30
LBB23_27:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #40]                  ; 8-byte Folded Reload
	cmp	x9, x10
	b.lo	LBB23_29
; %bb.28:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x11, [sp, #8]                   ; 8-byte Folded Reload
	udiv	x10, x9, x11
	msub	x9, x10, x11, x9
LBB23_29:                               ;   in Loop: Header=BB23_5 Depth=1
	lsr	w10, w25, #2
	orr	w10, w10, w28, lsl #4
	ldr	x11, [sp, #32]                  ; 8-byte Folded Reload
	strb	w10, [x11, x9]
	cmp	x21, x19
	b.hs	LBB23_4
LBB23_30:                               ;   in Loop: Header=BB23_5 Depth=1
	mov	x9, x21
	ldr	x10, [sp, #40]                  ; 8-byte Folded Reload
	cmp	x21, x10
	b.lo	LBB23_3
; %bb.31:                               ;   in Loop: Header=BB23_5 Depth=1
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	udiv	x9, x21, x10
	msub	x9, x9, x10, x21
	b	LBB23_3
	.cfi_endproc
                                        ; -- End function
	.p2align	2                               ; -- Begin function mk_fn41
_mk_fn41:                               ; @mk_fn41
	.cfi_startproc
; %bb.0:
	ldrb	w8, [x1]
	cbz	w8, LBB24_10
; %bb.1:
	mov	x9, x0
	ldr	x10, [x2, #8]
	mov	w8, #5                          ; =0x5
	mov	w0, #1                          ; =0x1
	cmp	x10, #32
	b.lo	LBB24_11
; %bb.2:
	ldr	x10, [x3, #8]
	cmp	x10, #65
	b.lo	LBB24_11
; %bb.3:
	ldp	x10, x11, [x9]
	ldr	x8, [x2]
	ldr	x9, [x3]
	ldr	x12, [x1, #8]
	subs	x13, x11, x12
	b.lo	LBB24_12
; %bb.4:
	cmp	x13, #32
	b.lo	LBB24_12
; %bb.5:
	add	x12, x10, x12
	ldrb	w13, [x12]
	strb	w13, [x8]
	ldrb	w13, [x12, #1]
	strb	w13, [x8, #1]
	ldrb	w13, [x12, #2]
	strb	w13, [x8, #2]
	ldrb	w13, [x12, #3]
	strb	w13, [x8, #3]
	ldrb	w13, [x12, #4]
	strb	w13, [x8, #4]
	ldrb	w13, [x12, #5]
	strb	w13, [x8, #5]
	ldrb	w13, [x12, #6]
	strb	w13, [x8, #6]
	ldrb	w13, [x12, #7]
	strb	w13, [x8, #7]
	ldrb	w13, [x12, #8]
	strb	w13, [x8, #8]
	ldrb	w13, [x12, #9]
	strb	w13, [x8, #9]
	ldrb	w13, [x12, #10]
	strb	w13, [x8, #10]
	ldrb	w13, [x12, #11]
	strb	w13, [x8, #11]
	ldrb	w13, [x12, #12]
	strb	w13, [x8, #12]
	ldrb	w13, [x12, #13]
	strb	w13, [x8, #13]
	ldrb	w13, [x12, #14]
	strb	w13, [x8, #14]
	ldrb	w13, [x12, #15]
	strb	w13, [x8, #15]
	ldrb	w13, [x12, #16]
	strb	w13, [x8, #16]
	ldrb	w13, [x12, #17]
	strb	w13, [x8, #17]
	ldrb	w13, [x12, #18]
	strb	w13, [x8, #18]
	ldrb	w13, [x12, #19]
	strb	w13, [x8, #19]
	ldrb	w13, [x12, #20]
	strb	w13, [x8, #20]
	ldrb	w13, [x12, #21]
	strb	w13, [x8, #21]
	ldrb	w13, [x12, #22]
	strb	w13, [x8, #22]
	ldrb	w13, [x12, #23]
	strb	w13, [x8, #23]
	ldrb	w13, [x12, #24]
	strb	w13, [x8, #24]
	ldrb	w13, [x12, #25]
	strb	w13, [x8, #25]
	ldrb	w13, [x12, #26]
	strb	w13, [x8, #26]
	ldrb	w13, [x12, #27]
	strb	w13, [x8, #27]
	ldrb	w13, [x12, #28]
	strb	w13, [x8, #28]
	ldrb	w13, [x12, #29]
	strb	w13, [x8, #29]
	ldrb	w13, [x12, #30]
	strb	w13, [x8, #30]
	ldrb	w12, [x12, #31]
	strb	w12, [x8, #31]
LBB24_6:
	ldrb	w8, [x1, #24]
	cbz	w8, LBB24_16
; %bb.7:
	ldr	x12, [x1, #16]
	subs	x8, x11, x12
	b.lo	LBB24_17
; %bb.8:
	cmp	x8, #65
	b.lo	LBB24_17
; %bb.9:
	mov	x0, #0                          ; =0x0
	add	x8, x10, x12
	ldrb	w10, [x8]
	strb	w10, [x9]
	ldrb	w10, [x8, #1]
	strb	w10, [x9, #1]
	ldrb	w10, [x8, #2]
	strb	w10, [x9, #2]
	ldrb	w10, [x8, #3]
	strb	w10, [x9, #3]
	ldrb	w10, [x8, #4]
	strb	w10, [x9, #4]
	ldrb	w10, [x8, #5]
	strb	w10, [x9, #5]
	ldrb	w10, [x8, #6]
	strb	w10, [x9, #6]
	ldrb	w10, [x8, #7]
	strb	w10, [x9, #7]
	ldrb	w10, [x8, #8]
	strb	w10, [x9, #8]
	ldrb	w10, [x8, #9]
	strb	w10, [x9, #9]
	ldrb	w10, [x8, #10]
	strb	w10, [x9, #10]
	ldrb	w10, [x8, #11]
	strb	w10, [x9, #11]
	ldrb	w10, [x8, #12]
	strb	w10, [x9, #12]
	ldrb	w10, [x8, #13]
	strb	w10, [x9, #13]
	ldrb	w10, [x8, #14]
	strb	w10, [x9, #14]
	ldrb	w10, [x8, #15]
	strb	w10, [x9, #15]
	ldrb	w10, [x8, #16]
	strb	w10, [x9, #16]
	ldrb	w10, [x8, #17]
	strb	w10, [x9, #17]
	ldrb	w10, [x8, #18]
	strb	w10, [x9, #18]
	ldrb	w10, [x8, #19]
	strb	w10, [x9, #19]
	ldrb	w10, [x8, #20]
	strb	w10, [x9, #20]
	ldrb	w10, [x8, #21]
	strb	w10, [x9, #21]
	ldrb	w10, [x8, #22]
	strb	w10, [x9, #22]
	ldrb	w10, [x8, #23]
	strb	w10, [x9, #23]
	ldrb	w10, [x8, #24]
	strb	w10, [x9, #24]
	ldrb	w10, [x8, #25]
	strb	w10, [x9, #25]
	ldrb	w10, [x8, #26]
	strb	w10, [x9, #26]
	ldrb	w10, [x8, #27]
	strb	w10, [x9, #27]
	ldrb	w10, [x8, #28]
	strb	w10, [x9, #28]
	ldrb	w10, [x8, #29]
	strb	w10, [x9, #29]
	ldrb	w10, [x8, #30]
	strb	w10, [x9, #30]
	ldrb	w10, [x8, #31]
	strb	w10, [x9, #31]
	ldrb	w10, [x8, #32]
	strb	w10, [x9, #32]
	ldrb	w10, [x8, #33]
	strb	w10, [x9, #33]
	ldrb	w10, [x8, #34]
	strb	w10, [x9, #34]
	ldrb	w10, [x8, #35]
	strb	w10, [x9, #35]
	ldrb	w10, [x8, #36]
	strb	w10, [x9, #36]
	ldrb	w10, [x8, #37]
	strb	w10, [x9, #37]
	ldrb	w10, [x8, #38]
	strb	w10, [x9, #38]
	ldrb	w10, [x8, #39]
	strb	w10, [x9, #39]
	ldrb	w10, [x8, #40]
	strb	w10, [x9, #40]
	ldrb	w10, [x8, #41]
	strb	w10, [x9, #41]
	ldrb	w10, [x8, #42]
	strb	w10, [x9, #42]
	ldrb	w10, [x8, #43]
	strb	w10, [x9, #43]
	ldrb	w10, [x8, #44]
	strb	w10, [x9, #44]
	ldrb	w10, [x8, #45]
	strb	w10, [x9, #45]
	ldrb	w10, [x8, #46]
	strb	w10, [x9, #46]
	ldrb	w10, [x8, #47]
	strb	w10, [x9, #47]
	ldrb	w10, [x8, #48]
	strb	w10, [x9, #48]
	ldrb	w10, [x8, #49]
	strb	w10, [x9, #49]
	ldrb	w10, [x8, #50]
	strb	w10, [x9, #50]
	ldrb	w10, [x8, #51]
	strb	w10, [x9, #51]
	ldrb	w10, [x8, #52]
	strb	w10, [x9, #52]
	ldrb	w10, [x8, #53]
	strb	w10, [x9, #53]
	ldrb	w10, [x8, #54]
	strb	w10, [x9, #54]
	ldrb	w10, [x8, #55]
	strb	w10, [x9, #55]
	ldrb	w10, [x8, #56]
	strb	w10, [x9, #56]
	ldrb	w10, [x8, #57]
	strb	w10, [x9, #57]
	ldrb	w10, [x8, #58]
	strb	w10, [x9, #58]
	ldrb	w10, [x8, #59]
	strb	w10, [x9, #59]
	ldrb	w10, [x8, #60]
	strb	w10, [x9, #60]
	ldrb	w10, [x8, #61]
	strb	w10, [x9, #61]
	ldrb	w10, [x8, #62]
	strb	w10, [x9, #62]
	ldrb	w10, [x8, #63]
	strb	w10, [x9, #63]
	ldrb	w8, [x8, #64]
	strb	w8, [x9, #64]
	mov	w8, #65                         ; =0x41
	mov	x1, x8
	ret
LBB24_10:
	ldr	w8, [x1, #4]
	mov	w0, #1                          ; =0x1
LBB24_11:
	mov	x1, x8
	ret
LBB24_12:
	cmp	x11, #1
	csinc	x13, x11, xzr, hi
	mov	w14, #32                        ; =0x20
	b	LBB24_14
LBB24_13:                               ;   in Loop: Header=BB24_14 Depth=1
	ldrb	w15, [x10, x15]
	strb	w15, [x8], #1
	add	x12, x12, #1
	subs	x14, x14, #1
	b.eq	LBB24_6
LBB24_14:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x12
	cmp	x12, x11
	b.lo	LBB24_13
; %bb.15:                               ;   in Loop: Header=BB24_14 Depth=1
	udiv	x15, x12, x13
	msub	x15, x15, x13, x12
	b	LBB24_13
LBB24_16:
	mov	x0, #0                          ; =0x0
	mov	x1, #0                          ; =0x0
	ret
LBB24_17:
	cmp	x11, #1
	csinc	x13, x11, xzr, hi
	mov	w8, #65                         ; =0x41
	mov	w14, #65                        ; =0x41
	b	LBB24_19
LBB24_18:                               ;   in Loop: Header=BB24_19 Depth=1
	ldrb	w15, [x10, x15]
	strb	w15, [x9], #1
	add	x12, x12, #1
	subs	x14, x14, #1
	b.eq	LBB24_21
LBB24_19:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x12
	cmp	x12, x11
	b.lo	LBB24_18
; %bb.20:                               ;   in Loop: Header=BB24_19 Depth=1
	udiv	x15, x12, x13
	msub	x15, x15, x13, x12
	b	LBB24_18
LBB24_21:
	mov	x0, #0                          ; =0x0
	mov	x1, x8
	ret
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__literal8,8byte_literals
	.p2align	3, 0x0                          ; -- Begin function mk_fn40
lCPI25_0:
	.long	0                               ; 0x0
	.long	8                               ; 0x8
lCPI25_1:
	.long	0                               ; 0x0
	.long	10                              ; 0xa
lCPI25_2:
	.long	0                               ; 0x0
	.long	9                               ; 0x9
lCPI25_3:
	.long	0                               ; 0x0
	.long	6                               ; 0x6
lCPI25_4:
	.long	0                               ; 0x0
	.long	11                              ; 0xb
lCPI25_5:
	.long	0                               ; 0x0
	.long	7                               ; 0x7
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	2
_mk_fn40:                               ; @mk_fn40
	.cfi_startproc
; %bb.0:
	sub	sp, sp, #112
	stp	x22, x21, [sp, #64]             ; 16-byte Folded Spill
	stp	x20, x19, [sp, #80]             ; 16-byte Folded Spill
	stp	x29, x30, [sp, #96]             ; 16-byte Folded Spill
	add	x29, sp, #96
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	ldr	q0, [x1]
	str	q0, [sp, #48]
	subs	x9, x3, x2
	b.ls	LBB25_4
; %bb.1:
	ldr	x8, [sp, #56]
	cmp	x3, x8
	b.hi	LBB25_4
; %bb.2:
	subs	x13, x9, #2
	b.lo	LBB25_4
; %bb.3:
	ldr	x19, [sp, #48]
	add	x9, x19, x2
	ldrb	w10, [x9]
	mov	w11, #31                        ; =0x1f
	bics	wzr, w11, w10
	b.ne	LBB25_6
LBB25_4:
Lloh30:
	adrp	x8, lCPI25_3@PAGE
Lloh31:
	ldr	d0, [x8, lCPI25_3@PAGEOFF]
LBB25_5:
	str	d0, [x0]
	stp	xzr, xzr, [x0, #16]
	str	xzr, [x0, #8]
	ldp	x29, x30, [sp, #96]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #80]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #112
	ret
LBB25_6:
	ldrsb	w12, [x9, #1]
	add	x9, x2, #2
	and	x11, x12, #0xff
	tbnz	w12, #31, LBB25_58
; %bb.7:
	sub	x12, x3, x9
	cmp	x11, x12
	b.hi	LBB25_4
LBB25_8:
	cmp	w10, #48
	b.ne	LBB25_4
; %bb.9:
	add	x10, x9, x11
	cmp	x10, x3
	b.ne	LBB25_66
; %bb.10:
	subs	x13, x11, #2
	b.lo	LBB25_4
; %bb.11:
	cmp	x3, x9
	b.ls	LBB25_4
; %bb.12:
	ldrb	w10, [x19, x9]
	mov	w11, #31                        ; =0x1f
	bics	wzr, w11, w10
	b.eq	LBB25_4
; %bb.13:
	add	x11, x9, #1
	cmp	x11, x8
	b.lo	LBB25_15
; %bb.14:
	udiv	x12, x11, x8
	msub	x11, x12, x8, x11
LBB25_15:
	ldrsb	w12, [x19, x11]
	add	x9, x9, #2
	and	x11, x12, #0xff
	tbnz	w12, #31, LBB25_69
; %bb.16:
	sub	x12, x3, x9
	cmp	x11, x12
	ccmp	w10, #2, #0, ls
	b.ne	LBB25_4
LBB25_17:
	cmp	x11, #1
	b.ne	LBB25_78
; %bb.18:
	mov	x10, x9
	cmp	x9, x8
	b.lo	LBB25_20
; %bb.19:
	udiv	x10, x9, x8
	msub	x10, x10, x8, x9
LBB25_20:
	ldrb	w10, [x19, x10]
	cmp	w10, #1
	b.ne	LBB25_78
; %bb.21:
	add	x11, x9, x11
	subs	x9, x3, x11
	b.ls	LBB25_4
; %bb.22:
	subs	x10, x9, #2
	b.lo	LBB25_4
; %bb.23:
	add	x12, x19, x11
	ldrb	w9, [x12]
	mov	w13, #31                        ; =0x1f
	bics	wzr, w13, w9
	b.eq	LBB25_4
; %bb.24:
	stp	x8, x3, [sp, #8]                ; 16-byte Folded Spill
	mov	x21, x0
	ldrsb	w8, [x12, #1]
	add	x20, x11, #2
	and	x22, x8, #0xff
	tbnz	w8, #31, LBB25_81
; %bb.25:
	ldr	x8, [sp, #16]                   ; 8-byte Folded Reload
	sub	x8, x8, x20
	cmp	x22, x8
	ccmp	w9, #4, #0, ls
	mov	x0, x21
	b.ne	LBB25_4
LBB25_26:
	cmp	x22, #32
	b.ne	LBB25_89
; %bb.27:
	add	x0, sp, #48
	mov	x1, x20
	bl	_mk_fn38
	tbz	w0, #0, LBB25_89
; %bb.28:
	add	x22, x20, x22
	ldr	x8, [sp, #16]                   ; 8-byte Folded Reload
	cmp	x22, x8
	b.hs	LBB25_44
; %bb.29:
	ldrb	w8, [x19, x22]
	cmp	w8, #160
	b.ne	LBB25_44
; %bb.30:
	add	x0, sp, #24
	mov	x1, x19
	ldp	x2, x4, [sp, #8]                ; 16-byte Folded Reload
	mov	x3, x22
	bl	_mk_fn9
	ldrb	w8, [sp, #24]
	cbz	w8, LBB25_97
; %bb.31:
	ldp	x8, x22, [sp, #32]
	sub	x9, x22, x8
	cmp	x9, #10
	b.ne	LBB25_98
; %bb.32:
	ldr	x9, [sp, #8]                    ; 8-byte Folded Reload
	subs	x9, x9, x8
	b.lo	LBB25_98
; %bb.33:
	cmp	x9, #10
	b.lo	LBB25_98
; %bb.34:
	add	x8, x19, x8
	ldrb	w9, [x8]
	cmp	w9, #6
	b.ne	LBB25_98
; %bb.35:
	ldrb	w9, [x8, #1]
	cmp	w9, #8
	b.ne	LBB25_98
; %bb.36:
	ldrb	w9, [x8, #2]
	cmp	w9, #42
	b.ne	LBB25_98
; %bb.37:
	ldrb	w9, [x8, #3]
	cmp	w9, #134
	b.ne	LBB25_98
; %bb.38:
	ldrb	w9, [x8, #4]
	cmp	w9, #72
	b.ne	LBB25_98
; %bb.39:
	ldrb	w9, [x8, #5]
	cmp	w9, #206
	b.ne	LBB25_98
; %bb.40:
	ldrb	w9, [x8, #6]
	cmp	w9, #61
	b.ne	LBB25_98
; %bb.41:
	ldrb	w9, [x8, #7]
	cmp	w9, #3
	b.ne	LBB25_98
; %bb.42:
	ldrb	w9, [x8, #8]
	cmp	w9, #1
	b.ne	LBB25_98
; %bb.43:
	ldrb	w8, [x8, #9]
	cmp	w8, #7
	b.ne	LBB25_98
LBB25_44:
	ldr	x8, [sp, #16]                   ; 8-byte Folded Reload
	cmp	x22, x8
	b.hs	LBB25_93
; %bb.45:
	ldrb	w8, [x19, x22]
	cmp	w8, #161
	b.ne	LBB25_93
; %bb.46:
	add	x0, sp, #24
	mov	x1, x19
	ldp	x2, x4, [sp, #8]                ; 16-byte Folded Reload
	mov	x3, x22
	bl	_mk_fn9
	ldrb	w8, [sp, #24]
	cbz	w8, LBB25_97
; %bb.47:
	ldp	x3, x22, [sp, #32]
	add	x0, sp, #24
	mov	x1, x19
	ldr	x2, [sp, #8]                    ; 8-byte Folded Reload
	mov	x4, x22
	bl	_mk_fn9
	ldrb	w8, [sp, #24]
	cbz	w8, LBB25_99
; %bb.48:
	ldrb	w8, [sp, #25]
	cmp	w8, #3
	b.ne	LBB25_99
; %bb.49:
	ldr	x8, [sp, #40]
	cmp	x8, x22
	b.ne	LBB25_99
; %bb.50:
	ldr	x8, [sp, #32]
	sub	x9, x22, x8
	cmp	x9, #66
	b.ne	LBB25_89
; %bb.51:
	mov	x9, x8
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	cmp	x8, x10
	b.lo	LBB25_53
; %bb.52:
	ldr	x9, [sp, #8]                    ; 8-byte Folded Reload
	udiv	x10, x8, x9
	msub	x9, x10, x9, x8
LBB25_53:
	ldrb	w9, [x19, x9]
	cbnz	w9, LBB25_89
; %bb.54:
	add	x8, x8, #1
	mov	x9, x8
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	cmp	x8, x10
	b.lo	LBB25_56
; %bb.55:
	ldr	x9, [sp, #8]                    ; 8-byte Folded Reload
	udiv	x10, x8, x9
	msub	x9, x10, x9, x8
LBB25_56:
	ldrb	w9, [x19, x9]
	cmp	w9, #4
	b.ne	LBB25_89
; %bb.57:
	mov	w9, #1                          ; =0x1
	b	LBB25_94
LBB25_58:
	and	x12, x11, #0x7f
	sub	x11, x12, #1
	cmp	x13, x12
	ccmp	x11, #3, #2, hs
	b.hi	LBB25_4
; %bb.59:
	mov	x11, x9
	cmp	x9, x8
	b.lo	LBB25_61
; %bb.60:
	udiv	x11, x9, x8
	msub	x11, x11, x8, x9
LBB25_61:
	ldrb	w11, [x19, x11]
	cbz	w11, LBB25_4
; %bb.62:
	mov	x11, #0                         ; =0x0
	mov	x13, x9
	mov	x14, x12
	b	LBB25_64
LBB25_63:                               ;   in Loop: Header=BB25_64 Depth=1
	lsl	x11, x11, #8
	ldrb	w15, [x19, x15]
	orr	x11, x11, x15
	add	x13, x13, #1
	subs	x14, x14, #1
	b.eq	LBB25_67
LBB25_64:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x13
	cmp	x13, x8
	b.lo	LBB25_63
; %bb.65:                               ;   in Loop: Header=BB25_64 Depth=1
	udiv	x15, x13, x8
	msub	x15, x15, x8, x13
	b	LBB25_63
LBB25_66:
Lloh32:
	adrp	x8, lCPI25_0@PAGE
Lloh33:
	ldr	d0, [x8, lCPI25_0@PAGEOFF]
	b	LBB25_5
LBB25_67:
	cmp	x11, #128
	b.lo	LBB25_4
; %bb.68:
	add	x9, x12, x9
	sub	x12, x3, x9
	cmp	x11, x12
	b.ls	LBB25_8
	b	LBB25_4
LBB25_69:
	and	x12, x11, #0x7f
	cmp	x13, x12
	b.lo	LBB25_4
; %bb.70:
	sub	x11, x12, #1
	cmp	x11, #3
	b.hi	LBB25_4
; %bb.71:
	mov	x11, x9
	cmp	x9, x8
	b.lo	LBB25_73
; %bb.72:
	udiv	x11, x9, x8
	msub	x11, x11, x8, x9
LBB25_73:
	ldrb	w11, [x19, x11]
	cbz	w11, LBB25_4
; %bb.74:
	mov	x11, #0                         ; =0x0
	mov	x13, x9
	mov	x14, x12
	b	LBB25_76
LBB25_75:                               ;   in Loop: Header=BB25_76 Depth=1
	lsl	x11, x11, #8
	ldrb	w15, [x19, x15]
	orr	x11, x11, x15
	add	x13, x13, #1
	subs	x14, x14, #1
	b.eq	LBB25_79
LBB25_76:                               ; =>This Inner Loop Header: Depth=1
	mov	x15, x13
	cmp	x13, x8
	b.lo	LBB25_75
; %bb.77:                               ;   in Loop: Header=BB25_76 Depth=1
	udiv	x15, x13, x8
	msub	x15, x15, x8, x13
	b	LBB25_75
LBB25_78:
Lloh34:
	adrp	x8, lCPI25_1@PAGE
Lloh35:
	ldr	d0, [x8, lCPI25_1@PAGEOFF]
	b	LBB25_5
LBB25_79:
	cmp	x11, #128
	b.lo	LBB25_4
; %bb.80:
	add	x9, x12, x9
	sub	x12, x3, x9
	cmp	x11, x12
	ccmp	w10, #2, #0, ls
	b.ne	LBB25_4
	b	LBB25_17
LBB25_81:
	and	x8, x22, #0x7f
	sub	x11, x8, #1
	cmp	x10, x8
	ccmp	x11, #3, #2, hs
	mov	x0, x21
	ldr	x11, [sp, #8]                   ; 8-byte Folded Reload
	b.hi	LBB25_4
; %bb.82:
	mov	x10, x20
	cmp	x20, x11
	b.lo	LBB25_84
; %bb.83:
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	udiv	x11, x20, x10
	msub	x10, x11, x10, x20
LBB25_84:
	ldrb	w11, [x19, x10]
	mov	x0, x21
	ldr	x10, [sp, #8]                   ; 8-byte Folded Reload
	cbz	w11, LBB25_4
; %bb.85:
	mov	x22, #0                         ; =0x0
	mov	x11, x20
	mov	x12, x8
	b	LBB25_87
LBB25_86:                               ;   in Loop: Header=BB25_87 Depth=1
	lsl	x14, x22, #8
	ldrb	w13, [x19, x13]
	orr	x22, x14, x13
	add	x11, x11, #1
	subs	x12, x12, #1
	b.eq	LBB25_91
LBB25_87:                               ; =>This Inner Loop Header: Depth=1
	mov	x13, x11
	cmp	x11, x10
	b.lo	LBB25_86
; %bb.88:                               ;   in Loop: Header=BB25_87 Depth=1
	udiv	x13, x11, x10
	msub	x13, x13, x10, x11
	b	LBB25_86
LBB25_89:
Lloh36:
	adrp	x8, lCPI25_4@PAGE
Lloh37:
	ldr	d0, [x8, lCPI25_4@PAGEOFF]
LBB25_90:
	str	d0, [x21]
	stp	xzr, xzr, [x21, #16]
	str	xzr, [x21, #8]
	ldp	x29, x30, [sp, #96]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #80]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #112
	ret
LBB25_91:
	cmp	x22, #128
	mov	x0, x21
	b.lo	LBB25_4
; %bb.92:
	add	x20, x8, x20
	ldr	x8, [sp, #16]                   ; 8-byte Folded Reload
	sub	x8, x8, x20
	cmp	x22, x8
	ccmp	w9, #4, #0, ls
	mov	x0, x21
	b.ne	LBB25_4
	b	LBB25_26
LBB25_93:
	mov	w9, #0                          ; =0x0
	mov	x8, #0                          ; =0x0
LBB25_94:
	ldr	x10, [sp, #16]                  ; 8-byte Folded Reload
	cmp	x22, x10
	b.ne	LBB25_96
; %bb.95:
	mov	w10, #1                         ; =0x1
	strb	w10, [x21]
	sturh	wzr, [x21, #1]
	strb	wzr, [x21, #3]
	mov	w10, #6                         ; =0x6
	str	w10, [x21, #4]
	stp	x20, x8, [x21, #8]
	strb	w9, [x21, #24]
	stur	wzr, [x21, #25]
	str	wzr, [x21, #28]
	ldp	x29, x30, [sp, #96]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #80]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #112
	ret
LBB25_96:
Lloh38:
	adrp	x8, lCPI25_0@PAGE
Lloh39:
	ldr	d0, [x8, lCPI25_0@PAGEOFF]
	str	d0, [x21]
	stp	xzr, xzr, [x21, #16]
	stur	xzr, [x21, #8]
	ldp	x29, x30, [sp, #96]             ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #80]             ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #64]             ; 16-byte Folded Reload
	add	sp, sp, #112
	ret
LBB25_97:
Lloh40:
	adrp	x8, lCPI25_5@PAGE
Lloh41:
	ldr	d0, [x8, lCPI25_5@PAGEOFF]
	b	LBB25_90
LBB25_98:
Lloh42:
	adrp	x8, lCPI25_2@PAGE
Lloh43:
	ldr	d0, [x8, lCPI25_2@PAGEOFF]
	b	LBB25_90
LBB25_99:
Lloh44:
	adrp	x8, lCPI25_3@PAGE
Lloh45:
	ldr	d0, [x8, lCPI25_3@PAGEOFF]
	b	LBB25_90
	.loh AdrpLdr	Lloh30, Lloh31
	.loh AdrpLdr	Lloh32, Lloh33
	.loh AdrpLdr	Lloh34, Lloh35
	.loh AdrpLdr	Lloh36, Lloh37
	.loh AdrpLdr	Lloh38, Lloh39
	.loh AdrpLdr	Lloh40, Lloh41
	.loh AdrpLdr	Lloh42, Lloh43
	.loh AdrpLdr	Lloh44, Lloh45
	.cfi_endproc
                                        ; -- End function
	.section	__TEXT,__const
l_constinit:                            ; @constinit
	.ascii	"\377\377\377\377\000\000\000\000\377\377\377\377\377\377\377\377\274\346\372\255\247\027\236\204\363\271\312\302\374c%Q"

_mk_const9:                             ; @mk_const9
	.ascii	"PUBLIC KEY"

_mk_const10:                            ; @mk_const10
	.ascii	"PRIVATE KEY"

_mk_const11:                            ; @mk_const11
	.ascii	"EC PRIVATE KEY"

	.no_dead_strip	_mk_fn25
	.no_dead_strip	_mk_fn38
.subsections_via_symbols
