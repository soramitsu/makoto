	.build_version macos, 14, 0	sdk_version 27, 2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_mk_fn25                        ## -- Begin function mk_fn25
	.p2align	4
_mk_fn25:                               ## @mk_fn25
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
                                        ## kill: def $edi killed $edi def $rdi
	movl	%edi, %eax
	leal	-91(%rdi), %ecx
	cmpb	$-26, %cl
	jae	LBB0_1
## %bb.2:
	leal	-123(%rdi), %ecx
	cmpb	$-26, %cl
	jae	LBB0_3
## %bb.4:
	leal	-58(%rdi), %ecx
	cmpb	$-10, %cl
	jae	LBB0_5
## %bb.6:
	xorl	%ecx, %ecx
	cmpb	$47, %dil
	setne	%cl
	addq	$63, %rcx
	cmpb	$43, %dil
	movl	$62, %eax
	cmovneq	%rcx, %rax
	popq	%rbp
	retq
LBB0_1:
	addl	$191, %eax
	movzbl	%al, %eax
	popq	%rbp
	retq
LBB0_3:
	addl	$57, %eax
	andl	$63, %eax
	popq	%rbp
	retq
LBB0_5:
	andl	$15, %eax
	addq	$52, %rax
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_mk_fn38                        ## -- Begin function mk_fn38
	.p2align	4
_mk_fn38:                               ## @mk_fn38
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%rbx
	.cfi_offset %rbx, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	(%rdi), %rcx
	movq	8(%rdi), %rdi
	cmpq	$1, %rdi
	movq	%rdi, %r8
	adcq	$0, %r8
	xorl	%r9d, %r9d
	leaq	l_constinit(%rip), %r10
	movl	$1, %ebx
	xorl	%r11d, %r11d
	xorl	%r14d, %r14d
	xorl	%eax, %eax
	jmp	LBB1_1
	.p2align	4
LBB1_4:                                 ##   in Loop: Header=BB1_1 Depth=1
	xorl	%edx, %edx
	divq	%r8
	movq	%rdx, %rax
LBB1_5:                                 ##   in Loop: Header=BB1_1 Depth=1
	movzbl	(%rcx,%rax), %edx
	testb	%r14b, %r14b
	je	LBB1_6
LBB1_8:                                 ##   in Loop: Header=BB1_1 Depth=1
	movl	%r15d, %eax
LBB1_9:                                 ##   in Loop: Header=BB1_1 Depth=1
	testb	%dl, %dl
	movzbl	%r11b, %r11d
	cmovnel	%ebx, %r11d
	incq	%r9
	cmpq	$32, %r9
	je	LBB1_10
LBB1_1:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %r15d
	leaq	(%rsi,%r9), %rax
	cmpq	%rdi, %rax
	jb	LBB1_5
## %bb.2:                               ##   in Loop: Header=BB1_1 Depth=1
	movq	%rax, %rdx
	orq	%r8, %rdx
	shrq	$32, %rdx
	jne	LBB1_4
## %bb.3:                               ##   in Loop: Header=BB1_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
	jmp	LBB1_5
	.p2align	4
LBB1_6:                                 ##   in Loop: Header=BB1_1 Depth=1
	movb	$1, %al
	movb	$1, %r14b
	cmpb	(%r9,%r10), %dl
	jb	LBB1_9
## %bb.7:                               ##   in Loop: Header=BB1_1 Depth=1
	seta	%r14b
	jmp	LBB1_8
LBB1_10:
	xorl	%ecx, %ecx
	testb	%r11b, %r11b
	movzbl	%al, %eax
	cmovel	%ecx, %eax
	movzbl	%al, %eax
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_decode        ## -- Begin function makoto_3pem_3pem_decode
	.p2align	4
_makoto_3pem_3pem_decode:               ## @makoto_3pem_3pem_decode
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn6                         ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn6
_mk_fn6:                                ## @mk_fn6
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$56, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	(%rsi), %rcx
	movq	8(%rsi), %r15
	movq	(%rdx), %rbx
	movq	8(%rdx), %r14
	movups	(%rdi), %xmm0
	movaps	%xmm0, -64(%rbp)
	leaq	-1(%r15), %rsi
	movl	$1, %eax
	movl	$1, %edx
	cmpq	$63, %rsi
	ja	LBB3_70
## %bb.1:
	movzbl	(%rcx), %esi
	leal	-127(%rsi), %r8d
	cmpb	$-94, %r8b
	setb	%r8b
	cmpb	$45, %sil
	sete	%sil
	orb	%r8b, %sil
	jne	LBB3_70
## %bb.2:
	movzbl	-1(%rcx,%r15), %esi
	leal	-33(%rsi), %r8d
	cmpb	$94, %r8b
	setae	%r8b
	cmpb	$45, %sil
	sete	%sil
	orb	%r8b, %sil
	jne	LBB3_70
## %bb.3:
	cmpq	$2, %r15
	jb	LBB3_12
## %bb.4:
	movl	$1, %esi
	jmp	LBB3_6
	.p2align	4
LBB3_5:                                 ##   in Loop: Header=BB3_6 Depth=1
	incq	%rsi
	cmpq	%rsi, %r15
	je	LBB3_12
LBB3_6:                                 ## =>This Inner Loop Header: Depth=1
	movzbl	(%rcx,%rsi), %r8d
	cmpl	$45, %r8d
	setne	%r9b
	leal	-127(%r8), %r10d
	cmpb	$-94, %r10b
	setae	%r10b
	testb	%r10b, %r9b
	jne	LBB3_5
## %bb.7:                               ##   in Loop: Header=BB3_6 Depth=1
	cmpl	$45, %r8d
	je	LBB3_9
## %bb.8:                               ##   in Loop: Header=BB3_6 Depth=1
	cmpl	$32, %r8d
	jne	LBB3_58
LBB3_9:                                 ##   in Loop: Header=BB3_6 Depth=1
	movzbl	-1(%rcx,%rsi), %r8d
	cmpb	$45, %r8b
	je	LBB3_58
## %bb.10:                              ##   in Loop: Header=BB3_6 Depth=1
	addb	$-127, %r8b
	cmpb	$-94, %r8b
	jae	LBB3_5
LBB3_58:
	movl	$1, %edx
	jmp	LBB3_70
LBB3_12:
	movq	-56(%rbp), %r8
	leaq	37(,%r15,2), %rsi
	cmpq	%rsi, %r8
	jb	LBB3_13
## %bb.14:
	movq	-64(%rbp), %r9
	cmpb	$45, (%r9)
	jne	LBB3_13
## %bb.15:
	cmpb	$45, 1(%r9)
	jne	LBB3_13
## %bb.16:
	cmpb	$45, 2(%r9)
	jne	LBB3_13
## %bb.17:
	cmpb	$45, 3(%r9)
	jne	LBB3_13
## %bb.18:
	cmpb	$45, 4(%r9)
	jne	LBB3_13
## %bb.19:
	cmpb	$66, 5(%r9)
	jne	LBB3_13
## %bb.20:
	cmpb	$69, 6(%r9)
	jne	LBB3_13
## %bb.21:
	cmpb	$71, 7(%r9)
	jne	LBB3_13
## %bb.22:
	cmpb	$73, 8(%r9)
	jne	LBB3_13
## %bb.23:
	cmpb	$78, 9(%r9)
	jne	LBB3_13
## %bb.24:
	cmpb	$32, 10(%r9)
	jne	LBB3_68
## %bb.25:
	movq	%rdi, %rsi
	xorl	%eax, %eax
LBB3_26:                                ## =>This Inner Loop Header: Depth=1
	movzbl	11(%r9,%rax), %edi
	cmpb	(%rcx,%rax), %dil
	jne	LBB3_69
## %bb.27:                              ##   in Loop: Header=BB3_26 Depth=1
	incq	%rax
	cmpq	%rax, %r15
	jne	LBB3_26
## %bb.28:
	cmpb	$45, 11(%r9,%r15)
	jne	LBB3_68
## %bb.29:
	cmpb	$45, 12(%r9,%r15)
	jne	LBB3_68
## %bb.30:
	cmpb	$45, 13(%r9,%r15)
	jne	LBB3_68
## %bb.31:
	cmpb	$45, 14(%r9,%r15)
	jne	LBB3_68
## %bb.32:
	cmpb	$45, 15(%r9,%r15)
	jne	LBB3_68
## %bb.33:
	cmpb	$10, 16(%r9,%r15)
	jne	LBB3_68
## %bb.34:
	movq	%r8, %rax
	subq	%r15, %rax
	cmpb	$45, -15(%r9,%rax)
	jne	LBB3_68
## %bb.35:
	leaq	-15(%rax), %r12
	cmpb	$45, 1(%r9,%r12)
	jne	LBB3_68
## %bb.36:
	cmpb	$45, 2(%r9,%r12)
	jne	LBB3_68
## %bb.37:
	cmpb	$45, 3(%r9,%r12)
	jne	LBB3_68
## %bb.38:
	cmpb	$45, 4(%r9,%r12)
	jne	LBB3_68
## %bb.39:
	cmpb	$69, 5(%r9,%r12)
	jne	LBB3_68
## %bb.40:
	cmpb	$78, 6(%r9,%r12)
	jne	LBB3_68
## %bb.41:
	cmpb	$68, 7(%r9,%r12)
	jne	LBB3_68
## %bb.42:
	cmpb	$32, 8(%r9,%r12)
	jne	LBB3_68
## %bb.43:
	addq	$-6, %rax
	movq	%r8, %rdi
	subq	%rax, %rdi
	setae	%r10b
	cmpq	%rdi, %r15
	setbe	%dil
	andb	%r10b, %dil
	cmpb	$1, %dil
	jne	LBB3_69
## %bb.44:
	addq	%r9, %rax
	xorl	%edi, %edi
LBB3_45:                                ## =>This Inner Loop Header: Depth=1
	movzbl	(%rax,%rdi), %r10d
	cmpb	(%rcx,%rdi), %r10b
	jne	LBB3_69
## %bb.46:                              ##   in Loop: Header=BB3_45 Depth=1
	incq	%rdi
	cmpq	%rdi, %r15
	jne	LBB3_45
## %bb.47:
	cmpb	$45, -6(%r9,%r8)
	jne	LBB3_68
## %bb.48:
	cmpb	$45, -5(%r9,%r8)
	jne	LBB3_68
## %bb.49:
	cmpb	$45, -4(%r9,%r8)
	jne	LBB3_68
## %bb.50:
	cmpb	$45, -3(%r9,%r8)
	jne	LBB3_68
## %bb.51:
	cmpb	$45, -2(%r9,%r8)
	jne	LBB3_68
## %bb.52:
	cmpb	$10, -1(%r9,%r8)
	jne	LBB3_68
## %bb.53:
	addq	$17, %r15
	leaq	-88(%rbp), %rdi
	movq	%r15, %rdx
	movq	%r12, %rcx
	callq	_mk_fn28
	cmpb	$0, -88(%rbp)
	je	LBB3_73
## %bb.54:
	movq	-80(%rbp), %rcx
	movq	%rcx, %rax
	shrq	$2, %rax
	leaq	(%rax,%rax,2), %r13
	subq	-72(%rbp), %r13
	movl	$5, %edx
	cmpq	%r14, %r13
	movl	$1, %eax
	ja	LBB3_70
## %bb.55:
	movq	%r13, (%rsp)
	leaq	-64(%rbp), %rdi
	movq	%r15, %rsi
	movq	%r12, %rdx
	movq	%rbx, %r8
	movq	%r14, %r9
	callq	_mk_fn29
	xorl	%eax, %eax
	movq	%r13, %rdx
	jmp	LBB3_70
LBB3_13:
	xorl	%edx, %edx
LBB3_70:
	addq	$56, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB3_68:
	xorl	%edx, %edx
LBB3_69:
	movl	$1, %eax
	jmp	LBB3_70
LBB3_73:
	movl	-84(%rbp), %edx
	jmp	LBB3_69
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_encoded_len   ## -- Begin function makoto_3pem_3pem_encoded_len
	.p2align	4
_makoto_3pem_3pem_encoded_len:          ## @makoto_3pem_3pem_encoded_len
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	leaq	-1(%rdi), %rax
	cmpq	$64, %rax
	setae	%al
	leaq	-1(%rsi), %rcx
	cmpq	$16777216, %rcx                 ## imm = 0x1000000
	setae	%cl
	orb	%al, %cl
	jne	LBB4_1
## %bb.2:
	addl	$2, %esi
	movl	$2863311531, %eax               ## imm = 0xAAAAAAAB
	imulq	%rsi, %rax
	shrq	$32, %rax
	addl	%eax, %eax
	andl	$-4, %eax
	leaq	(%rax,%rdi,2), %rcx
	addl	$63, %eax
	shrl	$6, %eax
	addq	%rcx, %rax
	addq	$32, %rax
	popq	%rbp
	retq
LBB4_1:
	xorl	%eax, %eax
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_encode        ## -- Begin function makoto_3pem_3pem_encode
	.p2align	4
_makoto_3pem_3pem_encode:               ## @makoto_3pem_3pem_encode
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdx, %rcx
	movq	8(%rdi), %r8
	leaq	-1(%r8), %r14
	movl	$1, %eax
	movl	$1, %edx
	cmpq	$63, %r14
	ja	LBB5_136
## %bb.1:
	movq	(%rdi), %rdi
	movzbl	(%rdi), %r9d
	leal	-127(%r9), %r10d
	cmpb	$-94, %r10b
	setb	%r10b
	cmpb	$45, %r9b
	sete	%r9b
	orb	%r10b, %r9b
	jne	LBB5_136
## %bb.2:
	movzbl	-1(%rdi,%r8), %r9d
	leal	-33(%r9), %r10d
	cmpb	$94, %r10b
	setae	%r10b
	cmpb	$45, %r9b
	sete	%r9b
	orb	%r10b, %r9b
	jne	LBB5_136
## %bb.3:
	movq	(%rsi), %rdx
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	movq	8(%rsi), %rbx
	movq	(%rcx), %r11
	movq	8(%rcx), %rsi
	cmpq	$2, %r8
	jb	LBB5_11
## %bb.4:
	movl	$1, %ecx
	jmp	LBB5_5
	.p2align	4
LBB5_10:                                ##   in Loop: Header=BB5_5 Depth=1
	incq	%rcx
	cmpq	%rcx, %r8
	je	LBB5_11
LBB5_5:                                 ## =>This Inner Loop Header: Depth=1
	movzbl	(%rdi,%rcx), %r9d
	cmpl	$45, %r9d
	setne	%dl
	leal	-127(%r9), %r10d
	cmpb	$-94, %r10b
	setae	%r10b
	testb	%r10b, %dl
	jne	LBB5_10
## %bb.6:                               ##   in Loop: Header=BB5_5 Depth=1
	movl	$1, %edx
	cmpl	$45, %r9d
	je	LBB5_8
## %bb.7:                               ##   in Loop: Header=BB5_5 Depth=1
	cmpl	$32, %r9d
	jne	LBB5_136
LBB5_8:                                 ##   in Loop: Header=BB5_5 Depth=1
	movzbl	-1(%rdi,%rcx), %r9d
	cmpb	$45, %r9b
	je	LBB5_136
## %bb.9:                               ##   in Loop: Header=BB5_5 Depth=1
	addb	$-127, %r9b
	cmpb	$-94, %r9b
	jae	LBB5_10
	jmp	LBB5_136
LBB5_11:
	leaq	-1(%rbx), %rcx
	movl	$7, %edx
	cmpq	$16777215, %rcx                 ## imm = 0xFFFFFF
	ja	LBB5_136
## %bb.12:
	leal	2(%rbx), %ecx
	movl	$2863311531, %edx               ## imm = 0xAAAAAAAB
	imulq	%rcx, %rdx
	shrq	$32, %rdx
	addl	%edx, %edx
	andl	$-4, %edx
	leaq	(%rdx,%r8,2), %rcx
	addl	$63, %edx
	shrl	$6, %edx
	addq	%rdx, %rcx
	addq	$32, %rcx
	movl	$5, %edx
	cmpq	%rsi, %rcx
	ja	LBB5_136
## %bb.13:
	movabsq	$5135583711884815661, %rax      ## imm = 0x4745422D2D2D2D2D
	movq	%rax, (%r11)
	movw	$20041, 8(%r11)                 ## imm = 0x4E49
	movb	$32, 10(%r11)
	testq	%r14, %r14
	je	LBB5_14
## %bb.15:
	movl	%r8d, %edx
	andl	$126, %edx
	movl	$11, %r9d
	xorl	%eax, %eax
	jmp	LBB5_16
	.p2align	4
LBB5_20:                                ##   in Loop: Header=BB5_16 Depth=1
	addq	$2, %rax
	cmpq	%rax, %rdx
	je	LBB5_21
LBB5_16:                                ## =>This Inner Loop Header: Depth=1
	cmpq	%rcx, %r9
	jb	LBB5_17
## %bb.18:                              ##   in Loop: Header=BB5_16 Depth=1
	cmpq	%rcx, %r9
	jae	LBB5_20
	jmp	LBB5_19
	.p2align	4
LBB5_17:                                ##   in Loop: Header=BB5_16 Depth=1
	movzbl	(%rdi,%rax), %esi
	movb	%sil, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_20
LBB5_19:                                ##   in Loop: Header=BB5_16 Depth=1
	movzbl	1(%rdi,%rax), %esi
	movb	%sil, (%r11,%r9)
	incq	%r9
	jmp	LBB5_20
LBB5_14:
	movl	$11, %r9d
	xorl	%eax, %eax
LBB5_21:
	testb	$1, %r8b
	je	LBB5_24
## %bb.22:
	cmpq	%rcx, %r9
	jae	LBB5_24
## %bb.23:
	movzbl	(%rdi,%rax), %eax
	movb	%al, (%r11,%r9)
	incq	%r9
LBB5_24:
	cmpq	%rcx, %r9
	jb	LBB5_25
## %bb.26:
	cmpq	%rcx, %r9
	jb	LBB5_27
LBB5_28:
	cmpq	%rcx, %r9
	jb	LBB5_29
LBB5_30:
	cmpq	%rcx, %r9
	jb	LBB5_31
LBB5_32:
	cmpq	%rcx, %r9
	jb	LBB5_33
LBB5_34:
	cmpq	%rcx, %r9
	jae	LBB5_36
LBB5_35:
	movb	$10, (%r11,%r9)
	incq	%r9
LBB5_36:
	leaq	2(%rbx), %rax
	movabsq	$-6148914691236517205, %rdx     ## imm = 0xAAAAAAAAAAAAAAAB
	mulq	%rdx
	testq	%rbx, %rbx
	je	LBB5_94
## %bb.37:
	movq	%r14, -56(%rbp)                 ## 8-byte Spill
	shrq	%rdx
	cmpq	$1, %rdx
	movq	%rdx, -72(%rbp)                 ## 8-byte Spill
	adcq	$0, %rdx
	movq	%rdx, -80(%rbp)                 ## 8-byte Spill
	movl	$1, %r14d
	xorl	%r15d, %r15d
	movq	%r11, -64(%rbp)                 ## 8-byte Spill
	jmp	LBB5_38
	.p2align	4
LBB5_89:                                ##   in Loop: Header=BB5_38 Depth=1
	incq	%r15
	addq	$3, %r14
	cmpq	%r15, -80(%rbp)                 ## 8-byte Folded Reload
	je	LBB5_90
LBB5_38:                                ## =>This Inner Loop Header: Depth=1
	leaq	-1(%r14), %rax
	cmpq	%rbx, %rax
	jae	LBB5_39
## %bb.40:                              ##   in Loop: Header=BB5_38 Depth=1
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	movzbl	-1(%rax,%r14), %r12d
	cmpq	%rbx, %r14
	jb	LBB5_43
LBB5_42:                                ##   in Loop: Header=BB5_38 Depth=1
	xorl	%edx, %edx
	leaq	1(%r14), %rax
	cmpq	%rbx, %rax
	jb	LBB5_46
LBB5_45:                                ##   in Loop: Header=BB5_38 Depth=1
	xorl	%r11d, %r11d
	movl	%r12d, %r13d
	shrb	$2, %r13b
	cmpb	$103, %r12b
	jbe	LBB5_48
LBB5_49:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$-49, %r12b
	ja	LBB5_51
## %bb.50:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$71, %r13b
	jmp	LBB5_54
	.p2align	4
LBB5_39:                                ##   in Loop: Header=BB5_38 Depth=1
	xorl	%r12d, %r12d
	cmpq	%rbx, %r14
	jae	LBB5_42
LBB5_43:                                ##   in Loop: Header=BB5_38 Depth=1
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rax,%r14), %edx
	leaq	1(%r14), %rax
	cmpq	%rbx, %rax
	jae	LBB5_45
LBB5_46:                                ##   in Loop: Header=BB5_38 Depth=1
	movq	-48(%rbp), %rsi                 ## 8-byte Reload
	movzbl	1(%rsi,%r14), %r11d
	movl	%r12d, %r13d
	shrb	$2, %r13b
	cmpb	$103, %r12b
	ja	LBB5_49
LBB5_48:                                ##   in Loop: Header=BB5_38 Depth=1
	addb	$65, %r13b
LBB5_54:                                ##   in Loop: Header=BB5_38 Depth=1
	movl	%edx, %esi
	shrb	$4, %sil
	shlb	$4, %r12b
	orb	%sil, %r12b
	andb	$63, %r12b
	cmpb	$25, %r12b
	ja	LBB5_56
## %bb.55:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$65, %r12b
	movb	$61, %sil
	movb	$61, %r10b
	cmpq	%rbx, %r14
	jb	LBB5_62
	jmp	LBB5_69
	.p2align	4
LBB5_56:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$51, %r12b
	ja	LBB5_58
## %bb.57:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$71, %r12b
	movb	$61, %sil
	movb	$61, %r10b
	cmpq	%rbx, %r14
	jb	LBB5_62
	jmp	LBB5_69
LBB5_51:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$-9, %r12b
	ja	LBB5_53
## %bb.52:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$-4, %r13b
	jmp	LBB5_54
LBB5_58:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$61, %r12b
	ja	LBB5_60
## %bb.59:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$-4, %r12b
	movb	$61, %sil
	movb	$61, %r10b
	cmpq	%rbx, %r14
	jb	LBB5_62
	jmp	LBB5_69
LBB5_53:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$62, %r13b
	setne	%r13b
	shlb	$2, %r13b
	orb	$43, %r13b
	jmp	LBB5_54
LBB5_60:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$62, %r12b
	setne	%r12b
	shlb	$2, %r12b
	orb	$43, %r12b
	movb	$61, %sil
	movb	$61, %r10b
	cmpq	%rbx, %r14
	jae	LBB5_69
	.p2align	4
LBB5_62:                                ##   in Loop: Header=BB5_38 Depth=1
	shlb	$2, %dl
	movl	%r11d, %r10d
	shrb	$6, %r10b
	orb	%dl, %r10b
	andb	$63, %r10b
	cmpb	$25, %r10b
	ja	LBB5_64
## %bb.63:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$65, %r10b
	jmp	LBB5_69
LBB5_64:                                ##   in Loop: Header=BB5_38 Depth=1
	andb	$60, %dl
	cmpb	$51, %dl
	ja	LBB5_66
## %bb.65:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$71, %r10b
	jmp	LBB5_69
LBB5_66:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$61, %r10b
	ja	LBB5_68
## %bb.67:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$-4, %r10b
	jmp	LBB5_69
LBB5_68:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$62, %r10b
	setne	%r10b
	shlb	$2, %r10b
	orb	$43, %r10b
	.p2align	4
LBB5_69:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpq	%rbx, %rax
	jb	LBB5_70
## %bb.77:                              ##   in Loop: Header=BB5_38 Depth=1
	cmpq	%rcx, %r9
	jae	LBB5_78
LBB5_79:                                ##   in Loop: Header=BB5_38 Depth=1
	movq	-64(%rbp), %r11                 ## 8-byte Reload
	movb	%r13b, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jb	LBB5_81
	jmp	LBB5_82
	.p2align	4
LBB5_70:                                ##   in Loop: Header=BB5_38 Depth=1
	andb	$63, %r11b
	cmpb	$25, %r11b
	ja	LBB5_72
## %bb.71:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$65, %r11b
	movl	%r11d, %esi
	cmpq	%rcx, %r9
	jb	LBB5_79
LBB5_78:                                ##   in Loop: Header=BB5_38 Depth=1
	movq	-64(%rbp), %r11                 ## 8-byte Reload
	cmpq	%rcx, %r9
	jae	LBB5_82
LBB5_81:                                ##   in Loop: Header=BB5_38 Depth=1
	movb	%r12b, (%r11,%r9)
	incq	%r9
LBB5_82:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpq	%rcx, %r9
	jb	LBB5_83
## %bb.84:                              ##   in Loop: Header=BB5_38 Depth=1
	cmpq	%rcx, %r9
	jb	LBB5_85
LBB5_86:                                ##   in Loop: Header=BB5_38 Depth=1
	movl	%r15d, %eax
	notl	%eax
	testb	$15, %al
	je	LBB5_87
	jmp	LBB5_89
	.p2align	4
LBB5_83:                                ##   in Loop: Header=BB5_38 Depth=1
	movb	%r10b, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_86
LBB5_85:                                ##   in Loop: Header=BB5_38 Depth=1
	movb	%sil, (%r11,%r9)
	incq	%r9
	movl	%r15d, %eax
	notl	%eax
	testb	$15, %al
	jne	LBB5_89
LBB5_87:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpq	%rcx, %r9
	jae	LBB5_89
## %bb.88:                              ##   in Loop: Header=BB5_38 Depth=1
	movb	$10, (%r11,%r9)
	incq	%r9
	jmp	LBB5_89
LBB5_72:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$51, %r11b
	ja	LBB5_74
## %bb.73:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$71, %r11b
	movl	%r11d, %esi
	cmpq	%rcx, %r9
	jb	LBB5_79
	jmp	LBB5_78
LBB5_74:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$61, %r11b
	ja	LBB5_76
## %bb.75:                              ##   in Loop: Header=BB5_38 Depth=1
	addb	$-4, %r11b
	movl	%r11d, %esi
	cmpq	%rcx, %r9
	jb	LBB5_79
	jmp	LBB5_78
LBB5_76:                                ##   in Loop: Header=BB5_38 Depth=1
	cmpb	$62, %r11b
	setne	%sil
	shlb	$2, %sil
	orb	$43, %sil
	cmpq	%rcx, %r9
	jb	LBB5_79
	jmp	LBB5_78
LBB5_90:
	testb	$15, -72(%rbp)                  ## 1-byte Folded Reload
	je	LBB5_91
## %bb.92:
	cmpq	%rcx, %r9
	movq	-56(%rbp), %r14                 ## 8-byte Reload
	jae	LBB5_94
## %bb.93:
	movb	$10, (%r11,%r9)
	incq	%r9
	jmp	LBB5_94
LBB5_25:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_28
LBB5_27:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_30
LBB5_29:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_32
LBB5_31:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_34
LBB5_33:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jb	LBB5_35
	jmp	LBB5_36
LBB5_91:
	movq	-56(%rbp), %r14                 ## 8-byte Reload
LBB5_94:
	cmpq	%rcx, %r9
	jb	LBB5_95
## %bb.96:
	cmpq	%rcx, %r9
	jb	LBB5_97
LBB5_98:
	cmpq	%rcx, %r9
	jb	LBB5_99
LBB5_100:
	cmpq	%rcx, %r9
	jb	LBB5_101
LBB5_102:
	cmpq	%rcx, %r9
	jb	LBB5_103
LBB5_104:
	cmpq	%rcx, %r9
	jb	LBB5_105
LBB5_106:
	cmpq	%rcx, %r9
	jb	LBB5_107
LBB5_108:
	cmpq	%rcx, %r9
	jb	LBB5_109
LBB5_110:
	cmpq	%rcx, %r9
	jb	LBB5_111
LBB5_112:
	testq	%r14, %r14
	je	LBB5_113
LBB5_114:
	movl	%r8d, %edx
	andl	$126, %edx
	xorl	%eax, %eax
	jmp	LBB5_115
	.p2align	4
LBB5_119:                               ##   in Loop: Header=BB5_115 Depth=1
	addq	$2, %rax
	cmpq	%rax, %rdx
	je	LBB5_120
LBB5_115:                               ## =>This Inner Loop Header: Depth=1
	cmpq	%rcx, %r9
	jb	LBB5_116
## %bb.117:                             ##   in Loop: Header=BB5_115 Depth=1
	cmpq	%rcx, %r9
	jae	LBB5_119
	jmp	LBB5_118
	.p2align	4
LBB5_116:                               ##   in Loop: Header=BB5_115 Depth=1
	movzbl	(%rdi,%rax), %esi
	movb	%sil, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_119
LBB5_118:                               ##   in Loop: Header=BB5_115 Depth=1
	movzbl	1(%rdi,%rax), %esi
	movb	%sil, (%r11,%r9)
	incq	%r9
	jmp	LBB5_119
LBB5_95:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_98
LBB5_97:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_100
LBB5_99:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_102
LBB5_101:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_104
LBB5_103:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_106
LBB5_105:
	movb	$69, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_108
LBB5_107:
	movb	$78, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_110
LBB5_109:
	movb	$68, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_112
LBB5_111:
	movb	$32, (%r11,%r9)
	incq	%r9
	testq	%r14, %r14
	jne	LBB5_114
LBB5_113:
	xorl	%eax, %eax
LBB5_120:
	testb	$1, %r8b
	je	LBB5_123
## %bb.121:
	cmpq	%rcx, %r9
	jae	LBB5_123
## %bb.122:
	movzbl	(%rdi,%rax), %eax
	movb	%al, (%r11,%r9)
	incq	%r9
LBB5_123:
	cmpq	%rcx, %r9
	jb	LBB5_124
## %bb.125:
	cmpq	%rcx, %r9
	jb	LBB5_126
LBB5_127:
	cmpq	%rcx, %r9
	jb	LBB5_128
LBB5_129:
	cmpq	%rcx, %r9
	jb	LBB5_130
LBB5_131:
	cmpq	%rcx, %r9
	jb	LBB5_132
LBB5_133:
	xorl	%eax, %eax
	cmpq	%rcx, %r9
	jae	LBB5_135
LBB5_134:
	movb	$10, (%r11,%r9)
LBB5_135:
	movq	%rcx, %rdx
LBB5_136:
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB5_124:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_127
LBB5_126:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_129
LBB5_128:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_131
LBB5_130:
	movb	$45, (%r11,%r9)
	incq	%r9
	cmpq	%rcx, %r9
	jae	LBB5_133
LBB5_132:
	movb	$45, (%r11,%r9)
	incq	%r9
	xorl	%eax, %eax
	cmpq	%rcx, %r9
	jb	LBB5_134
	jmp	LBB5_135
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_read_tlv      ## -- Begin function makoto_3pem_3pem_read_tlv
	.p2align	4
_makoto_3pem_3pem_read_tlv:             ## @makoto_3pem_3pem_read_tlv
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	8(%rsi), %r10
	cmpq	%r10, %rcx
	seta	%r8b
	movq	%rcx, %rax
	subq	%rdx, %rax
	setbe	%r9b
	orb	%r8b, %r9b
	jne	LBB6_2
## %bb.1:
	cmpq	$1, %rax
	jbe	LBB6_2
## %bb.4:
	movq	(%rsi), %r11
	movzbl	(%r11,%rdx), %r9d
	movl	%r9d, %esi
	notb	%sil
	testb	$31, %sil
	je	LBB6_2
## %bb.5:
	movzbl	1(%r11,%rdx), %r14d
	leaq	2(%rdx), %rsi
	testb	%r14b, %r14b
	js	LBB6_6
## %bb.36:
	subq	%rsi, %rcx
	cmpq	%rcx, %r14
	ja	LBB6_2
LBB6_37:
	addq	%rsi, %r14
	movb	$1, (%rdi)
	movb	%r9b, 1(%rdi)
	movl	$0, 2(%rdi)
	movw	$0, 6(%rdi)
	movq	%rsi, 8(%rdi)
	movq	%r14, 16(%rdi)
	jmp	LBB6_3
LBB6_6:
	movl	%r14d, %r13d
	andl	$127, %r13d
	leaq	-1(%r13), %r8
	cmpq	$4, %r8
	setb	%bl
	addq	$-2, %rax
	cmpq	%r13, %rax
	setae	%al
	testb	%bl, %al
	je	LBB6_2
## %bb.7:
	movq	%rsi, %rax
	cmpq	%r10, %rsi
	jb	LBB6_12
## %bb.8:
	movq	%rdx, %r15
	movq	%rsi, %rax
	orq	%r10, %rax
	shrq	$32, %rax
	je	LBB6_9
## %bb.10:
	movq	%rsi, %rax
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %rax
	jmp	LBB6_11
LBB6_9:
	movl	%esi, %eax
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %eax
LBB6_11:
	movq	%r15, %rdx
LBB6_12:
	cmpb	$0, (%r11,%rax)
	je	LBB6_2
## %bb.13:
	testq	%r8, %r8
	je	LBB6_14
## %bb.15:
	movq	%r13, -48(%rbp)                 ## 8-byte Spill
	movl	%r14d, %r12d
	andl	$126, %r12d
	addq	$3, %rdx
	xorl	%r15d, %r15d
	xorl	%r8d, %r8d
	jmp	LBB6_16
LBB6_24:                                ##   in Loop: Header=BB6_16 Depth=1
	movq	%rdx, %rax
	movq	%rdx, %rbx
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %rax
LBB6_25:                                ##   in Loop: Header=BB6_16 Depth=1
	movq	%rbx, %rdx
LBB6_26:                                ##   in Loop: Header=BB6_16 Depth=1
	shlq	$16, %r15
	shll	$8, %r13d
	orq	%r15, %r13
	movzbl	(%r11,%rax), %r15d
	orq	%r13, %r15
	addq	$2, %r8
	addq	$2, %rdx
	cmpq	%r8, %r12
	je	LBB6_27
LBB6_16:                                ## =>This Inner Loop Header: Depth=1
	leaq	-1(%rdx), %rax
	cmpq	%r10, %rax
	jb	LBB6_21
## %bb.17:                              ##   in Loop: Header=BB6_16 Depth=1
	movq	%rdx, %r13
	movq	%rax, %rdx
	orq	%r10, %rdx
	shrq	$32, %rdx
	je	LBB6_18
## %bb.19:                              ##   in Loop: Header=BB6_16 Depth=1
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %rax
	jmp	LBB6_20
LBB6_18:                                ##   in Loop: Header=BB6_16 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %eax
LBB6_20:                                ##   in Loop: Header=BB6_16 Depth=1
	movq	%r13, %rdx
LBB6_21:                                ##   in Loop: Header=BB6_16 Depth=1
	movzbl	(%r11,%rax), %r13d
	movq	%rdx, %rax
	cmpq	%r10, %rdx
	jb	LBB6_26
## %bb.22:                              ##   in Loop: Header=BB6_16 Depth=1
	movq	%rdx, %rax
	orq	%r10, %rax
	shrq	$32, %rax
	jne	LBB6_24
## %bb.23:                              ##   in Loop: Header=BB6_16 Depth=1
	movl	%edx, %eax
	movq	%rdx, %rbx
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %eax
	jmp	LBB6_25
LBB6_27:
	movq	%r15, %r12
	shlq	$8, %r12
	movq	-48(%rbp), %r13                 ## 8-byte Reload
	jmp	LBB6_28
LBB6_14:
	xorl	%r12d, %r12d
                                        ## implicit-def: $r15
	xorl	%r8d, %r8d
LBB6_28:
	testb	$1, %r14b
	movq	%r15, %r14
	je	LBB6_34
## %bb.29:
	addq	%rsi, %r8
	cmpq	%r10, %r8
	jb	LBB6_33
## %bb.30:
	movq	%r8, %rax
	orq	%r10, %rax
	shrq	$32, %rax
	je	LBB6_31
## %bb.32:
	movq	%r8, %rax
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %r8
	jmp	LBB6_33
LBB6_31:
	movl	%r8d, %eax
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %r8d
LBB6_33:
	movzbl	(%r11,%r8), %eax
	orq	%rax, %r12
	movq	%r12, %r14
LBB6_34:
	cmpq	$127, %r14
	jbe	LBB6_2
## %bb.35:
	addq	%r13, %rsi
	subq	%rsi, %rcx
	cmpq	%rcx, %r14
	jbe	LBB6_37
LBB6_2:
	xorps	%xmm0, %xmm0
	movups	%xmm0, (%rdi)
	movq	$0, 16(%rdi)
LBB6_3:
	movq	%rdi, %rax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn9
_mk_fn9:                                ## @mk_fn9
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdx, %r10
	cmpq	%rdx, %r8
	seta	%al
	movq	%r8, %r11
	subq	%rcx, %r11
	setbe	%dl
	orb	%al, %dl
	jne	LBB7_2
## %bb.1:
	cmpq	$1, %r11
	jbe	LBB7_2
## %bb.4:
	movzbl	(%rsi,%rcx), %ebx
	movl	%ebx, %eax
	notb	%al
	testb	$31, %al
	je	LBB7_2
## %bb.5:
	leaq	1(%rcx), %rax
	cmpq	%r10, %rax
	jb	LBB7_9
## %bb.6:
	movq	%rax, %rdx
	orq	%r10, %rdx
	shrq	$32, %rdx
	je	LBB7_7
## %bb.8:
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %rax
LBB7_9:
	movzbl	(%rsi,%rax), %r15d
	leaq	2(%rcx), %r9
	testb	%r15b, %r15b
	js	LBB7_10
LBB7_37:
	subq	%r9, %r8
	cmpq	%r8, %r15
	ja	LBB7_2
LBB7_38:
	addq	%r9, %r15
	movb	$1, (%rdi)
	movb	%bl, 1(%rdi)
	movl	$0, 2(%rdi)
	movw	$0, 6(%rdi)
	movq	%r9, 8(%rdi)
	movq	%r15, 16(%rdi)
	jmp	LBB7_3
LBB7_7:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r15d
	leaq	2(%rcx), %r9
	testb	%r15b, %r15b
	jns	LBB7_37
LBB7_10:
	movl	%r15d, %r14d
	andl	$127, %r14d
	leaq	-1(%r14), %r12
	cmpq	$4, %r12
	setb	%al
	addq	$-2, %r11
	cmpq	%r14, %r11
	setae	%dl
	testb	%al, %dl
	je	LBB7_2
## %bb.11:
	movq	%r9, %rdx
	cmpq	%r10, %r9
	jb	LBB7_15
## %bb.12:
	movq	%r9, %rax
	orq	%r10, %rax
	shrq	$32, %rax
	je	LBB7_13
## %bb.14:
	movq	%r9, %rax
	xorl	%edx, %edx
	divq	%r10
	jmp	LBB7_15
LBB7_13:
	movl	%r9d, %eax
	xorl	%edx, %edx
	divl	%r10d
                                        ## kill: def $edx killed $edx def $rdx
LBB7_15:
	cmpb	$0, (%rsi,%rdx)
	je	LBB7_2
## %bb.16:
	testq	%r12, %r12
	je	LBB7_17
## %bb.18:
	movq	%r14, -48(%rbp)                 ## 8-byte Spill
	movl	%r15d, %r13d
	andl	$126, %r13d
	addq	$3, %rcx
	xorl	%r12d, %r12d
	xorl	%r11d, %r11d
	jmp	LBB7_19
LBB7_26:                                ##   in Loop: Header=BB7_19 Depth=1
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%r10
LBB7_27:                                ##   in Loop: Header=BB7_19 Depth=1
	shlq	$16, %r12
	shll	$8, %r14d
	orq	%r12, %r14
	movzbl	(%rsi,%rdx), %r12d
	orq	%r14, %r12
	addq	$2, %r11
	addq	$2, %rcx
	cmpq	%r11, %r13
	je	LBB7_28
LBB7_19:                                ## =>This Inner Loop Header: Depth=1
	leaq	-1(%rcx), %rax
	cmpq	%r10, %rax
	jb	LBB7_23
## %bb.20:                              ##   in Loop: Header=BB7_19 Depth=1
	movq	%rax, %rdx
	orq	%r10, %rdx
	shrq	$32, %rdx
	je	LBB7_21
## %bb.22:                              ##   in Loop: Header=BB7_19 Depth=1
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %rax
LBB7_23:                                ##   in Loop: Header=BB7_19 Depth=1
	movzbl	(%rsi,%rax), %r14d
	movq	%rcx, %rdx
	cmpq	%r10, %rcx
	jb	LBB7_27
LBB7_24:                                ##   in Loop: Header=BB7_19 Depth=1
	movq	%rcx, %rax
	orq	%r10, %rax
	shrq	$32, %rax
	jne	LBB7_26
## %bb.25:                              ##   in Loop: Header=BB7_19 Depth=1
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%r10d
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB7_27
LBB7_21:                                ##   in Loop: Header=BB7_19 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r14d
	movq	%rcx, %rdx
	cmpq	%r10, %rcx
	jb	LBB7_27
	jmp	LBB7_24
LBB7_28:
	movq	%r12, %rcx
	shlq	$8, %rcx
	movq	-48(%rbp), %r14                 ## 8-byte Reload
	jmp	LBB7_29
LBB7_17:
	xorl	%ecx, %ecx
                                        ## implicit-def: $r12
	xorl	%r11d, %r11d
LBB7_29:
	testb	$1, %r15b
	movq	%r12, %r15
	je	LBB7_35
## %bb.30:
	addq	%r9, %r11
	cmpq	%r10, %r11
	jb	LBB7_34
## %bb.31:
	movq	%r11, %rax
	orq	%r10, %rax
	shrq	$32, %rax
	je	LBB7_32
## %bb.33:
	movq	%r11, %rax
	xorl	%edx, %edx
	divq	%r10
	movq	%rdx, %r11
	jmp	LBB7_34
LBB7_32:
	movl	%r11d, %eax
	xorl	%edx, %edx
	divl	%r10d
	movl	%edx, %r11d
LBB7_34:
	movzbl	(%rsi,%r11), %eax
	orq	%rax, %rcx
	movq	%rcx, %r15
LBB7_35:
	cmpq	$127, %r15
	jbe	LBB7_2
## %bb.36:
	addq	%r14, %r9
	subq	%r9, %r8
	cmpq	%r8, %r15
	jbe	LBB7_38
LBB7_2:
	xorps	%xmm0, %xmm0
	movups	%xmm0, (%rdi)
	movq	$0, 16(%rdi)
LBB7_3:
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_ed25519_public ## -- Begin function makoto_3pem_3pem_ed25519_public
	.p2align	4
_makoto_3pem_3pem_ed25519_public:       ## @makoto_3pem_3pem_ed25519_public
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn10                        ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn10
_mk_fn10:                               ## @mk_fn10
	.cfi_startproc
## %bb.0:
	movl	$7, %edx
	movl	$1, %eax
	cmpq	$44, 8(%rdi)
	jne	LBB9_16
## %bb.1:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	movq	(%rdi), %rcx
	movl	$9, %edx
	cmpb	$48, (%rcx)
	jne	LBB9_15
## %bb.2:
	cmpb	$42, 1(%rcx)
	jne	LBB9_15
## %bb.3:
	cmpb	$48, 2(%rcx)
	jne	LBB9_15
## %bb.4:
	cmpb	$5, 3(%rcx)
	jne	LBB9_15
## %bb.5:
	cmpb	$6, 4(%rcx)
	jne	LBB9_15
## %bb.6:
	cmpb	$3, 5(%rcx)
	jne	LBB9_15
## %bb.7:
	cmpb	$43, 6(%rcx)
	jne	LBB9_15
## %bb.8:
	cmpb	$101, 7(%rcx)
	jne	LBB9_15
## %bb.9:
	cmpb	$112, 8(%rcx)
	jne	LBB9_15
## %bb.10:
	cmpb	$3, 9(%rcx)
	jne	LBB9_15
## %bb.11:
	cmpb	$33, 10(%rcx)
	jne	LBB9_15
## %bb.12:
	cmpb	$0, 11(%rcx)
	jne	LBB9_15
## %bb.13:
	movl	$5, %edx
	cmpq	$32, 8(%rsi)
	jb	LBB9_15
## %bb.14:
	movq	(%rsi), %rax
	movzbl	12(%rcx), %edx
	movb	%dl, (%rax)
	movzbl	13(%rcx), %edx
	movb	%dl, 1(%rax)
	movzbl	14(%rcx), %edx
	movb	%dl, 2(%rax)
	movzbl	15(%rcx), %edx
	movb	%dl, 3(%rax)
	movzbl	16(%rcx), %edx
	movb	%dl, 4(%rax)
	movzbl	17(%rcx), %edx
	movb	%dl, 5(%rax)
	movzbl	18(%rcx), %edx
	movb	%dl, 6(%rax)
	movzbl	19(%rcx), %edx
	movb	%dl, 7(%rax)
	movzbl	20(%rcx), %edx
	movb	%dl, 8(%rax)
	movzbl	21(%rcx), %edx
	movb	%dl, 9(%rax)
	movzbl	22(%rcx), %edx
	movb	%dl, 10(%rax)
	movzbl	23(%rcx), %edx
	movb	%dl, 11(%rax)
	movzbl	24(%rcx), %edx
	movb	%dl, 12(%rax)
	movzbl	25(%rcx), %edx
	movb	%dl, 13(%rax)
	movzbl	26(%rcx), %edx
	movb	%dl, 14(%rax)
	movzbl	27(%rcx), %edx
	movb	%dl, 15(%rax)
	movzbl	28(%rcx), %edx
	movb	%dl, 16(%rax)
	movzbl	29(%rcx), %edx
	movb	%dl, 17(%rax)
	movzbl	30(%rcx), %edx
	movb	%dl, 18(%rax)
	movzbl	31(%rcx), %edx
	movb	%dl, 19(%rax)
	movzbl	32(%rcx), %edx
	movb	%dl, 20(%rax)
	movzbl	33(%rcx), %edx
	movb	%dl, 21(%rax)
	movzbl	34(%rcx), %edx
	movb	%dl, 22(%rax)
	movzbl	35(%rcx), %edx
	movb	%dl, 23(%rax)
	movzbl	36(%rcx), %edx
	movb	%dl, 24(%rax)
	movzbl	37(%rcx), %edx
	movb	%dl, 25(%rax)
	movzbl	38(%rcx), %edx
	movb	%dl, 26(%rax)
	movzbl	39(%rcx), %edx
	movb	%dl, 27(%rax)
	movzbl	40(%rcx), %edx
	movb	%dl, 28(%rax)
	movzbl	41(%rcx), %edx
	movb	%dl, 29(%rax)
	movzbl	42(%rcx), %edx
	movb	%dl, 30(%rax)
	movzbl	43(%rcx), %ecx
	movb	%cl, 31(%rax)
	movl	$32, %edx
	xorl	%eax, %eax
LBB9_15:
	popq	%rbp
LBB9_16:
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_ed25519_private ## -- Begin function makoto_3pem_3pem_ed25519_private
	.p2align	4
_makoto_3pem_3pem_ed25519_private:      ## @makoto_3pem_3pem_ed25519_private
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn11                        ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn11
_mk_fn11:                               ## @mk_fn11
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$40, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	(%rdi), %rcx
	movq	8(%rdi), %r9
	movq	(%rsi), %rdi
	movq	8(%rsi), %rsi
	movl	$1, %eax
	cmpq	$48, %r9
	je	LBB11_24
## %bb.1:
	movq	%rdx, %r8
	movl	$7, %edx
	cmpq	$83, %r9
	jne	LBB11_43
## %bb.2:
	movl	$9, %edx
	cmpb	$48, (%rcx)
	jne	LBB11_43
## %bb.3:
	cmpb	$81, 1(%rcx)
	jne	LBB11_43
## %bb.4:
	cmpb	$2, 2(%rcx)
	jne	LBB11_43
## %bb.5:
	cmpb	$1, 3(%rcx)
	jne	LBB11_43
## %bb.6:
	cmpb	$1, 4(%rcx)
	jne	LBB11_43
## %bb.7:
	cmpb	$48, 5(%rcx)
	jne	LBB11_43
## %bb.8:
	cmpb	$5, 6(%rcx)
	jne	LBB11_43
## %bb.9:
	cmpb	$6, 7(%rcx)
	jne	LBB11_43
## %bb.10:
	cmpb	$3, 8(%rcx)
	jne	LBB11_43
## %bb.11:
	cmpb	$43, 9(%rcx)
	jne	LBB11_43
## %bb.12:
	cmpb	$101, 10(%rcx)
	jne	LBB11_43
## %bb.13:
	cmpb	$112, 11(%rcx)
	jne	LBB11_43
## %bb.14:
	cmpb	$4, 12(%rcx)
	jne	LBB11_43
## %bb.15:
	cmpb	$34, 13(%rcx)
	jne	LBB11_43
## %bb.16:
	cmpb	$4, 14(%rcx)
	jne	LBB11_43
## %bb.17:
	cmpb	$32, 15(%rcx)
	jne	LBB11_43
## %bb.18:
	movl	$11, %edx
	cmpb	$-127, 48(%rcx)
	jne	LBB11_43
## %bb.19:
	cmpb	$33, 49(%rcx)
	jne	LBB11_43
## %bb.20:
	cmpb	$0, 50(%rcx)
	jne	LBB11_43
## %bb.21:
	movl	$5, %edx
	cmpq	$32, %rsi
	jb	LBB11_43
## %bb.22:
	cmpq	$32, 8(%r8)
	jb	LBB11_43
## %bb.23:
	movq	(%r8), %rax
	movzbl	16(%rcx), %edx
	movb	%dl, (%rdi)
	movzbl	17(%rcx), %edx
	movb	%dl, 1(%rdi)
	movzbl	18(%rcx), %edx
	movb	%dl, 2(%rdi)
	movzbl	19(%rcx), %edx
	movb	%dl, 3(%rdi)
	movzbl	20(%rcx), %edx
	movb	%dl, 4(%rdi)
	movzbl	21(%rcx), %edx
	movb	%dl, 5(%rdi)
	movzbl	22(%rcx), %edx
	movb	%dl, 6(%rdi)
	movzbl	23(%rcx), %edx
	movb	%dl, 7(%rdi)
	movzbl	24(%rcx), %edx
	movb	%dl, 8(%rdi)
	movzbl	25(%rcx), %edx
	movb	%dl, 9(%rdi)
	movzbl	26(%rcx), %edx
	movb	%dl, 10(%rdi)
	movzbl	27(%rcx), %edx
	movb	%dl, 11(%rdi)
	movzbl	28(%rcx), %edx
	movb	%dl, 12(%rdi)
	movzbl	29(%rcx), %edx
	movb	%dl, 13(%rdi)
	movzbl	30(%rcx), %edx
	movb	%dl, 14(%rdi)
	movzbl	31(%rcx), %edx
	movb	%dl, 15(%rdi)
	movzbl	32(%rcx), %edx
	movb	%dl, 16(%rdi)
	movzbl	33(%rcx), %edx
	movb	%dl, 17(%rdi)
	movzbl	34(%rcx), %edx
	movb	%dl, 18(%rdi)
	movzbl	35(%rcx), %edx
	movb	%dl, 19(%rdi)
	movzbl	36(%rcx), %edx
	movb	%dl, 20(%rdi)
	movzbl	37(%rcx), %edx
	movb	%dl, 21(%rdi)
	movzbl	38(%rcx), %edx
	movb	%dl, 22(%rdi)
	movzbl	39(%rcx), %edx
	movb	%dl, 23(%rdi)
	movzbl	40(%rcx), %edx
	movb	%dl, 24(%rdi)
	movzbl	41(%rcx), %edx
	movb	%dl, 25(%rdi)
	movzbl	42(%rcx), %edx
	movb	%dl, 26(%rdi)
	movzbl	43(%rcx), %edx
	movb	%dl, 27(%rdi)
	movzbl	44(%rcx), %edx
	movb	%dl, 28(%rdi)
	movzbl	45(%rcx), %edx
	movb	%dl, 29(%rdi)
	movzbl	46(%rcx), %edx
	movb	%dl, 30(%rdi)
	movzbl	47(%rcx), %edx
	movb	%dl, 31(%rdi)
	movl	$32, %edx
	movl	$82, %esi
	movq	%rsi, -208(%rbp)                ## 8-byte Spill
	movl	$81, %esi
	movq	%rsi, -200(%rbp)                ## 8-byte Spill
	movl	$80, %esi
	movq	%rsi, -192(%rbp)                ## 8-byte Spill
	movl	$79, %esi
	movq	%rsi, -184(%rbp)                ## 8-byte Spill
	movl	$78, %esi
	movq	%rsi, -176(%rbp)                ## 8-byte Spill
	movl	$77, %esi
	movq	%rsi, -168(%rbp)                ## 8-byte Spill
	movl	$76, %esi
	movq	%rsi, -160(%rbp)                ## 8-byte Spill
	movl	$75, %esi
	movq	%rsi, -152(%rbp)                ## 8-byte Spill
	movl	$74, %esi
	movq	%rsi, -144(%rbp)                ## 8-byte Spill
	movl	$73, %esi
	movq	%rsi, -136(%rbp)                ## 8-byte Spill
	movl	$72, %esi
	movq	%rsi, -128(%rbp)                ## 8-byte Spill
	movq	%rax, %rdi
	movl	$71, %eax
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movl	$70, %eax
	movq	%rax, -112(%rbp)                ## 8-byte Spill
	movl	$69, %eax
	movq	%rax, -104(%rbp)                ## 8-byte Spill
	movl	$68, %eax
	movq	%rax, -96(%rbp)                 ## 8-byte Spill
	movl	$67, %eax
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movl	$66, %eax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movl	$65, %eax
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	movl	$64, %eax
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	movl	$63, %eax
	movq	%rax, -56(%rbp)                 ## 8-byte Spill
	movl	$62, %eax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movl	$61, %r13d
	movl	$60, %eax
	movl	$59, %esi
	movl	$58, %r8d
	movl	$57, %r9d
	movl	$56, %r10d
	movl	$55, %r11d
	movl	$54, %ebx
	movl	$53, %r14d
	movl	$52, %r15d
	movl	$51, %r12d
	jmp	LBB11_42
LBB11_24:
	movl	$9, %edx
	cmpb	$48, (%rcx)
	jne	LBB11_43
## %bb.25:
	cmpb	$46, 1(%rcx)
	jne	LBB11_43
## %bb.26:
	cmpb	$2, 2(%rcx)
	jne	LBB11_43
## %bb.27:
	cmpb	$1, 3(%rcx)
	jne	LBB11_43
## %bb.28:
	cmpb	$0, 4(%rcx)
	jne	LBB11_43
## %bb.29:
	cmpb	$48, 5(%rcx)
	jne	LBB11_43
## %bb.30:
	cmpb	$5, 6(%rcx)
	jne	LBB11_43
## %bb.31:
	cmpb	$6, 7(%rcx)
	jne	LBB11_43
## %bb.32:
	cmpb	$3, 8(%rcx)
	jne	LBB11_43
## %bb.33:
	cmpb	$43, 9(%rcx)
	jne	LBB11_43
## %bb.34:
	cmpb	$101, 10(%rcx)
	jne	LBB11_43
## %bb.35:
	cmpb	$112, 11(%rcx)
	jne	LBB11_43
## %bb.36:
	cmpb	$4, 12(%rcx)
	jne	LBB11_43
## %bb.37:
	cmpb	$34, 13(%rcx)
	jne	LBB11_43
## %bb.38:
	cmpb	$4, 14(%rcx)
	jne	LBB11_43
## %bb.39:
	cmpb	$32, 15(%rcx)
	jne	LBB11_43
## %bb.40:
	movl	$5, %edx
	cmpq	$32, %rsi
	jb	LBB11_43
## %bb.41:
	movl	$47, %eax
	movq	%rax, -208(%rbp)                ## 8-byte Spill
	movl	$46, %eax
	movq	%rax, -200(%rbp)                ## 8-byte Spill
	movl	$45, %eax
	movq	%rax, -192(%rbp)                ## 8-byte Spill
	movl	$44, %eax
	movq	%rax, -184(%rbp)                ## 8-byte Spill
	movl	$43, %eax
	movq	%rax, -176(%rbp)                ## 8-byte Spill
	movl	$42, %eax
	movq	%rax, -168(%rbp)                ## 8-byte Spill
	movl	$41, %eax
	movq	%rax, -160(%rbp)                ## 8-byte Spill
	movl	$40, %eax
	movq	%rax, -152(%rbp)                ## 8-byte Spill
	movl	$39, %eax
	movq	%rax, -144(%rbp)                ## 8-byte Spill
	movl	$38, %eax
	movq	%rax, -136(%rbp)                ## 8-byte Spill
	movl	$37, %eax
	movq	%rax, -128(%rbp)                ## 8-byte Spill
	movl	$36, %eax
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movl	$35, %eax
	movq	%rax, -112(%rbp)                ## 8-byte Spill
	movl	$34, %eax
	movq	%rax, -104(%rbp)                ## 8-byte Spill
	movl	$33, %eax
	movq	%rax, -96(%rbp)                 ## 8-byte Spill
	movl	$32, %eax
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movl	$31, %eax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movl	$30, %eax
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	movl	$29, %eax
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	movl	$28, %eax
	movq	%rax, -56(%rbp)                 ## 8-byte Spill
	movl	$27, %eax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movl	$26, %r13d
	movl	$25, %eax
	movl	$24, %esi
	movl	$23, %r8d
	movl	$22, %r9d
	movl	$21, %r10d
	movl	$20, %r11d
	movl	$19, %ebx
	movl	$18, %r14d
	movl	$17, %r15d
	movl	$16, %r12d
	xorl	%edx, %edx
LBB11_42:
	movzbl	(%rcx,%r12), %r12d
	movb	%r12b, (%rdi)
	movzbl	(%rcx,%r15), %r15d
	movb	%r15b, 1(%rdi)
	movzbl	(%rcx,%r14), %r14d
	movb	%r14b, 2(%rdi)
	movzbl	(%rcx,%rbx), %ebx
	movb	%bl, 3(%rdi)
	movzbl	(%rcx,%r11), %r11d
	movb	%r11b, 4(%rdi)
	movzbl	(%rcx,%r10), %r10d
	movb	%r10b, 5(%rdi)
	movzbl	(%rcx,%r9), %r9d
	movb	%r9b, 6(%rdi)
	movzbl	(%rcx,%r8), %r8d
	movb	%r8b, 7(%rdi)
	movzbl	(%rcx,%rsi), %esi
	movb	%sil, 8(%rdi)
	movzbl	(%rcx,%rax), %eax
	movb	%al, 9(%rdi)
	movzbl	(%rcx,%r13), %eax
	movb	%al, 10(%rdi)
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 11(%rdi)
	movq	-56(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 12(%rdi)
	movq	-64(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 13(%rdi)
	movq	-72(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 14(%rdi)
	movq	-80(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 15(%rdi)
	movq	-88(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 16(%rdi)
	movq	-96(%rbp), %rax                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 17(%rdi)
	movq	-104(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 18(%rdi)
	movq	-112(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 19(%rdi)
	movq	-120(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 20(%rdi)
	movq	-128(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 21(%rdi)
	movq	-136(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 22(%rdi)
	movq	-144(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 23(%rdi)
	movq	-152(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 24(%rdi)
	movq	-160(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 25(%rdi)
	movq	-168(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 26(%rdi)
	movq	-176(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 27(%rdi)
	movq	-184(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 28(%rdi)
	movq	-192(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 29(%rdi)
	movq	-200(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 30(%rdi)
	movq	-208(%rbp), %rax                ## 8-byte Reload
	movzbl	(%rcx,%rax), %eax
	movb	%al, 31(%rdi)
	xorl	%eax, %eax
LBB11_43:
	addq	$40, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_p256_public   ## -- Begin function makoto_3pem_3pem_p256_public
	.p2align	4
_makoto_3pem_3pem_p256_public:          ## @makoto_3pem_3pem_p256_public
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn12                        ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn12
_mk_fn12:                               ## @mk_fn12
	.cfi_startproc
## %bb.0:
	movl	$7, %edx
	movl	$1, %eax
	cmpq	$91, 8(%rdi)
	jne	LBB13_31
## %bb.1:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	movq	(%rdi), %rcx
	movl	$9, %edx
	cmpb	$48, (%rcx)
	jne	LBB13_30
## %bb.2:
	cmpb	$89, 1(%rcx)
	jne	LBB13_30
## %bb.3:
	cmpb	$48, 2(%rcx)
	jne	LBB13_30
## %bb.4:
	cmpb	$19, 3(%rcx)
	jne	LBB13_30
## %bb.5:
	cmpb	$6, 4(%rcx)
	jne	LBB13_30
## %bb.6:
	cmpb	$7, 5(%rcx)
	jne	LBB13_30
## %bb.7:
	cmpb	$42, 6(%rcx)
	jne	LBB13_30
## %bb.8:
	cmpb	$-122, 7(%rcx)
	jne	LBB13_30
## %bb.9:
	cmpb	$72, 8(%rcx)
	jne	LBB13_30
## %bb.10:
	cmpb	$-50, 9(%rcx)
	jne	LBB13_30
## %bb.11:
	cmpb	$61, 10(%rcx)
	jne	LBB13_30
## %bb.12:
	cmpb	$2, 11(%rcx)
	jne	LBB13_30
## %bb.13:
	cmpb	$1, 12(%rcx)
	jne	LBB13_30
## %bb.14:
	cmpb	$6, 13(%rcx)
	jne	LBB13_30
## %bb.15:
	cmpb	$8, 14(%rcx)
	jne	LBB13_30
## %bb.16:
	cmpb	$42, 15(%rcx)
	jne	LBB13_30
## %bb.17:
	cmpb	$-122, 16(%rcx)
	jne	LBB13_30
## %bb.18:
	cmpb	$72, 17(%rcx)
	jne	LBB13_30
## %bb.19:
	cmpb	$-50, 18(%rcx)
	jne	LBB13_30
## %bb.20:
	cmpb	$61, 19(%rcx)
	jne	LBB13_30
## %bb.21:
	cmpb	$3, 20(%rcx)
	jne	LBB13_30
## %bb.22:
	cmpb	$1, 21(%rcx)
	jne	LBB13_30
## %bb.23:
	cmpb	$7, 22(%rcx)
	jne	LBB13_30
## %bb.24:
	cmpb	$3, 23(%rcx)
	jne	LBB13_30
## %bb.25:
	cmpb	$66, 24(%rcx)
	jne	LBB13_30
## %bb.26:
	cmpb	$0, 25(%rcx)
	jne	LBB13_30
## %bb.27:
	cmpb	$4, 26(%rcx)
	jne	LBB13_30
## %bb.28:
	movl	$5, %edx
	cmpq	$65, 8(%rsi)
	jb	LBB13_30
## %bb.29:
	movq	(%rsi), %rax
	movb	$4, (%rax)
	movzbl	27(%rcx), %edx
	movb	%dl, 1(%rax)
	movzbl	28(%rcx), %edx
	movb	%dl, 2(%rax)
	movzbl	29(%rcx), %edx
	movb	%dl, 3(%rax)
	movzbl	30(%rcx), %edx
	movb	%dl, 4(%rax)
	movzbl	31(%rcx), %edx
	movb	%dl, 5(%rax)
	movzbl	32(%rcx), %edx
	movb	%dl, 6(%rax)
	movzbl	33(%rcx), %edx
	movb	%dl, 7(%rax)
	movzbl	34(%rcx), %edx
	movb	%dl, 8(%rax)
	movzbl	35(%rcx), %edx
	movb	%dl, 9(%rax)
	movzbl	36(%rcx), %edx
	movb	%dl, 10(%rax)
	movzbl	37(%rcx), %edx
	movb	%dl, 11(%rax)
	movzbl	38(%rcx), %edx
	movb	%dl, 12(%rax)
	movzbl	39(%rcx), %edx
	movb	%dl, 13(%rax)
	movzbl	40(%rcx), %edx
	movb	%dl, 14(%rax)
	movzbl	41(%rcx), %edx
	movb	%dl, 15(%rax)
	movzbl	42(%rcx), %edx
	movb	%dl, 16(%rax)
	movzbl	43(%rcx), %edx
	movb	%dl, 17(%rax)
	movzbl	44(%rcx), %edx
	movb	%dl, 18(%rax)
	movzbl	45(%rcx), %edx
	movb	%dl, 19(%rax)
	movzbl	46(%rcx), %edx
	movb	%dl, 20(%rax)
	movzbl	47(%rcx), %edx
	movb	%dl, 21(%rax)
	movzbl	48(%rcx), %edx
	movb	%dl, 22(%rax)
	movzbl	49(%rcx), %edx
	movb	%dl, 23(%rax)
	movzbl	50(%rcx), %edx
	movb	%dl, 24(%rax)
	movzbl	51(%rcx), %edx
	movb	%dl, 25(%rax)
	movzbl	52(%rcx), %edx
	movb	%dl, 26(%rax)
	movzbl	53(%rcx), %edx
	movb	%dl, 27(%rax)
	movzbl	54(%rcx), %edx
	movb	%dl, 28(%rax)
	movzbl	55(%rcx), %edx
	movb	%dl, 29(%rax)
	movzbl	56(%rcx), %edx
	movb	%dl, 30(%rax)
	movzbl	57(%rcx), %edx
	movb	%dl, 31(%rax)
	movzbl	58(%rcx), %edx
	movb	%dl, 32(%rax)
	movzbl	59(%rcx), %edx
	movb	%dl, 33(%rax)
	movzbl	60(%rcx), %edx
	movb	%dl, 34(%rax)
	movzbl	61(%rcx), %edx
	movb	%dl, 35(%rax)
	movzbl	62(%rcx), %edx
	movb	%dl, 36(%rax)
	movzbl	63(%rcx), %edx
	movb	%dl, 37(%rax)
	movzbl	64(%rcx), %edx
	movb	%dl, 38(%rax)
	movzbl	65(%rcx), %edx
	movb	%dl, 39(%rax)
	movzbl	66(%rcx), %edx
	movb	%dl, 40(%rax)
	movzbl	67(%rcx), %edx
	movb	%dl, 41(%rax)
	movzbl	68(%rcx), %edx
	movb	%dl, 42(%rax)
	movzbl	69(%rcx), %edx
	movb	%dl, 43(%rax)
	movzbl	70(%rcx), %edx
	movb	%dl, 44(%rax)
	movzbl	71(%rcx), %edx
	movb	%dl, 45(%rax)
	movzbl	72(%rcx), %edx
	movb	%dl, 46(%rax)
	movzbl	73(%rcx), %edx
	movb	%dl, 47(%rax)
	movzbl	74(%rcx), %edx
	movb	%dl, 48(%rax)
	movzbl	75(%rcx), %edx
	movb	%dl, 49(%rax)
	movzbl	76(%rcx), %edx
	movb	%dl, 50(%rax)
	movzbl	77(%rcx), %edx
	movb	%dl, 51(%rax)
	movzbl	78(%rcx), %edx
	movb	%dl, 52(%rax)
	movzbl	79(%rcx), %edx
	movb	%dl, 53(%rax)
	movzbl	80(%rcx), %edx
	movb	%dl, 54(%rax)
	movzbl	81(%rcx), %edx
	movb	%dl, 55(%rax)
	movzbl	82(%rcx), %edx
	movb	%dl, 56(%rax)
	movzbl	83(%rcx), %edx
	movb	%dl, 57(%rax)
	movzbl	84(%rcx), %edx
	movb	%dl, 58(%rax)
	movzbl	85(%rcx), %edx
	movb	%dl, 59(%rax)
	movzbl	86(%rcx), %edx
	movb	%dl, 60(%rax)
	movzbl	87(%rcx), %edx
	movb	%dl, 61(%rax)
	movzbl	88(%rcx), %edx
	movb	%dl, 62(%rax)
	movzbl	89(%rcx), %edx
	movb	%dl, 63(%rax)
	movzbl	90(%rcx), %ecx
	movb	%cl, 64(%rax)
	movl	$65, %edx
	xorl	%eax, %eax
LBB13_30:
	popq	%rbp
LBB13_31:
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_p256_private  ## -- Begin function makoto_3pem_3pem_p256_private
	.p2align	4
_makoto_3pem_3pem_p256_private:         ## @makoto_3pem_3pem_p256_private
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn13                        ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ## -- Begin function mk_fn13
LCPI15_0:
	.long	0                               ## 0x0
	.long	8                               ## 0x8
	.space	4
	.space	4
LCPI15_1:
	.long	0                               ## 0x0
	.long	10                              ## 0xa
	.space	4
	.space	4
LCPI15_2:
	.long	0                               ## 0x0
	.long	9                               ## 0x9
	.space	4
	.space	4
LCPI15_3:
	.long	0                               ## 0x0
	.long	6                               ## 0x6
	.space	4
	.space	4
LCPI15_4:
	.long	0                               ## 0x0
	.long	6                               ## 0x6
	.long	0                               ## 0x0
	.long	0                               ## 0x0
LCPI15_5:
	.long	0                               ## 0x0
	.long	10                              ## 0xa
	.long	0                               ## 0x0
	.long	0                               ## 0x0
LCPI15_6:
	.long	0                               ## 0x0
	.long	8                               ## 0x8
	.long	0                               ## 0x0
	.long	0                               ## 0x0
LCPI15_7:
	.long	0                               ## 0x0
	.long	9                               ## 0x9
	.long	0                               ## 0x0
	.long	0                               ## 0x0
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	4
_mk_fn13:                               ## @mk_fn13
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r12
	pushq	%rbx
	subq	$160, %rsp
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	(%rdx), %xmm0
	movaps	%xmm0, -144(%rbp)
	cmpq	$67, -120(%rbp)
	jae	LBB15_2
## %bb.1:
	movl	$6, %edx
	movl	$1, %eax
	jmp	LBB15_138
LBB15_2:
	movups	(%rdi), %xmm0
	movaps	%xmm0, -112(%rbp)
	movq	-104(%rbp), %rbx
	cmpq	$2, %rbx
	jb	LBB15_30
## %bb.3:
	movq	-112(%rbp), %rsi
	movzbl	(%rsi), %r9d
	movl	%r9d, %eax
	notb	%al
	testb	$31, %al
	jne	LBB15_4
LBB15_30:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -64(%rbp)
	movq	$0, -48(%rbp)
	movsd	LCPI15_4(%rip), %xmm0           ## xmm0 = [0,6,0,0]
LBB15_137:
	movlps	%xmm0, -96(%rbp)
	movaps	-64(%rbp), %xmm0
	movups	%xmm0, -88(%rbp)
	movq	-48(%rbp), %rax
	movq	%rax, -72(%rbp)
	movups	-96(%rbp), %xmm0
	movups	-80(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-128(%rbp), %rdi
	leaq	-160(%rbp), %rsi
	leaq	-144(%rbp), %rdx
	callq	_mk_fn41
	movl	%edx, %edx
LBB15_138:
	addq	$160, %rsp
	popq	%rbx
	popq	%r12
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB15_4:
	movzbl	1(%rsi), %r8d
	movl	$2, %ecx
	testb	%r8b, %r8b
	js	LBB15_5
## %bb.28:
	cmpb	$48, %r9b
	jne	LBB15_30
LBB15_29:
	movq	%rbx, %rax
	subq	%rcx, %rax
	cmpq	%rax, %r8
	ja	LBB15_30
## %bb.31:
	leaq	(%rcx,%r8), %rax
	cmpq	%rbx, %rax
	jne	LBB15_32
## %bb.33:
	cmpq	$2, %r8
	jb	LBB15_30
## %bb.34:
	cmpq	%rcx, %rbx
	jbe	LBB15_30
## %bb.35:
	movzbl	(%rsi,%rcx), %r10d
	movl	%r10d, %eax
	notb	%al
	testb	$31, %al
	je	LBB15_30
## %bb.36:
	leaq	1(%rcx), %rax
	cmpq	%rbx, %rax
	jb	LBB15_40
## %bb.37:
	movq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB15_38
## %bb.39:
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB15_40
LBB15_5:
	movl	%r8d, %ecx
	andl	$127, %ecx
	leaq	-1(%rcx), %rax
	cmpq	$4, %rax
	setae	%dl
	leaq	-2(%rbx), %rdi
	cmpq	%rcx, %rdi
	setb	%dil
	orb	%dl, %dil
	jne	LBB15_30
## %bb.6:
	xorl	%edx, %edx
	cmpq	$2, %rbx
	setne	%dl
	cmpb	$0, (%rsi,%rdx,2)
	je	LBB15_30
## %bb.7:
	testq	%rax, %rax
	je	LBB15_8
## %bb.9:
	movl	%r8d, %r11d
	andl	$126, %r11d
	negq	%r11
	movl	$2, %edi
	xorl	%r10d, %r10d
	jmp	LBB15_10
LBB15_17:                               ##   in Loop: Header=BB15_10 Depth=1
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
LBB15_18:                               ##   in Loop: Header=BB15_10 Depth=1
	shlq	$16, %r10
	shll	$8, %r14d
	orq	%r10, %r14
	movzbl	(%rsi,%rax), %r10d
	orq	%r14, %r10
	leaq	(%r11,%rdi), %rax
	addq	$2, %rax
	addq	$2, %rdi
	cmpq	$2, %rax
	je	LBB15_19
LBB15_10:                               ## =>This Inner Loop Header: Depth=1
	movq	%rdi, %rdx
	cmpq	%rbx, %rdi
	jb	LBB15_14
## %bb.11:                              ##   in Loop: Header=BB15_10 Depth=1
	movq	%rdi, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_12
## %bb.13:                              ##   in Loop: Header=BB15_10 Depth=1
	movq	%rdi, %rax
	xorl	%edx, %edx
	divq	%rbx
LBB15_14:                               ##   in Loop: Header=BB15_10 Depth=1
	movzbl	(%rsi,%rdx), %r14d
	leaq	1(%rdi), %rax
	cmpq	%rbx, %rax
	jb	LBB15_18
LBB15_15:                               ##   in Loop: Header=BB15_10 Depth=1
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	jne	LBB15_17
## %bb.16:                              ##   in Loop: Header=BB15_10 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
	jmp	LBB15_18
LBB15_12:                               ##   in Loop: Header=BB15_10 Depth=1
	movl	%edi, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
	movzbl	(%rsi,%rdx), %r14d
	leaq	1(%rdi), %rax
	cmpq	%rbx, %rax
	jb	LBB15_18
	jmp	LBB15_15
LBB15_19:
	movq	%r10, %r11
	shlq	$8, %r11
	jmp	LBB15_20
LBB15_8:
	movl	$2, %edi
	xorl	%r11d, %r11d
                                        ## implicit-def: $r10
LBB15_20:
	testb	$1, %r8b
	movq	%r10, %r8
	je	LBB15_26
## %bb.21:
	cmpq	%rbx, %rdi
	jb	LBB15_25
## %bb.22:
	movq	%rdi, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_23
## %bb.24:
	movq	%rdi, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rdi
	jmp	LBB15_25
LBB15_23:
	movl	%edi, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %edi
LBB15_25:
	movzbl	(%rsi,%rdi), %eax
	orq	%rax, %r11
	movq	%r11, %r8
LBB15_26:
	cmpq	$128, %r8
	jb	LBB15_30
## %bb.27:
	addq	$2, %rcx
	cmpb	$48, %r9b
	je	LBB15_29
	jmp	LBB15_30
LBB15_38:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB15_40:
	movzbl	(%rsi,%rax), %r9d
	leaq	2(%rcx), %rdi
	testb	%r9b, %r9b
	js	LBB15_41
## %bb.69:
	movq	%rbx, %rax
	subq	%rdi, %rax
	cmpq	%rax, %r9
	ja	LBB15_30
LBB15_70:
	cmpb	$2, %r10b
	jne	LBB15_30
## %bb.71:
	cmpq	$1, %r9
	jne	LBB15_77
## %bb.72:
	movq	%rdi, %rdx
	cmpq	%rdi, %rbx
	ja	LBB15_76
## %bb.73:
	movq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_74
## %bb.75:
	movq	%rdi, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB15_76
LBB15_41:
	movl	%r9d, %r11d
	andl	$127, %r11d
	addq	$-2, %r8
	cmpq	%r11, %r8
	jb	LBB15_30
## %bb.42:
	leaq	-1(%r11), %r8
	cmpq	$3, %r8
	ja	LBB15_30
## %bb.43:
	movq	%rdi, %rdx
	cmpq	%rbx, %rdi
	jb	LBB15_47
## %bb.44:
	movq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_45
## %bb.46:
	movq	%rdi, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB15_47
LBB15_45:
	movl	%edi, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB15_47:
	cmpb	$0, (%rsi,%rdx)
	je	LBB15_30
## %bb.48:
	testq	%r8, %r8
	je	LBB15_49
## %bb.50:
	movl	%r9d, %r15d
	andl	$126, %r15d
	addq	$3, %rcx
	xorl	%r14d, %r14d
	xorl	%r8d, %r8d
	jmp	LBB15_51
LBB15_58:                               ##   in Loop: Header=BB15_51 Depth=1
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%rbx
LBB15_59:                               ##   in Loop: Header=BB15_51 Depth=1
	shlq	$16, %r14
	shll	$8, %r12d
	orq	%r14, %r12
	movzbl	(%rsi,%rdx), %r14d
	orq	%r12, %r14
	addq	$2, %r8
	addq	$2, %rcx
	cmpq	%r8, %r15
	je	LBB15_60
LBB15_51:                               ## =>This Inner Loop Header: Depth=1
	leaq	-1(%rcx), %rax
	cmpq	%rbx, %rax
	jb	LBB15_55
## %bb.52:                              ##   in Loop: Header=BB15_51 Depth=1
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB15_53
## %bb.54:                              ##   in Loop: Header=BB15_51 Depth=1
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB15_55
LBB15_53:                               ##   in Loop: Header=BB15_51 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB15_55:                               ##   in Loop: Header=BB15_51 Depth=1
	movzbl	(%rsi,%rax), %r12d
	movq	%rcx, %rdx
	cmpq	%rbx, %rcx
	jb	LBB15_59
## %bb.56:                              ##   in Loop: Header=BB15_51 Depth=1
	movq	%rcx, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	jne	LBB15_58
## %bb.57:                              ##   in Loop: Header=BB15_51 Depth=1
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB15_59
LBB15_60:
	movq	%r14, %rcx
	shlq	$8, %rcx
	jmp	LBB15_61
LBB15_49:
	xorl	%ecx, %ecx
                                        ## implicit-def: $r14
	xorl	%r8d, %r8d
LBB15_61:
	testb	$1, %r9b
	movq	%r14, %r9
	je	LBB15_67
## %bb.62:
	addq	%rdi, %r8
	cmpq	%rbx, %r8
	jb	LBB15_66
## %bb.63:
	movq	%r8, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_64
## %bb.65:
	movq	%r8, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %r8
	jmp	LBB15_66
LBB15_74:
	movl	%edi, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB15_76:
	cmpb	$0, (%rsi,%rdx)
	je	LBB15_78
LBB15_77:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -64(%rbp)
	movq	$0, -48(%rbp)
	movsd	LCPI15_5(%rip), %xmm0           ## xmm0 = [0,10,0,0]
	jmp	LBB15_137
LBB15_78:
	leaq	(%rdi,%r9), %rcx
	movq	%rbx, %rax
	subq	%rcx, %rax
	jbe	LBB15_30
## %bb.79:
	cmpq	$2, %rax
	jb	LBB15_30
## %bb.80:
	movzbl	(%rsi,%rcx), %r11d
	movl	%r11d, %edx
	notb	%dl
	testb	$31, %dl
	je	LBB15_30
## %bb.81:
	movzbl	1(%rsi,%rcx), %r10d
	addq	$2, %rcx
	testb	%r10b, %r10b
	js	LBB15_82
## %bb.110:
	movq	%rbx, %rax
	subq	%rcx, %rax
	cmpq	%rax, %r10
	ja	LBB15_30
LBB15_111:
	cmpb	$48, %r11b
	jne	LBB15_30
## %bb.112:
	cmpq	$19, %r10
	jne	LBB15_139
## %bb.113:
	cmpq	%rcx, %rbx
	jb	LBB15_139
## %bb.114:
	cmpb	$6, (%rsi,%rcx)
	jne	LBB15_139
## %bb.115:
	cmpb	$7, 1(%rsi,%rcx)
	jne	LBB15_139
## %bb.116:
	cmpb	$42, 2(%rsi,%rcx)
	jne	LBB15_139
## %bb.117:
	cmpb	$-122, 3(%rsi,%rcx)
	jne	LBB15_139
## %bb.118:
	cmpb	$72, 4(%rsi,%rcx)
	jne	LBB15_139
## %bb.119:
	cmpb	$-50, 5(%rsi,%rcx)
	jne	LBB15_139
## %bb.120:
	cmpb	$61, 6(%rsi,%rcx)
	jne	LBB15_139
## %bb.121:
	cmpb	$2, 7(%rsi,%rcx)
	jne	LBB15_139
## %bb.122:
	cmpb	$1, 8(%rsi,%rcx)
	jne	LBB15_139
## %bb.123:
	cmpb	$6, 9(%rsi,%rcx)
	jne	LBB15_139
## %bb.124:
	cmpb	$8, 10(%rsi,%rcx)
	jne	LBB15_139
## %bb.125:
	cmpb	$42, 11(%rsi,%rcx)
	jne	LBB15_139
## %bb.126:
	cmpb	$-122, 12(%rsi,%rcx)
	jne	LBB15_139
## %bb.127:
	cmpb	$72, 13(%rsi,%rcx)
	jne	LBB15_139
## %bb.128:
	cmpb	$-50, 14(%rsi,%rcx)
	jne	LBB15_139
## %bb.129:
	cmpb	$61, 15(%rsi,%rcx)
	jne	LBB15_139
## %bb.130:
	cmpb	$3, 16(%rsi,%rcx)
	jne	LBB15_139
## %bb.131:
	cmpb	$1, 17(%rsi,%rcx)
	jne	LBB15_139
## %bb.132:
	cmpb	$7, 18(%rsi,%rcx)
	jne	LBB15_139
## %bb.133:
	addq	%r10, %rcx
	leaq	-96(%rbp), %rdi
	movq	%rbx, %rdx
	movq	%rbx, %r8
	callq	_mk_fn9
	cmpb	$0, -96(%rbp)
	je	LBB15_30
## %bb.134:
	cmpb	$4, -95(%rbp)
	jne	LBB15_30
## %bb.135:
	cmpq	%rbx, -80(%rbp)
	jne	LBB15_32
## %bb.136:
	movq	-88(%rbp), %rdx
	leaq	-96(%rbp), %rdi
	leaq	-112(%rbp), %rsi
	movq	%rbx, %rcx
	callq	_mk_fn40
	movsd	-96(%rbp), %xmm0                ## xmm0 = mem[0],zero
	movups	-88(%rbp), %xmm1
	movaps	%xmm1, -64(%rbp)
	movq	-72(%rbp), %rax
	movq	%rax, -48(%rbp)
	jmp	LBB15_137
LBB15_32:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -64(%rbp)
	movq	$0, -48(%rbp)
	movsd	LCPI15_6(%rip), %xmm0           ## xmm0 = [0,8,0,0]
	jmp	LBB15_137
LBB15_64:
	movl	%r8d, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %r8d
LBB15_66:
	movzbl	(%rsi,%r8), %eax
	orq	%rax, %rcx
	movq	%rcx, %r9
LBB15_67:
	cmpq	$128, %r9
	jb	LBB15_30
## %bb.68:
	addq	%r11, %rdi
	movq	%rbx, %rax
	subq	%rdi, %rax
	cmpq	%rax, %r9
	ja	LBB15_30
	jmp	LBB15_70
LBB15_82:
	movl	%r10d, %r14d
	andl	$127, %r14d
	addq	$-2, %rax
	cmpq	%r14, %rax
	jb	LBB15_30
## %bb.83:
	leaq	-1(%r14), %r8
	cmpq	$3, %r8
	ja	LBB15_30
## %bb.84:
	movq	%rcx, %rdx
	cmpq	%rbx, %rcx
	jb	LBB15_88
## %bb.85:
	movq	%rcx, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_86
## %bb.87:
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB15_88
LBB15_139:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -64(%rbp)
	movq	$0, -48(%rbp)
	movsd	LCPI15_7(%rip), %xmm0           ## xmm0 = [0,9,0,0]
	jmp	LBB15_137
LBB15_86:
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB15_88:
	cmpb	$0, (%rsi,%rdx)
	je	LBB15_30
## %bb.89:
	testq	%r8, %r8
	je	LBB15_90
## %bb.91:
	movl	%r10d, %r15d
	andl	$126, %r15d
	leaq	(%r9,%rdi), %r8
	addq	$3, %r8
	xorl	%r9d, %r9d
	xorl	%edi, %edi
	jmp	LBB15_92
LBB15_99:                               ##   in Loop: Header=BB15_92 Depth=1
	movq	%r8, %rax
	xorl	%edx, %edx
	divq	%rbx
LBB15_100:                              ##   in Loop: Header=BB15_92 Depth=1
	shlq	$16, %r9
	shll	$8, %r12d
	orq	%r9, %r12
	movzbl	(%rsi,%rdx), %r9d
	orq	%r12, %r9
	addq	$2, %rdi
	addq	$2, %r8
	cmpq	%rdi, %r15
	je	LBB15_101
LBB15_92:                               ## =>This Inner Loop Header: Depth=1
	leaq	-1(%r8), %rax
	cmpq	%rbx, %rax
	jb	LBB15_96
## %bb.93:                              ##   in Loop: Header=BB15_92 Depth=1
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB15_94
## %bb.95:                              ##   in Loop: Header=BB15_92 Depth=1
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB15_96
LBB15_94:                               ##   in Loop: Header=BB15_92 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB15_96:                               ##   in Loop: Header=BB15_92 Depth=1
	movzbl	(%rsi,%rax), %r12d
	movq	%r8, %rdx
	cmpq	%rbx, %r8
	jb	LBB15_100
## %bb.97:                              ##   in Loop: Header=BB15_92 Depth=1
	movq	%r8, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	jne	LBB15_99
## %bb.98:                              ##   in Loop: Header=BB15_92 Depth=1
	movl	%r8d, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB15_100
LBB15_101:
	movq	%r9, %r8
	shlq	$8, %r8
	jmp	LBB15_102
LBB15_90:
	xorl	%r8d, %r8d
                                        ## implicit-def: $r9
	xorl	%edi, %edi
LBB15_102:
	testb	$1, %r10b
	movq	%r9, %r10
	je	LBB15_108
## %bb.103:
	addq	%rcx, %rdi
	cmpq	%rbx, %rdi
	jb	LBB15_107
## %bb.104:
	movq	%rdi, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB15_105
## %bb.106:
	movq	%rdi, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rdi
	jmp	LBB15_107
LBB15_105:
	movl	%edi, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %edi
LBB15_107:
	movzbl	(%rsi,%rdi), %eax
	orq	%rax, %r8
	movq	%r8, %r10
LBB15_108:
	cmpq	$128, %r10
	jb	LBB15_30
## %bb.109:
	addq	%r14, %rcx
	movq	%rbx, %rax
	subq	%rcx, %rax
	cmpq	%rax, %r10
	ja	LBB15_30
	jmp	LBB15_111
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_p256_sec1     ## -- Begin function makoto_3pem_3pem_p256_sec1
	.p2align	4
_makoto_3pem_3pem_p256_sec1:            ## @makoto_3pem_3pem_p256_sec1
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$120, %rsp
	.cfi_offset %rbx, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -32(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -64(%rbp)
	movups	(%rdx), %xmm0
	movaps	%xmm0, -48(%rbp)
	movq	-24(%rbp), %rcx
	cmpq	$39, %rcx
	jae	LBB16_2
## %bb.1:
	movl	$6, %edx
	movl	$1, %eax
	addq	$120, %rsp
	popq	%rbx
	popq	%rbp
	retq
LBB16_2:
	leaq	-96(%rbp), %rdi
	leaq	-32(%rbp), %rbx
	movq	%rbx, %rsi
	xorl	%edx, %edx
	callq	_mk_fn40
	movups	-96(%rbp), %xmm0
	movups	-80(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-64(%rbp), %rsi
	leaq	-48(%rbp), %rdx
	movq	%rbx, %rdi
	callq	_mk_fn41
	movl	%edx, %edx
	addq	$120, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_ed25519_public_pem ## -- Begin function makoto_3pem_3pem_ed25519_public_pem
	.p2align	4
_makoto_3pem_3pem_ed25519_public_pem:   ## @makoto_3pem_3pem_ed25519_public_pem
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$344, %rsp                      ## imm = 0x158
	.cfi_offset %rbx, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -80(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -352(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	leaq	_mk_const9(%rip), %rax
	movq	%rax, -56(%rbp)
	movq	$10, -48(%rbp)
	leaq	-352(%rbp), %rbx
	movq	%rbx, -40(%rbp)
	movq	$256, -32(%rbp)                 ## imm = 0x100
	leaq	-96(%rbp), %rdi
	leaq	-56(%rbp), %rsi
	leaq	-40(%rbp), %rdx
	callq	_mk_fn6
	testl	%eax, %eax
	je	LBB17_2
## %bb.1:
	movl	$1, %eax
	jmp	LBB17_3
LBB17_2:
	cmpq	$256, %rdx                      ## imm = 0x100
	movl	$256, %eax                      ## imm = 0x100
	cmovbq	%rdx, %rax
	movq	%rbx, -24(%rbp)
	movq	%rax, -16(%rbp)
	leaq	-24(%rbp), %rdi
	leaq	-80(%rbp), %rsi
	callq	_mk_fn10
LBB17_3:
	movl	%edx, %edx
	addq	$344, %rsp                      ## imm = 0x158
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_ed25519_private_pem ## -- Begin function makoto_3pem_3pem_ed25519_private_pem
	.p2align	4
_makoto_3pem_3pem_ed25519_private_pem:  ## @makoto_3pem_3pem_ed25519_private_pem
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$360, %rsp                      ## imm = 0x168
	.cfi_offset %rbx, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -112(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	(%rdx), %xmm0
	movaps	%xmm0, -80(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -368(%rbp)
	movaps	%xmm0, -352(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	leaq	_mk_const10(%rip), %rax
	movq	%rax, -56(%rbp)
	movq	$11, -48(%rbp)
	leaq	-368(%rbp), %rbx
	movq	%rbx, -40(%rbp)
	movq	$256, -32(%rbp)                 ## imm = 0x100
	leaq	-112(%rbp), %rdi
	leaq	-56(%rbp), %rsi
	leaq	-40(%rbp), %rdx
	callq	_mk_fn6
	testl	%eax, %eax
	je	LBB18_2
## %bb.1:
	movl	$1, %eax
	jmp	LBB18_3
LBB18_2:
	cmpq	$256, %rdx                      ## imm = 0x100
	movl	$256, %eax                      ## imm = 0x100
	cmovbq	%rdx, %rax
	movq	%rbx, -24(%rbp)
	movq	%rax, -16(%rbp)
	leaq	-24(%rbp), %rdi
	leaq	-96(%rbp), %rsi
	leaq	-80(%rbp), %rdx
	callq	_mk_fn11
LBB18_3:
	movl	%edx, %edx
	addq	$360, %rsp                      ## imm = 0x168
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_p256_public_pem ## -- Begin function makoto_3pem_3pem_p256_public_pem
	.p2align	4
_makoto_3pem_3pem_p256_public_pem:      ## @makoto_3pem_3pem_p256_public_pem
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$344, %rsp                      ## imm = 0x158
	.cfi_offset %rbx, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -80(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -352(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	leaq	_mk_const9(%rip), %rax
	movq	%rax, -56(%rbp)
	movq	$10, -48(%rbp)
	leaq	-352(%rbp), %rbx
	movq	%rbx, -40(%rbp)
	movq	$256, -32(%rbp)                 ## imm = 0x100
	leaq	-96(%rbp), %rdi
	leaq	-56(%rbp), %rsi
	leaq	-40(%rbp), %rdx
	callq	_mk_fn6
	testl	%eax, %eax
	je	LBB19_2
## %bb.1:
	movl	$1, %eax
	jmp	LBB19_3
LBB19_2:
	cmpq	$256, %rdx                      ## imm = 0x100
	movl	$256, %eax                      ## imm = 0x100
	cmovbq	%rdx, %rax
	movq	%rbx, -24(%rbp)
	movq	%rax, -16(%rbp)
	leaq	-24(%rbp), %rdi
	leaq	-80(%rbp), %rsi
	callq	_mk_fn12
LBB19_3:
	movl	%edx, %edx
	addq	$344, %rsp                      ## imm = 0x158
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_p256_private_pem ## -- Begin function makoto_3pem_3pem_p256_private_pem
	.p2align	4
_makoto_3pem_3pem_p256_private_pem:     ## @makoto_3pem_3pem_p256_private_pem
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$360, %rsp                      ## imm = 0x168
	.cfi_offset %rbx, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -112(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	(%rdx), %xmm0
	movaps	%xmm0, -80(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -368(%rbp)
	movaps	%xmm0, -352(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	leaq	_mk_const10(%rip), %rax
	movq	%rax, -56(%rbp)
	movq	$11, -48(%rbp)
	leaq	-368(%rbp), %rbx
	movq	%rbx, -40(%rbp)
	movq	$256, -32(%rbp)                 ## imm = 0x100
	leaq	-112(%rbp), %rdi
	leaq	-56(%rbp), %rsi
	leaq	-40(%rbp), %rdx
	callq	_mk_fn6
	testl	%eax, %eax
	je	LBB20_2
## %bb.1:
	movl	$1, %eax
	jmp	LBB20_3
LBB20_2:
	cmpq	$256, %rdx                      ## imm = 0x100
	movl	$256, %eax                      ## imm = 0x100
	cmovbq	%rdx, %rax
	movq	%rbx, -24(%rbp)
	movq	%rax, -16(%rbp)
	leaq	-24(%rbp), %rdi
	leaq	-96(%rbp), %rsi
	leaq	-80(%rbp), %rdx
	callq	_mk_fn13
LBB20_3:
	movl	%edx, %edx
	addq	$360, %rsp                      ## imm = 0x168
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_3pem_3pem_p256_sec1_pem ## -- Begin function makoto_3pem_3pem_p256_sec1_pem
	.p2align	4
_makoto_3pem_3pem_p256_sec1_pem:        ## @makoto_3pem_3pem_p256_sec1_pem
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$424, %rsp                      ## imm = 0x1A8
	.cfi_offset %rbx, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -112(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	(%rdx), %xmm0
	movaps	%xmm0, -80(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -400(%rbp)
	movaps	%xmm0, -384(%rbp)
	movaps	%xmm0, -368(%rbp)
	movaps	%xmm0, -352(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	leaq	_mk_const11(%rip), %rax
	movq	%rax, -40(%rbp)
	movq	$14, -32(%rbp)
	leaq	-400(%rbp), %rbx
	movq	%rbx, -24(%rbp)
	movq	$256, -16(%rbp)                 ## imm = 0x100
	leaq	-112(%rbp), %rdi
	leaq	-40(%rbp), %rsi
	leaq	-24(%rbp), %rdx
	callq	_mk_fn6
	testl	%eax, %eax
	je	LBB21_2
## %bb.1:
	movl	$1, %eax
	jmp	LBB21_5
LBB21_2:
	cmpq	$256, %rdx                      ## imm = 0x100
	movl	$256, %ecx                      ## imm = 0x100
	cmovbq	%rdx, %rcx
	movq	%rbx, -56(%rbp)
	movq	%rcx, -48(%rbp)
	cmpq	$39, %rdx
	jae	LBB21_4
## %bb.3:
	movl	$6, %edx
	movl	$1, %eax
	jmp	LBB21_5
LBB21_4:
	leaq	-144(%rbp), %rdi
	leaq	-56(%rbp), %rbx
	movq	%rbx, %rsi
	xorl	%edx, %edx
	callq	_mk_fn40
	movups	-144(%rbp), %xmm0
	movups	-128(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-96(%rbp), %rsi
	leaq	-80(%rbp), %rdx
	movq	%rbx, %rdi
	callq	_mk_fn41
LBB21_5:
	movl	%edx, %edx
	addq	$424, %rsp                      ## imm = 0x1A8
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn28
_mk_fn28:                               ## @mk_fn28
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$56, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rcx, %rax
	subq	%rdx, %rax
	cmpq	$5, %rax
	jb	LBB22_52
## %bb.1:
	movq	%rdx, %r12
	movq	(%rsi), %r8
	movq	8(%rsi), %r13
	leaq	-1(%rcx), %rax
	cmpq	%r13, %rax
	jb	LBB22_5
## %bb.2:
	cmpq	$1, %r13
	movq	%r13, %rsi
	adcq	$0, %rsi
	movq	%rax, %rdx
	orq	%rsi, %rdx
	shrq	$32, %rdx
	je	LBB22_3
## %bb.4:
	xorl	%edx, %edx
	divq	%rsi
	movq	%rdx, %rax
LBB22_5:
	cmpb	$10, (%r8,%rax)
	jne	LBB22_52
LBB22_6:
	movq	%rdi, -48(%rbp)                 ## 8-byte Spill
	cmpq	$1, %r13
	movq	%r13, %rdi
	adcq	$0, %rdi
	leaq	-1(%rcx), %r10
	xorl	%r11d, %r11d
	movq	%r12, -56(%rbp)                 ## 8-byte Spill
	xorl	%r14d, %r14d
	xorl	%ebx, %ebx
	xorl	%esi, %esi
	movq	%rcx, -80(%rbp)                 ## 8-byte Spill
	movq	%rdi, -72(%rbp)                 ## 8-byte Spill
	movq	%r10, -64(%rbp)                 ## 8-byte Spill
	jmp	LBB22_7
	.p2align	4
LBB22_30:                               ##   in Loop: Header=BB22_7 Depth=1
	incq	%r14
	incq	%rbx
	incq	%r11
	incq	%r12
	cmpq	%r12, %rcx
	je	LBB22_32
LBB22_7:                                ## =>This Inner Loop Header: Depth=1
	movq	%r12, %rdx
	cmpq	%r13, %r12
	jb	LBB22_11
## %bb.8:                               ##   in Loop: Header=BB22_7 Depth=1
	movq	%r12, %rax
	orq	%rdi, %rax
	shrq	$32, %rax
	je	LBB22_9
## %bb.10:                              ##   in Loop: Header=BB22_7 Depth=1
	movq	%r12, %rax
	xorl	%edx, %edx
	divq	%rdi
LBB22_11:                               ##   in Loop: Header=BB22_7 Depth=1
	movzbl	(%r8,%rdx), %r15d
	cmpb	$10, %r15b
	jne	LBB22_17
LBB22_12:                               ##   in Loop: Header=BB22_7 Depth=1
	testq	%rbx, %rbx
	je	LBB22_13
## %bb.15:                              ##   in Loop: Header=BB22_7 Depth=1
	cmpq	%r12, %r10
	sete	%al
	cmpq	$64, %rbx
	sete	%dl
	orb	%al, %dl
	je	LBB22_13
## %bb.16:                              ##   in Loop: Header=BB22_7 Depth=1
	incq	%r11
	xorl	%ebx, %ebx
	incq	%r12
	cmpq	%r12, %rcx
	jne	LBB22_7
	jmp	LBB22_32
LBB22_9:                                ##   in Loop: Header=BB22_7 Depth=1
	movl	%r12d, %eax
	xorl	%edx, %edx
	divl	%edi
                                        ## kill: def $edx killed $edx def $rdx
	movzbl	(%r8,%rdx), %r15d
	cmpb	$10, %r15b
	je	LBB22_12
	.p2align	4
LBB22_17:                               ##   in Loop: Header=BB22_7 Depth=1
	cmpq	$64, %rbx
	je	LBB22_13
## %bb.18:                              ##   in Loop: Header=BB22_7 Depth=1
	cmpb	$61, %r15b
	jne	LBB22_21
## %bb.19:                              ##   in Loop: Header=BB22_7 Depth=1
	cmpq	$2, %rsi
	je	LBB22_20
## %bb.29:                              ##   in Loop: Header=BB22_7 Depth=1
	incq	%rsi
	jmp	LBB22_30
	.p2align	4
LBB22_21:                               ##   in Loop: Header=BB22_7 Depth=1
	testq	%rsi, %rsi
	jne	LBB22_20
## %bb.22:                              ##   in Loop: Header=BB22_7 Depth=1
	movq	%rbx, -88(%rbp)                 ## 8-byte Spill
	movq	%r11, -96(%rbp)                 ## 8-byte Spill
	movq	%r14, %rbx
	movq	%r8, %r14
	movzbl	%r15b, %edi
	callq	_mk_fn25
	cmpl	$64, %eax
	je	LBB22_24
## %bb.23:                              ##   in Loop: Header=BB22_7 Depth=1
	xorl	%esi, %esi
	movq	%r14, %r8
	movq	%rbx, %r14
	movq	-80(%rbp), %rcx                 ## 8-byte Reload
	movq	-72(%rbp), %rdi                 ## 8-byte Reload
	movq	-64(%rbp), %r10                 ## 8-byte Reload
	movq	-96(%rbp), %r11                 ## 8-byte Reload
	movq	-88(%rbp), %rbx                 ## 8-byte Reload
	jmp	LBB22_30
LBB22_13:
	movabsq	$8589934592, %rax               ## imm = 0x200000000
	jmp	LBB22_14
LBB22_3:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%esi
	movl	%edx, %eax
	cmpb	$10, (%r8,%rax)
	je	LBB22_6
LBB22_52:
	movabsq	$8589934592, %rax               ## imm = 0x200000000
	movq	%rax, (%rdi)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 8(%rdi)
	jmp	LBB22_27
LBB22_32:
	testb	$3, %r14b
	sete	%al
	cmpq	$4, %r14
	setae	%dl
	testb	%al, %dl
	je	LBB22_20
## %bb.33:
	cmpq	$2, %rsi
	movq	-48(%rbp), %rbx                 ## 8-byte Reload
	je	LBB22_44
## %bb.34:
	cmpq	$1, %rsi
	jne	LBB22_51
## %bb.35:
	leaq	-2(%r14), %rdx
	movq	-56(%rbp), %rax                 ## 8-byte Reload
	addq	%r14, %rax
	addq	$-2, %rax
	subq	%rax, %rcx
	shrq	$6, %rdx
	cmpq	%rcx, %rdx
	jae	LBB22_51
## %bb.36:
	addq	%rdx, %rax
	cmpq	%r13, %rax
	jae	LBB22_38
## %bb.37:
	movq	%rsi, %r15
	jmp	LBB22_41
LBB22_20:
	movabsq	$12884901888, %rax              ## imm = 0x300000000
LBB22_14:
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	movq	%rax, (%rcx)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 8(%rcx)
LBB22_27:
	addq	$56, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB22_24:
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	leaq	8(%rcx), %rax
	movl	$0, (%rcx)
	cmpb	$13, %r15b
	jne	LBB22_28
## %bb.25:
	movl	$2, 4(%rcx)
	jmp	LBB22_26
LBB22_44:
	leaq	-3(%r14), %rdx
	movq	-56(%rbp), %rax                 ## 8-byte Reload
	addq	%r14, %rax
	addq	$-3, %rax
	subq	%rax, %rcx
	shrq	$6, %rdx
	cmpq	%rcx, %rdx
	jae	LBB22_51
## %bb.45:
	addq	%rdx, %rax
	cmpq	%r13, %rax
	jae	LBB22_47
## %bb.46:
	movq	%rsi, %r15
	jmp	LBB22_50
LBB22_28:
	movl	$3, 4(%rcx)
LBB22_26:
	xorps	%xmm0, %xmm0
	movups	%xmm0, (%rax)
	jmp	LBB22_27
LBB22_38:
	movq	%rax, %rcx
	orq	%rdi, %rcx
	movq	%rsi, %r15
	shrq	$32, %rcx
	je	LBB22_39
## %bb.40:
	xorl	%edx, %edx
	divq	%rdi
	movq	%rdx, %rax
	jmp	LBB22_41
LBB22_47:
	movq	%rax, %rcx
	orq	%rdi, %rcx
	movq	%rsi, %r15
	shrq	$32, %rcx
	je	LBB22_48
## %bb.49:
	xorl	%edx, %edx
	divq	%rdi
	movq	%rdx, %rax
	jmp	LBB22_50
LBB22_39:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%edi
	movl	%edx, %eax
LBB22_41:
	movzbl	(%r8,%rax), %edi
	callq	_mk_fn25
	testb	$3, %al
	jmp	LBB22_42
LBB22_48:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%edi
	movl	%edx, %eax
LBB22_50:
	movzbl	(%r8,%rax), %edi
	callq	_mk_fn25
	testb	$15, %al
LBB22_42:
	movq	%r15, %rsi
	je	LBB22_51
## %bb.43:
	movabsq	$17179869184, %rax              ## imm = 0x400000000
	movq	%rax, (%rbx)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 8(%rbx)
	jmp	LBB22_27
LBB22_51:
	movb	$1, (%rbx)
	movw	$0, 1(%rbx)
	movb	$0, 3(%rbx)
	movl	$2, 4(%rbx)
	movq	%r14, 8(%rbx)
	movq	%rsi, 16(%rbx)
	jmp	LBB22_27
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn29
_mk_fn29:                               ## @mk_fn29
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$88, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%r9, -48(%rbp)                  ## 8-byte Spill
	movq	%r8, -88(%rbp)                  ## 8-byte Spill
	movq	%rsi, -112(%rbp)                ## 8-byte Spill
	cmpq	$4, %rcx
	jae	LBB23_1
LBB23_49:
	addq	$88, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB23_1:
	movq	%rcx, %r14
	movq	%rdx, %r12
	movq	(%rdi), %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movq	8(%rdi), %rdi
	shrq	$2, %r14
	cmpq	$1, %rdi
	movq	%rdi, -72(%rbp)                 ## 8-byte Spill
	adcq	$0, %rdi
	movq	-48(%rbp), %r8                  ## 8-byte Reload
	cmpq	$1, %r8
	adcq	$0, %r8
	subq	-112(%rbp), %r12                ## 8-byte Folded Reload
	addq	$-3, %r12
	movl	$2, %r13d
	xorl	%ebx, %ebx
	movq	%rdi, -56(%rbp)                 ## 8-byte Spill
	movq	%r8, -64(%rbp)                  ## 8-byte Spill
	jmp	LBB23_2
LBB23_46:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	%r13, %rax
	xorl	%edx, %edx
	divq	%r8
LBB23_47:                               ##   in Loop: Header=BB23_2 Depth=1
	shlb	$6, %r14b
	orb	%r14b, %cl
	movq	-88(%rbp), %rax                 ## 8-byte Reload
	movb	%cl, (%rax,%rdx)
LBB23_48:                               ##   in Loop: Header=BB23_2 Depth=1
	addq	$3, %r13
	addq	$4, %rbx
	addq	$-4, %r12
	movq	-128(%rbp), %r14                ## 8-byte Reload
	decq	%r14
	je	LBB23_49
LBB23_2:                                ## =>This Inner Loop Header: Depth=1
	movq	%rbx, %r15
	shrq	$6, %r15
	movq	-112(%rbp), %rax                ## 8-byte Reload
	leaq	(%rax,%r15), %rcx
	leaq	3(%r12), %rax
	cmpq	%rax, %r15
	movq	%rcx, -104(%rbp)                ## 8-byte Spill
	jae	LBB23_3
## %bb.4:                               ##   in Loop: Header=BB23_2 Depth=1
	leaq	(%rbx,%rcx), %rax
	cmpq	-72(%rbp), %rax                 ## 8-byte Folded Reload
	jb	LBB23_8
## %bb.5:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	%rax, %rcx
	orq	%rdi, %rcx
	shrq	$32, %rcx
	je	LBB23_6
## %bb.7:                               ##   in Loop: Header=BB23_2 Depth=1
	xorl	%edx, %edx
	divq	%rdi
	movq	%rdx, %rax
	jmp	LBB23_8
	.p2align	4
LBB23_3:                                ##   in Loop: Header=BB23_2 Depth=1
	movq	$0, -120(%rbp)                  ## 8-byte Folded Spill
	leaq	2(%r12), %rax
	cmpq	%rax, %r15
	jb	LBB23_11
LBB23_10:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	$0, -96(%rbp)                   ## 8-byte Folded Spill
	leaq	1(%r12), %rax
	cmpq	%rax, %r15
	movq	%r14, -128(%rbp)                ## 8-byte Spill
	jb	LBB23_18
LBB23_17:                               ##   in Loop: Header=BB23_2 Depth=1
	xorl	%r14d, %r14d
	cmpq	%r12, %r15
	jb	LBB23_25
LBB23_24:                               ##   in Loop: Header=BB23_2 Depth=1
	xorl	%ecx, %ecx
	movq	16(%rbp), %r15
	leaq	-2(%r13), %rax
	cmpq	%r15, %rax
	movq	-56(%rbp), %rdi                 ## 8-byte Reload
	jb	LBB23_31
	jmp	LBB23_36
LBB23_6:                                ##   in Loop: Header=BB23_2 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%edi
	movl	%edx, %eax
	.p2align	4
LBB23_8:                                ##   in Loop: Header=BB23_2 Depth=1
	movq	-80(%rbp), %rcx                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %edi
	callq	_mk_fn25
	shlb	$2, %al
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movq	-64(%rbp), %r8                  ## 8-byte Reload
	movq	-104(%rbp), %rcx                ## 8-byte Reload
	leaq	2(%r12), %rax
	cmpq	%rax, %r15
	jae	LBB23_10
LBB23_11:                               ##   in Loop: Header=BB23_2 Depth=1
	leaq	(%rbx,%rcx), %rax
	incq	%rax
	cmpq	-72(%rbp), %rax                 ## 8-byte Folded Reload
	jb	LBB23_15
## %bb.12:                              ##   in Loop: Header=BB23_2 Depth=1
	movq	%rax, %rcx
	movq	-56(%rbp), %rsi                 ## 8-byte Reload
	orq	%rsi, %rcx
	shrq	$32, %rcx
	je	LBB23_13
## %bb.14:                              ##   in Loop: Header=BB23_2 Depth=1
	xorl	%edx, %edx
	divq	%rsi
	movq	%rdx, %rax
	jmp	LBB23_15
LBB23_13:                               ##   in Loop: Header=BB23_2 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%esi
	movl	%edx, %eax
	.p2align	4
LBB23_15:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	-80(%rbp), %rcx                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %edi
	callq	_mk_fn25
	andb	$63, %al
	movq	%rax, -96(%rbp)                 ## 8-byte Spill
	movq	-64(%rbp), %r8                  ## 8-byte Reload
	movq	-104(%rbp), %rcx                ## 8-byte Reload
	leaq	1(%r12), %rax
	cmpq	%rax, %r15
	movq	%r14, -128(%rbp)                ## 8-byte Spill
	jae	LBB23_17
LBB23_18:                               ##   in Loop: Header=BB23_2 Depth=1
	leaq	(%rbx,%rcx), %rax
	addq	$2, %rax
	cmpq	-72(%rbp), %rax                 ## 8-byte Folded Reload
	jb	LBB23_22
## %bb.19:                              ##   in Loop: Header=BB23_2 Depth=1
	movq	%rax, %rcx
	movq	-56(%rbp), %rsi                 ## 8-byte Reload
	orq	%rsi, %rcx
	shrq	$32, %rcx
	je	LBB23_20
## %bb.21:                              ##   in Loop: Header=BB23_2 Depth=1
	xorl	%edx, %edx
	divq	%rsi
	movq	%rdx, %rax
	jmp	LBB23_22
LBB23_20:                               ##   in Loop: Header=BB23_2 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%esi
	movl	%edx, %eax
	.p2align	4
LBB23_22:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	-80(%rbp), %rcx                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %edi
	callq	_mk_fn25
	movq	%rax, %r14
	andb	$63, %r14b
	movq	-64(%rbp), %r8                  ## 8-byte Reload
	movq	-104(%rbp), %rcx                ## 8-byte Reload
	cmpq	%r12, %r15
	jae	LBB23_24
LBB23_25:                               ##   in Loop: Header=BB23_2 Depth=1
	leaq	(%rbx,%rcx), %rax
	addq	$3, %rax
	cmpq	-72(%rbp), %rax                 ## 8-byte Folded Reload
	movq	16(%rbp), %r15
	jb	LBB23_29
## %bb.26:                              ##   in Loop: Header=BB23_2 Depth=1
	movq	%rax, %rcx
	movq	-56(%rbp), %rsi                 ## 8-byte Reload
	orq	%rsi, %rcx
	shrq	$32, %rcx
	je	LBB23_27
## %bb.28:                              ##   in Loop: Header=BB23_2 Depth=1
	xorl	%edx, %edx
	divq	%rsi
	movq	%rdx, %rax
	jmp	LBB23_29
LBB23_27:                               ##   in Loop: Header=BB23_2 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%esi
	movl	%edx, %eax
	.p2align	4
LBB23_29:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	-80(%rbp), %rcx                 ## 8-byte Reload
	movzbl	(%rcx,%rax), %edi
	callq	_mk_fn25
	movq	%rax, %rcx
	andb	$63, %cl
	movq	-64(%rbp), %r8                  ## 8-byte Reload
	leaq	-2(%r13), %rax
	cmpq	%r15, %rax
	movq	-56(%rbp), %rdi                 ## 8-byte Reload
	jae	LBB23_36
LBB23_31:                               ##   in Loop: Header=BB23_2 Depth=1
	cmpq	-48(%rbp), %rax                 ## 8-byte Folded Reload
	jb	LBB23_35
## %bb.32:                              ##   in Loop: Header=BB23_2 Depth=1
	movq	%rax, %rdx
	orq	%r8, %rdx
	shrq	$32, %rdx
	je	LBB23_33
## %bb.34:                              ##   in Loop: Header=BB23_2 Depth=1
	xorl	%edx, %edx
	divq	%r8
	movq	%rdx, %rax
	jmp	LBB23_35
LBB23_33:                               ##   in Loop: Header=BB23_2 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
	.p2align	4
LBB23_35:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	-96(%rbp), %rdx                 ## 8-byte Reload
                                        ## kill: def $dl killed $dl killed $rdx
	shrb	$4, %dl
	orb	-120(%rbp), %dl                 ## 1-byte Folded Reload
	movq	-88(%rbp), %rsi                 ## 8-byte Reload
	movb	%dl, (%rsi,%rax)
LBB23_36:                               ##   in Loop: Header=BB23_2 Depth=1
	leaq	-1(%r13), %rax
	cmpq	%r15, %rax
	jb	LBB23_37
## %bb.42:                              ##   in Loop: Header=BB23_2 Depth=1
	cmpq	%r15, %r13
	jae	LBB23_48
	jmp	LBB23_43
	.p2align	4
LBB23_37:                               ##   in Loop: Header=BB23_2 Depth=1
	cmpq	-48(%rbp), %rax                 ## 8-byte Folded Reload
	jb	LBB23_41
## %bb.38:                              ##   in Loop: Header=BB23_2 Depth=1
	movq	%rax, %rdx
	orq	%r8, %rdx
	shrq	$32, %rdx
	je	LBB23_39
## %bb.40:                              ##   in Loop: Header=BB23_2 Depth=1
	xorl	%edx, %edx
	divq	%r8
	movq	%rdx, %rax
	jmp	LBB23_41
LBB23_39:                               ##   in Loop: Header=BB23_2 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
	.p2align	4
LBB23_41:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	-96(%rbp), %rsi                 ## 8-byte Reload
	shlb	$4, %sil
	movl	%r14d, %edx
	shrb	$2, %dl
	orb	%sil, %dl
	movq	-88(%rbp), %rsi                 ## 8-byte Reload
	movb	%dl, (%rsi,%rax)
	cmpq	%r15, %r13
	jae	LBB23_48
LBB23_43:                               ##   in Loop: Header=BB23_2 Depth=1
	movq	%r13, %rdx
	cmpq	-48(%rbp), %r13                 ## 8-byte Folded Reload
	jb	LBB23_47
## %bb.44:                              ##   in Loop: Header=BB23_2 Depth=1
	movq	%r13, %rax
	orq	%r8, %rax
	shrq	$32, %rax
	jne	LBB23_46
## %bb.45:                              ##   in Loop: Header=BB23_2 Depth=1
	movl	%r13d, %eax
	xorl	%edx, %edx
	divl	%r8d
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB23_47
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn41
_mk_fn41:                               ## @mk_fn41
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	.cfi_offset %rbx, -24
	leaq	16(%rbp), %r9
	cmpb	$0, 16(%rbp)
	je	LBB24_1
## %bb.2:
	movq	%rdx, %rcx
	cmpq	$32, 8(%rsi)
	movl	$5, %edx
	movl	$1, %eax
	jb	LBB24_20
## %bb.3:
	cmpq	$65, 8(%rcx)
	jb	LBB24_20
## %bb.4:
	movq	(%rdi), %r8
	movq	8(%rdi), %rdi
	movq	(%rsi), %r10
	movq	(%rcx), %rsi
	movq	8(%r9), %rcx
	movq	%rdi, %rax
	subq	%rcx, %rax
	setb	%dl
	cmpq	$32, %rax
	setb	%al
	orb	%dl, %al
	je	LBB24_5
## %bb.6:
	cmpq	$1, %rdi
	movq	%rdi, %r11
	adcq	$0, %r11
	xorl	%ebx, %ebx
	jmp	LBB24_7
	.p2align	4
LBB24_14:                               ##   in Loop: Header=BB24_7 Depth=1
	xorl	%edx, %edx
	divq	%r11
	movq	%rdx, %rax
LBB24_15:                               ##   in Loop: Header=BB24_7 Depth=1
	movzbl	(%r8,%rax), %eax
	movb	%al, 1(%r10,%rbx)
	addq	$2, %rbx
	addq	$2, %rcx
	cmpq	$32, %rbx
	je	LBB24_16
LBB24_7:                                ## =>This Inner Loop Header: Depth=1
	movq	%rcx, %rdx
	cmpq	%rdi, %rcx
	jb	LBB24_11
## %bb.8:                               ##   in Loop: Header=BB24_7 Depth=1
	movq	%rcx, %rax
	orq	%r11, %rax
	shrq	$32, %rax
	je	LBB24_9
## %bb.10:                              ##   in Loop: Header=BB24_7 Depth=1
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%r11
	jmp	LBB24_11
LBB24_9:                                ##   in Loop: Header=BB24_7 Depth=1
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%r11d
                                        ## kill: def $edx killed $edx def $rdx
	.p2align	4
LBB24_11:                               ##   in Loop: Header=BB24_7 Depth=1
	movzbl	(%r8,%rdx), %eax
	movb	%al, (%r10,%rbx)
	leaq	1(%rcx), %rax
	cmpq	%rdi, %rax
	jb	LBB24_15
## %bb.12:                              ##   in Loop: Header=BB24_7 Depth=1
	movq	%rax, %rdx
	orq	%r11, %rdx
	shrq	$32, %rdx
	jne	LBB24_14
## %bb.13:                              ##   in Loop: Header=BB24_7 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r11d
	movl	%edx, %eax
	jmp	LBB24_15
LBB24_1:
	movl	4(%r9), %edx
	movl	$1, %eax
LBB24_20:
                                        ## kill: def $eax killed $eax killed $rax
	popq	%rbx
	popq	%rbp
	retq
LBB24_5:
	movzbl	(%r8,%rcx), %eax
	movb	%al, (%r10)
	movzbl	1(%r8,%rcx), %eax
	movb	%al, 1(%r10)
	movzbl	2(%r8,%rcx), %eax
	movb	%al, 2(%r10)
	movzbl	3(%r8,%rcx), %eax
	movb	%al, 3(%r10)
	movzbl	4(%r8,%rcx), %eax
	movb	%al, 4(%r10)
	movzbl	5(%r8,%rcx), %eax
	movb	%al, 5(%r10)
	movzbl	6(%r8,%rcx), %eax
	movb	%al, 6(%r10)
	movzbl	7(%r8,%rcx), %eax
	movb	%al, 7(%r10)
	movzbl	8(%r8,%rcx), %eax
	movb	%al, 8(%r10)
	movzbl	9(%r8,%rcx), %eax
	movb	%al, 9(%r10)
	movzbl	10(%r8,%rcx), %eax
	movb	%al, 10(%r10)
	movzbl	11(%r8,%rcx), %eax
	movb	%al, 11(%r10)
	movzbl	12(%r8,%rcx), %eax
	movb	%al, 12(%r10)
	movzbl	13(%r8,%rcx), %eax
	movb	%al, 13(%r10)
	movzbl	14(%r8,%rcx), %eax
	movb	%al, 14(%r10)
	movzbl	15(%r8,%rcx), %eax
	movb	%al, 15(%r10)
	movzbl	16(%r8,%rcx), %eax
	movb	%al, 16(%r10)
	movzbl	17(%r8,%rcx), %eax
	movb	%al, 17(%r10)
	movzbl	18(%r8,%rcx), %eax
	movb	%al, 18(%r10)
	movzbl	19(%r8,%rcx), %eax
	movb	%al, 19(%r10)
	movzbl	20(%r8,%rcx), %eax
	movb	%al, 20(%r10)
	movzbl	21(%r8,%rcx), %eax
	movb	%al, 21(%r10)
	movzbl	22(%r8,%rcx), %eax
	movb	%al, 22(%r10)
	movzbl	23(%r8,%rcx), %eax
	movb	%al, 23(%r10)
	movzbl	24(%r8,%rcx), %eax
	movb	%al, 24(%r10)
	movzbl	25(%r8,%rcx), %eax
	movb	%al, 25(%r10)
	movzbl	26(%r8,%rcx), %eax
	movb	%al, 26(%r10)
	movzbl	27(%r8,%rcx), %eax
	movb	%al, 27(%r10)
	movzbl	28(%r8,%rcx), %eax
	movb	%al, 28(%r10)
	movzbl	29(%r8,%rcx), %eax
	movb	%al, 29(%r10)
	movzbl	30(%r8,%rcx), %eax
	movb	%al, 30(%r10)
	movzbl	31(%r8,%rcx), %eax
	movb	%al, 31(%r10)
LBB24_16:
	xorl	%eax, %eax
	cmpb	$0, 24(%r9)
	je	LBB24_17
## %bb.18:
	movq	16(%r9), %rcx
	movq	%rdi, %rdx
	subq	%rcx, %rdx
	setb	%r9b
	cmpq	$65, %rdx
	setb	%dl
	orb	%r9b, %dl
	je	LBB24_19
## %bb.21:
	cmpq	$1, %rdi
	movq	%rdi, %r9
	adcq	$0, %r9
	leaq	1(%rcx), %r10
	xorl	%r11d, %r11d
	jmp	LBB24_22
	.p2align	4
LBB24_31:                               ##   in Loop: Header=BB24_22 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
LBB24_32:                               ##   in Loop: Header=BB24_22 Depth=1
	movzbl	(%r8,%rax), %eax
	movb	%al, 1(%rsi,%r11)
	addq	$2, %r11
LBB24_22:                               ## =>This Inner Loop Header: Depth=1
	leaq	(%rcx,%r11), %rax
	cmpq	%rdi, %rax
	jb	LBB24_26
## %bb.23:                              ##   in Loop: Header=BB24_22 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB24_24
## %bb.25:                              ##   in Loop: Header=BB24_22 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
LBB24_26:                               ##   in Loop: Header=BB24_22 Depth=1
	movzbl	(%r8,%rax), %eax
	movb	%al, (%rsi,%r11)
	cmpq	$64, %r11
	je	LBB24_27
LBB24_28:                               ##   in Loop: Header=BB24_22 Depth=1
	leaq	(%r10,%r11), %rax
	cmpq	%rdi, %rax
	jb	LBB24_32
## %bb.29:                              ##   in Loop: Header=BB24_22 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	jne	LBB24_31
## %bb.30:                              ##   in Loop: Header=BB24_22 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	jmp	LBB24_32
LBB24_24:                               ##   in Loop: Header=BB24_22 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%r8,%rax), %eax
	movb	%al, (%rsi,%r11)
	cmpq	$64, %r11
	jne	LBB24_28
LBB24_27:
	movl	$65, %edx
	xorl	%eax, %eax
                                        ## kill: def $eax killed $eax killed $rax
	popq	%rbx
	popq	%rbp
	retq
LBB24_17:
	xorl	%edx, %edx
                                        ## kill: def $eax killed $eax killed $rax
	popq	%rbx
	popq	%rbp
	retq
LBB24_19:
	movzbl	(%r8,%rcx), %edx
	movb	%dl, (%rsi)
	movzbl	1(%r8,%rcx), %edx
	movb	%dl, 1(%rsi)
	movzbl	2(%r8,%rcx), %edx
	movb	%dl, 2(%rsi)
	movzbl	3(%r8,%rcx), %edx
	movb	%dl, 3(%rsi)
	movzbl	4(%r8,%rcx), %edx
	movb	%dl, 4(%rsi)
	movzbl	5(%r8,%rcx), %edx
	movb	%dl, 5(%rsi)
	movzbl	6(%r8,%rcx), %edx
	movb	%dl, 6(%rsi)
	movzbl	7(%r8,%rcx), %edx
	movb	%dl, 7(%rsi)
	movzbl	8(%r8,%rcx), %edx
	movb	%dl, 8(%rsi)
	movzbl	9(%r8,%rcx), %edx
	movb	%dl, 9(%rsi)
	movzbl	10(%r8,%rcx), %edx
	movb	%dl, 10(%rsi)
	movzbl	11(%r8,%rcx), %edx
	movb	%dl, 11(%rsi)
	movzbl	12(%r8,%rcx), %edx
	movb	%dl, 12(%rsi)
	movzbl	13(%r8,%rcx), %edx
	movb	%dl, 13(%rsi)
	movzbl	14(%r8,%rcx), %edx
	movb	%dl, 14(%rsi)
	movzbl	15(%r8,%rcx), %edx
	movb	%dl, 15(%rsi)
	movzbl	16(%r8,%rcx), %edx
	movb	%dl, 16(%rsi)
	movzbl	17(%r8,%rcx), %edx
	movb	%dl, 17(%rsi)
	movzbl	18(%r8,%rcx), %edx
	movb	%dl, 18(%rsi)
	movzbl	19(%r8,%rcx), %edx
	movb	%dl, 19(%rsi)
	movzbl	20(%r8,%rcx), %edx
	movb	%dl, 20(%rsi)
	movzbl	21(%r8,%rcx), %edx
	movb	%dl, 21(%rsi)
	movzbl	22(%r8,%rcx), %edx
	movb	%dl, 22(%rsi)
	movzbl	23(%r8,%rcx), %edx
	movb	%dl, 23(%rsi)
	movzbl	24(%r8,%rcx), %edx
	movb	%dl, 24(%rsi)
	movzbl	25(%r8,%rcx), %edx
	movb	%dl, 25(%rsi)
	movzbl	26(%r8,%rcx), %edx
	movb	%dl, 26(%rsi)
	movzbl	27(%r8,%rcx), %edx
	movb	%dl, 27(%rsi)
	movzbl	28(%r8,%rcx), %edx
	movb	%dl, 28(%rsi)
	movzbl	29(%r8,%rcx), %edx
	movb	%dl, 29(%rsi)
	movzbl	30(%r8,%rcx), %edx
	movb	%dl, 30(%rsi)
	movzbl	31(%r8,%rcx), %edx
	movb	%dl, 31(%rsi)
	movzbl	32(%r8,%rcx), %edx
	movb	%dl, 32(%rsi)
	movzbl	33(%r8,%rcx), %edx
	movb	%dl, 33(%rsi)
	movzbl	34(%r8,%rcx), %edx
	movb	%dl, 34(%rsi)
	movzbl	35(%r8,%rcx), %edx
	movb	%dl, 35(%rsi)
	movzbl	36(%r8,%rcx), %edx
	movb	%dl, 36(%rsi)
	movzbl	37(%r8,%rcx), %edx
	movb	%dl, 37(%rsi)
	movzbl	38(%r8,%rcx), %edx
	movb	%dl, 38(%rsi)
	movzbl	39(%r8,%rcx), %edx
	movb	%dl, 39(%rsi)
	movzbl	40(%r8,%rcx), %edx
	movb	%dl, 40(%rsi)
	movzbl	41(%r8,%rcx), %edx
	movb	%dl, 41(%rsi)
	movzbl	42(%r8,%rcx), %edx
	movb	%dl, 42(%rsi)
	movzbl	43(%r8,%rcx), %edx
	movb	%dl, 43(%rsi)
	movzbl	44(%r8,%rcx), %edx
	movb	%dl, 44(%rsi)
	movzbl	45(%r8,%rcx), %edx
	movb	%dl, 45(%rsi)
	movzbl	46(%r8,%rcx), %edx
	movb	%dl, 46(%rsi)
	movzbl	47(%r8,%rcx), %edx
	movb	%dl, 47(%rsi)
	movzbl	48(%r8,%rcx), %edx
	movb	%dl, 48(%rsi)
	movzbl	49(%r8,%rcx), %edx
	movb	%dl, 49(%rsi)
	movzbl	50(%r8,%rcx), %edx
	movb	%dl, 50(%rsi)
	movzbl	51(%r8,%rcx), %edx
	movb	%dl, 51(%rsi)
	movzbl	52(%r8,%rcx), %edx
	movb	%dl, 52(%rsi)
	movzbl	53(%r8,%rcx), %edx
	movb	%dl, 53(%rsi)
	movzbl	54(%r8,%rcx), %edx
	movb	%dl, 54(%rsi)
	movzbl	55(%r8,%rcx), %edx
	movb	%dl, 55(%rsi)
	movzbl	56(%r8,%rcx), %edx
	movb	%dl, 56(%rsi)
	movzbl	57(%r8,%rcx), %edx
	movb	%dl, 57(%rsi)
	movzbl	58(%r8,%rcx), %edx
	movb	%dl, 58(%rsi)
	movzbl	59(%r8,%rcx), %edx
	movb	%dl, 59(%rsi)
	movzbl	60(%r8,%rcx), %edx
	movb	%dl, 60(%rsi)
	movzbl	61(%r8,%rcx), %edx
	movb	%dl, 61(%rsi)
	movzbl	62(%r8,%rcx), %edx
	movb	%dl, 62(%rsi)
	movzbl	63(%r8,%rcx), %edx
	movb	%dl, 63(%rsi)
	movzbl	64(%r8,%rcx), %ecx
	movb	%cl, 64(%rsi)
	movl	$65, %edx
                                        ## kill: def $eax killed $eax killed $rax
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn40
_mk_fn40:                               ## @mk_fn40
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$56, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movups	(%rsi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movq	-88(%rbp), %rbx
	cmpq	%rbx, %rcx
	seta	%sil
	movq	%rcx, %rax
	subq	%rdx, %rax
	setbe	%r8b
	orb	%sil, %r8b
	jne	LBB25_35
## %bb.1:
	cmpq	$2, %rax
	jb	LBB25_35
## %bb.2:
	movq	-96(%rbp), %r14
	movzbl	(%r14,%rdx), %r10d
	movl	%r10d, %esi
	notb	%sil
	testb	$31, %sil
	je	LBB25_35
## %bb.3:
	movzbl	1(%r14,%rdx), %r9d
	leaq	2(%rdx), %rsi
	testb	%r9b, %r9b
	js	LBB25_4
LBB25_34:
	movq	%rcx, %rax
	subq	%rsi, %rax
	cmpq	%rax, %r9
	setbe	%al
	cmpb	$48, %r10b
	sete	%dl
	testb	%dl, %al
	je	LBB25_35
## %bb.38:
	leaq	(%rsi,%r9), %rax
	cmpq	%rcx, %rax
	jne	LBB25_39
## %bb.40:
	cmpq	$2, %r9
	jb	LBB25_35
## %bb.41:
	cmpq	%rsi, %rcx
	jbe	LBB25_35
## %bb.42:
	movzbl	(%r14,%rsi), %r11d
	movl	%r11d, %eax
	notb	%al
	testb	$31, %al
	je	LBB25_35
## %bb.43:
	leaq	1(%rsi), %rax
	cmpq	%rbx, %rax
	jb	LBB25_47
## %bb.44:
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB25_45
## %bb.46:
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB25_47
LBB25_4:
	movl	%r9d, %r13d
	andl	$127, %r13d
	leaq	-1(%r13), %r8
	cmpq	$4, %r8
	setae	%r11b
	addq	$-2, %rax
	cmpq	%r13, %rax
	setb	%al
	orb	%r11b, %al
	jne	LBB25_35
## %bb.5:
	movq	%rsi, %rax
	cmpq	%rbx, %rsi
	jb	LBB25_10
## %bb.6:
	movq	%rdx, %r15
	movq	%rsi, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_7
## %bb.8:
	movq	%rsi, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB25_9
LBB25_39:
	movabsq	$34359738368, %rax              ## imm = 0x800000000
	jmp	LBB25_36
LBB25_7:
	movl	%esi, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB25_9:
	movq	%r15, %rdx
LBB25_10:
	cmpb	$0, (%r14,%rax)
	je	LBB25_35
## %bb.11:
	testq	%r8, %r8
	je	LBB25_12
## %bb.13:
	movq	%r13, -48(%rbp)                 ## 8-byte Spill
	movl	%r9d, %r12d
	andl	$126, %r12d
	addq	$3, %rdx
	xorl	%r15d, %r15d
	xorl	%r8d, %r8d
	jmp	LBB25_14
LBB25_22:                               ##   in Loop: Header=BB25_14 Depth=1
	movq	%rdx, %rax
	movq	%rdx, %r11
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
LBB25_23:                               ##   in Loop: Header=BB25_14 Depth=1
	movq	%r11, %rdx
LBB25_24:                               ##   in Loop: Header=BB25_14 Depth=1
	shlq	$16, %r15
	shll	$8, %r13d
	orq	%r15, %r13
	movzbl	(%r14,%rax), %r15d
	orq	%r13, %r15
	addq	$2, %r8
	addq	$2, %rdx
	cmpq	%r8, %r12
	je	LBB25_25
LBB25_14:                               ## =>This Inner Loop Header: Depth=1
	leaq	-1(%rdx), %rax
	cmpq	%rbx, %rax
	jb	LBB25_19
## %bb.15:                              ##   in Loop: Header=BB25_14 Depth=1
	movq	%rdx, %r13
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB25_16
## %bb.17:                              ##   in Loop: Header=BB25_14 Depth=1
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB25_18
LBB25_16:                               ##   in Loop: Header=BB25_14 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB25_18:                               ##   in Loop: Header=BB25_14 Depth=1
	movq	%r13, %rdx
LBB25_19:                               ##   in Loop: Header=BB25_14 Depth=1
	movzbl	(%r14,%rax), %r13d
	movq	%rdx, %rax
	cmpq	%rbx, %rdx
	jb	LBB25_24
## %bb.20:                              ##   in Loop: Header=BB25_14 Depth=1
	movq	%rdx, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	jne	LBB25_22
## %bb.21:                              ##   in Loop: Header=BB25_14 Depth=1
	movl	%edx, %eax
	movq	%rdx, %r11
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
	jmp	LBB25_23
LBB25_25:
	movq	%r15, %r12
	shlq	$8, %r12
	movq	-48(%rbp), %r13                 ## 8-byte Reload
	jmp	LBB25_26
LBB25_12:
	xorl	%r12d, %r12d
                                        ## implicit-def: $r15
	xorl	%r8d, %r8d
LBB25_26:
	testb	$1, %r9b
	movq	%r15, %r9
	je	LBB25_32
## %bb.27:
	addq	%rsi, %r8
	cmpq	%rbx, %r8
	jb	LBB25_31
## %bb.28:
	movq	%r8, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_29
## %bb.30:
	movq	%r8, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %r8
	jmp	LBB25_31
LBB25_29:
	movl	%r8d, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %r8d
LBB25_31:
	movzbl	(%r14,%r8), %eax
	orq	%rax, %r12
	movq	%r12, %r9
LBB25_32:
	cmpq	$128, %r9
	jae	LBB25_33
LBB25_35:
	movabsq	$25769803776, %rax              ## imm = 0x600000000
LBB25_36:
	movq	%rax, (%rdi)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 8(%rdi)
	movq	$0, 24(%rdi)
LBB25_37:
	addq	$56, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB25_33:
	addq	%r13, %rsi
	jmp	LBB25_34
LBB25_45:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB25_47:
	movzbl	(%r14,%rax), %r10d
	leaq	2(%rsi), %r13
	testb	%r10b, %r10b
	js	LBB25_48
## %bb.76:
	movq	%rcx, %rax
	subq	%r13, %rax
	cmpq	%rax, %r10
	ja	LBB25_35
LBB25_77:
	cmpb	$2, %r11b
	jne	LBB25_35
## %bb.78:
	cmpq	$1, %r10
	jne	LBB25_84
## %bb.79:
	movq	%r13, %rdx
	cmpq	%rbx, %r13
	jb	LBB25_83
## %bb.80:
	movq	%r13, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_81
## %bb.82:
	movq	%r13, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB25_83
LBB25_48:
	movl	%r10d, %r15d
	andl	$127, %r15d
	addq	$-2, %r9
	cmpq	%r15, %r9
	jb	LBB25_35
## %bb.49:
	leaq	-1(%r15), %r8
	cmpq	$3, %r8
	ja	LBB25_35
## %bb.50:
	movq	%r13, %rdx
	cmpq	%rbx, %r13
	jb	LBB25_54
## %bb.51:
	movq	%r13, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_52
## %bb.53:
	movq	%r13, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB25_54
LBB25_52:
	movl	%r13d, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB25_54:
	cmpb	$0, (%r14,%rdx)
	je	LBB25_35
## %bb.55:
	testq	%r8, %r8
	je	LBB25_56
## %bb.57:
	movq	%r13, -48(%rbp)                 ## 8-byte Spill
	movl	%r10d, %r13d
	andl	$126, %r13d
	addq	$3, %rsi
	xorl	%r12d, %r12d
	xorl	%r9d, %r9d
	jmp	LBB25_58
LBB25_65:                               ##   in Loop: Header=BB25_58 Depth=1
	movq	%rsi, %rax
	xorl	%edx, %edx
	divq	%rbx
LBB25_66:                               ##   in Loop: Header=BB25_58 Depth=1
	shlq	$16, %r12
	shll	$8, %r8d
	orq	%r12, %r8
	movzbl	(%r14,%rdx), %r12d
	orq	%r8, %r12
	addq	$2, %r9
	addq	$2, %rsi
	cmpq	%r9, %r13
	je	LBB25_67
LBB25_58:                               ## =>This Inner Loop Header: Depth=1
	leaq	-1(%rsi), %rax
	cmpq	%rbx, %rax
	jb	LBB25_62
## %bb.59:                              ##   in Loop: Header=BB25_58 Depth=1
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB25_60
## %bb.61:                              ##   in Loop: Header=BB25_58 Depth=1
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB25_62
LBB25_60:                               ##   in Loop: Header=BB25_58 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB25_62:                               ##   in Loop: Header=BB25_58 Depth=1
	movzbl	(%r14,%rax), %r8d
	movq	%rsi, %rdx
	cmpq	%rbx, %rsi
	jb	LBB25_66
## %bb.63:                              ##   in Loop: Header=BB25_58 Depth=1
	movq	%rsi, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	jne	LBB25_65
## %bb.64:                              ##   in Loop: Header=BB25_58 Depth=1
	movl	%esi, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB25_66
LBB25_67:
	movq	%r12, %rsi
	shlq	$8, %rsi
	movq	-48(%rbp), %r13                 ## 8-byte Reload
	jmp	LBB25_68
LBB25_56:
	xorl	%esi, %esi
                                        ## implicit-def: $r12
	xorl	%r9d, %r9d
LBB25_68:
	testb	$1, %r10b
	movq	%r12, %r10
	je	LBB25_74
## %bb.69:
	addq	%r13, %r9
	cmpq	%rbx, %r9
	jb	LBB25_73
## %bb.70:
	movq	%r9, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_71
## %bb.72:
	movq	%r9, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %r9
	jmp	LBB25_73
LBB25_81:
	movl	%r13d, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB25_83:
	cmpb	$1, (%r14,%rdx)
	jne	LBB25_84
## %bb.85:
	leaq	(%r10,%r13), %r15
	movq	%rcx, %rax
	subq	%r15, %rax
	jbe	LBB25_35
## %bb.86:
	cmpq	$2, %rax
	jb	LBB25_35
## %bb.87:
	movzbl	(%r14,%r15), %r9d
	movl	%r9d, %edx
	notb	%dl
	testb	$31, %dl
	je	LBB25_35
## %bb.88:
	movq	%rcx, -56(%rbp)                 ## 8-byte Spill
	movq	%rdi, -48(%rbp)                 ## 8-byte Spill
	movzbl	1(%r14,%r15), %r12d
	addq	$2, %r15
	testb	%r12b, %r12b
	js	LBB25_89
LBB25_117:
	movq	-56(%rbp), %rax                 ## 8-byte Reload
	subq	%r15, %rax
	cmpq	%rax, %r12
	movq	-48(%rbp), %rdi                 ## 8-byte Reload
	ja	LBB25_35
## %bb.118:
	cmpb	$4, %r9b
	jne	LBB25_35
## %bb.119:
	cmpq	$32, %r12
	jne	LBB25_121
## %bb.120:
	leaq	-96(%rbp), %rdi
	movq	%r15, %rsi
	callq	_mk_fn38
	testb	%al, %al
	je	LBB25_121
## %bb.123:
	addq	%r15, %r12
	cmpq	-56(%rbp), %r12                 ## 8-byte Folded Reload
	jae	LBB25_140
## %bb.124:
	cmpb	$-96, (%r14,%r12)
	jne	LBB25_140
## %bb.125:
	leaq	-80(%rbp), %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	movq	%r12, %rcx
	movq	-56(%rbp), %r8                  ## 8-byte Reload
	callq	_mk_fn9
	cmpb	$0, -80(%rbp)
	je	LBB25_126
## %bb.127:
	movq	-72(%rbp), %rax
	movq	-64(%rbp), %r12
	movq	%r12, %rcx
	subq	%rax, %rcx
	cmpq	$10, %rcx
	jne	LBB25_139
## %bb.128:
	movq	%rbx, %rcx
	subq	%rax, %rcx
	setae	%dl
	cmpq	$10, %rcx
	setae	%cl
	andb	%dl, %cl
	cmpb	$1, %cl
	jne	LBB25_139
## %bb.129:
	cmpb	$6, (%r14,%rax)
	jne	LBB25_139
## %bb.130:
	cmpb	$8, 1(%r14,%rax)
	jne	LBB25_139
## %bb.131:
	cmpb	$42, 2(%r14,%rax)
	jne	LBB25_139
## %bb.132:
	cmpb	$-122, 3(%r14,%rax)
	jne	LBB25_139
## %bb.133:
	cmpb	$72, 4(%r14,%rax)
	jne	LBB25_139
## %bb.134:
	cmpb	$-50, 5(%r14,%rax)
	jne	LBB25_139
## %bb.135:
	cmpb	$61, 6(%r14,%rax)
	jne	LBB25_139
## %bb.136:
	cmpb	$3, 7(%r14,%rax)
	jne	LBB25_139
## %bb.137:
	cmpb	$1, 8(%r14,%rax)
	jne	LBB25_139
## %bb.138:
	cmpb	$7, 9(%r14,%rax)
	jne	LBB25_139
LBB25_140:
	cmpq	-56(%rbp), %r12                 ## 8-byte Folded Reload
	jae	LBB25_141
## %bb.142:
	cmpb	$-95, (%r14,%r12)
	jne	LBB25_141
## %bb.143:
	leaq	-80(%rbp), %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	movq	%r12, %rcx
	movq	-56(%rbp), %r8                  ## 8-byte Reload
	callq	_mk_fn9
	cmpb	$0, -80(%rbp)
	je	LBB25_126
## %bb.144:
	movq	-72(%rbp), %rcx
	movq	-64(%rbp), %r12
	leaq	-80(%rbp), %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	movq	%r12, %r8
	callq	_mk_fn9
	cmpb	$0, -80(%rbp)
	je	LBB25_147
## %bb.145:
	cmpb	$3, -79(%rbp)
	jne	LBB25_147
## %bb.146:
	cmpq	%r12, -64(%rbp)
	jne	LBB25_147
## %bb.148:
	movq	-72(%rbp), %rcx
	movq	%r12, %rax
	subq	%rcx, %rax
	cmpq	$66, %rax
	jne	LBB25_121
## %bb.149:
	movq	%rcx, %rdx
	cmpq	%rbx, %rcx
	jb	LBB25_153
## %bb.150:
	movq	%rcx, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_151
## %bb.152:
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB25_153
LBB25_84:
	movabsq	$42949672960, %rax              ## imm = 0xA00000000
	jmp	LBB25_36
LBB25_71:
	movl	%r9d, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %r9d
LBB25_73:
	movzbl	(%r14,%r9), %eax
	orq	%rax, %rsi
	movq	%rsi, %r10
LBB25_74:
	cmpq	$128, %r10
	jb	LBB25_35
## %bb.75:
	addq	%r15, %r13
	movq	%rcx, %rax
	subq	%r13, %rax
	cmpq	%rax, %r10
	ja	LBB25_35
	jmp	LBB25_77
LBB25_89:
	movl	%r12d, %r11d
	andl	$127, %r11d
	addq	$-2, %rax
	cmpq	%r11, %rax
	movq	-48(%rbp), %rdi                 ## 8-byte Reload
	jb	LBB25_35
## %bb.90:
	leaq	-1(%r11), %rcx
	cmpq	$3, %rcx
	ja	LBB25_35
## %bb.91:
	movq	%r13, %rsi
	movq	%r15, %rdx
	cmpq	%rbx, %r15
	jb	LBB25_95
## %bb.92:
	movq	%r15, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_93
## %bb.94:
	movq	%r15, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB25_95
LBB25_93:
	movl	%r15d, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB25_95:
	cmpb	$0, (%r14,%rdx)
	movq	-48(%rbp), %rdi                 ## 8-byte Reload
	je	LBB25_35
## %bb.96:
	testq	%rcx, %rcx
	je	LBB25_97
## %bb.98:
	movl	%r12d, %r13d
	andl	$126, %r13d
	addq	%r10, %rsi
	addq	$3, %rsi
	xorl	%edi, %edi
	xorl	%ecx, %ecx
	jmp	LBB25_99
LBB25_106:                              ##   in Loop: Header=BB25_99 Depth=1
	movq	%rsi, %rax
	xorl	%edx, %edx
	divq	%rbx
LBB25_107:                              ##   in Loop: Header=BB25_99 Depth=1
	shlq	$16, %rdi
	shll	$8, %r8d
	orq	%rdi, %r8
	movzbl	(%r14,%rdx), %edi
	orq	%r8, %rdi
	addq	$2, %rcx
	addq	$2, %rsi
	cmpq	%rcx, %r13
	je	LBB25_108
LBB25_99:                               ## =>This Inner Loop Header: Depth=1
	leaq	-1(%rsi), %rax
	cmpq	%rbx, %rax
	jb	LBB25_103
## %bb.100:                             ##   in Loop: Header=BB25_99 Depth=1
	movq	%rax, %rdx
	orq	%rbx, %rdx
	shrq	$32, %rdx
	je	LBB25_101
## %bb.102:                             ##   in Loop: Header=BB25_99 Depth=1
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rax
	jmp	LBB25_103
LBB25_101:                              ##   in Loop: Header=BB25_99 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %eax
LBB25_103:                              ##   in Loop: Header=BB25_99 Depth=1
	movzbl	(%r14,%rax), %r8d
	movq	%rsi, %rdx
	cmpq	%rbx, %rsi
	jb	LBB25_107
## %bb.104:                             ##   in Loop: Header=BB25_99 Depth=1
	movq	%rsi, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	jne	LBB25_106
## %bb.105:                             ##   in Loop: Header=BB25_99 Depth=1
	movl	%esi, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB25_107
LBB25_108:
	movq	%rdi, %rsi
	shlq	$8, %rsi
	jmp	LBB25_109
LBB25_97:
	xorl	%esi, %esi
                                        ## implicit-def: $rdi
	xorl	%ecx, %ecx
LBB25_109:
	testb	$1, %r12b
	movq	%rdi, %r12
	je	LBB25_115
## %bb.110:
	addq	%r15, %rcx
	cmpq	%rbx, %rcx
	jb	LBB25_114
## %bb.111:
	movq	%rcx, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_112
## %bb.113:
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%rbx
	movq	%rdx, %rcx
	jmp	LBB25_114
LBB25_141:
	xorl	%eax, %eax
	xorl	%ecx, %ecx
LBB25_159:
	cmpq	-56(%rbp), %r12                 ## 8-byte Folded Reload
	jne	LBB25_160
## %bb.161:
	movq	-48(%rbp), %rdx                 ## 8-byte Reload
	movb	$1, (%rdx)
	movw	$0, 1(%rdx)
	movb	$0, 3(%rdx)
	movl	$6, 4(%rdx)
	movq	%r15, 8(%rdx)
	movq	%rcx, 16(%rdx)
	movb	%al, 24(%rdx)
	movl	$0, 25(%rdx)
	movl	$0, 28(%rdx)
	jmp	LBB25_37
LBB25_160:
	movabsq	$34359738368, %rax              ## imm = 0x800000000
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	movq	%rax, (%rcx)
	addq	$8, %rcx
	xorps	%xmm0, %xmm0
	movups	%xmm0, (%rcx)
	movq	$0, 16(%rcx)
	jmp	LBB25_37
LBB25_112:
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%ebx
	movl	%edx, %ecx
LBB25_114:
	movzbl	(%r14,%rcx), %eax
	orq	%rax, %rsi
	movq	%rsi, %r12
LBB25_115:
	cmpq	$128, %r12
	movq	-48(%rbp), %rdi                 ## 8-byte Reload
	jb	LBB25_35
## %bb.116:
	addq	%r11, %r15
	jmp	LBB25_117
LBB25_126:
	movabsq	$30064771072, %rax              ## imm = 0x700000000
	jmp	LBB25_122
LBB25_139:
	movabsq	$38654705664, %rax              ## imm = 0x900000000
	jmp	LBB25_122
LBB25_147:
	movabsq	$25769803776, %rax              ## imm = 0x600000000
	jmp	LBB25_122
LBB25_151:
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB25_153:
	cmpb	$0, (%r14,%rdx)
	jne	LBB25_121
## %bb.154:
	incq	%rcx
	movq	%rcx, %rdx
	cmpq	%rbx, %rcx
	jb	LBB25_158
## %bb.155:
	movq	%rcx, %rax
	orq	%rbx, %rax
	shrq	$32, %rax
	je	LBB25_156
## %bb.157:
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%rbx
	jmp	LBB25_158
LBB25_156:
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%ebx
                                        ## kill: def $edx killed $edx def $rdx
LBB25_158:
	movb	$1, %al
	cmpb	$4, (%r14,%rdx)
	je	LBB25_159
LBB25_121:
	movabsq	$47244640256, %rax              ## imm = 0xB00000000
LBB25_122:
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	movq	%rax, (%rcx)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 8(%rcx)
	movq	$0, 24(%rcx)
	jmp	LBB25_37
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__const
l_constinit:                            ## @constinit
	.ascii	"\377\377\377\377\000\000\000\000\377\377\377\377\377\377\377\377\274\346\372\255\247\027\236\204\363\271\312\302\374c%Q"

_mk_const9:                             ## @mk_const9
	.ascii	"PUBLIC KEY"

_mk_const10:                            ## @mk_const10
	.ascii	"PRIVATE KEY"

_mk_const11:                            ## @mk_const11
	.ascii	"EC PRIVATE KEY"

	.no_dead_strip	_mk_fn25
	.no_dead_strip	_mk_fn38
.subsections_via_symbols
