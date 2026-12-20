	.build_version macos, 14, 0	sdk_version 27, 2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_4hmac_new         ## -- Begin function makoto_4hmac_4hmac_new
	.p2align	4
_makoto_4hmac_4hmac_new:                ## @makoto_4hmac_4hmac_new
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	pushq	%rax
	.cfi_offset %rbx, -24
	movq	%rdi, %rbx
	callq	_mk_fn42
	movq	%rbx, %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn42
_mk_fn42:                               ## @mk_fn42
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
	subq	$408, %rsp                      ## imm = 0x198
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, -184(%rbp)                ## 8-byte Spill
	movq	(%rsi), %r12
	movq	8(%rsi), %r13
	movups	l_constinit(%rip), %xmm0
	movaps	%xmm0, -320(%rbp)
	movups	l_constinit+16(%rip), %xmm0
	movaps	%xmm0, -304(%rbp)
	cmpq	$65, %r13
	jb	LBB1_6
## %bb.1:
	movups	l_constinit.1+16(%rip), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	l_constinit.1(%rip), %xmm0
	movaps	%xmm0, -176(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorl	%eax, %eax
	leaq	-176(%rbp), %r14
	leaq	-112(%rbp), %r15
	xorl	%ebx, %ebx
	jmp	LBB1_2
	.p2align	4
LBB1_4:                                 ##   in Loop: Header=BB1_2 Depth=1
	incq	%rbx
	cmpq	%rbx, %r13
	je	LBB1_5
LBB1_2:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%r12,%rbx), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB1_4
## %bb.3:                               ##   in Loop: Header=BB1_2 Depth=1
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_mk_fn18
	xorl	%eax, %eax
	jmp	LBB1_4
LBB1_5:
	movaps	-176(%rbp), %xmm0
	movaps	-160(%rbp), %xmm1
	movaps	%xmm1, -272(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm2, -224(%rbp)
	movaps	%xmm3, -208(%rbp)
	movq	%r13, -192(%rbp)
	leaq	-320(%rbp), %rdi
	leaq	-288(%rbp), %rsi
	callq	_mk_fn20
LBB1_6:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	xorl	%eax, %eax
	cmpq	$64, %r13
	ja	LBB1_9
	jmp	LBB1_7
	.p2align	4
LBB1_14:                                ##   in Loop: Header=BB1_9 Depth=1
	movzbl	-319(%rbp,%rax), %ecx
LBB1_15:                                ##   in Loop: Header=BB1_9 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -111(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -175(%rbp,%rax)
	addq	$2, %rax
	cmpq	$64, %rax
	je	LBB1_21
LBB1_9:                                 ## =>This Inner Loop Header: Depth=1
	cmpq	$31, %rax
	ja	LBB1_10
## %bb.11:                              ##   in Loop: Header=BB1_9 Depth=1
	movzbl	-320(%rbp,%rax), %ecx
	jmp	LBB1_12
	.p2align	4
LBB1_10:                                ##   in Loop: Header=BB1_9 Depth=1
	xorl	%ecx, %ecx
LBB1_12:                                ##   in Loop: Header=BB1_9 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -112(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -176(%rbp,%rax)
	cmpq	$31, %rax
	jbe	LBB1_14
## %bb.13:                              ##   in Loop: Header=BB1_9 Depth=1
	xorl	%ecx, %ecx
	jmp	LBB1_15
	.p2align	4
LBB1_19:                                ##   in Loop: Header=BB1_7 Depth=1
	movzbl	1(%r12,%rax), %edx
LBB1_20:                                ##   in Loop: Header=BB1_7 Depth=1
	movl	%edx, %esi
	xorb	$54, %sil
	movb	%sil, -111(%rbp,%rax)
	xorb	$92, %dl
	movb	%dl, -175(%rbp,%rax)
	incq	%rcx
	movq	%rcx, %rax
	cmpq	$64, %rcx
	je	LBB1_21
LBB1_7:                                 ## =>This Inner Loop Header: Depth=1
	cmpq	%r13, %rax
	jae	LBB1_8
## %bb.16:                              ##   in Loop: Header=BB1_7 Depth=1
	movzbl	(%r12,%rax), %ecx
	jmp	LBB1_17
	.p2align	4
LBB1_8:                                 ##   in Loop: Header=BB1_7 Depth=1
	xorl	%ecx, %ecx
LBB1_17:                                ##   in Loop: Header=BB1_7 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -112(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -176(%rbp,%rax)
	leaq	1(%rax), %rcx
	cmpq	%r13, %rcx
	jb	LBB1_19
## %bb.18:                              ##   in Loop: Header=BB1_7 Depth=1
	xorl	%edx, %edx
	jmp	LBB1_20
LBB1_21:
	movups	l_constinit.1+16(%rip), %xmm0
	movaps	%xmm0, -336(%rbp)
	movups	l_constinit.1(%rip), %xmm0
	movaps	%xmm0, -352(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	xorl	%eax, %eax
	leaq	-352(%rbp), %r14
	leaq	-288(%rbp), %r15
	xorl	%ebx, %ebx
	jmp	LBB1_22
	.p2align	4
LBB1_24:                                ##   in Loop: Header=BB1_22 Depth=1
	incq	%rbx
	cmpq	$64, %rbx
	je	LBB1_25
LBB1_22:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	-112(%rbp,%rbx), %edx
	movb	%dl, -288(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB1_24
## %bb.23:                              ##   in Loop: Header=BB1_22 Depth=1
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_mk_fn18
	xorl	%eax, %eax
	jmp	LBB1_24
LBB1_25:
	movaps	-352(%rbp), %xmm0
	movaps	-336(%rbp), %xmm1
	movaps	%xmm1, -432(%rbp)
	movaps	%xmm0, -448(%rbp)
	movaps	-288(%rbp), %xmm2
	movaps	-272(%rbp), %xmm3
	movaps	-256(%rbp), %xmm4
	movaps	-240(%rbp), %xmm5
	movaps	%xmm2, -416(%rbp)
	movaps	%xmm3, -400(%rbp)
	movaps	%xmm4, -384(%rbp)
	movaps	%xmm5, -368(%rbp)
	movq	-184(%rbp), %rax                ## 8-byte Reload
	movups	%xmm5, 80(%rax)
	movups	%xmm4, 64(%rax)
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	$64, 96(%rax)
	movaps	-176(%rbp), %xmm0
	movaps	-160(%rbp), %xmm1
	movaps	-144(%rbp), %xmm2
	movaps	-128(%rbp), %xmm3
	movups	%xmm0, 104(%rax)
	movups	%xmm1, 120(%rax)
	movups	%xmm2, 136(%rax)
	movups	%xmm3, 152(%rax)
	addq	$408, %rsp                      ## imm = 0x198
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_4hmac_update      ## -- Begin function makoto_4hmac_4hmac_update
	.p2align	4
_makoto_4hmac_4hmac_update:             ## @makoto_4hmac_4hmac_update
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
	subq	$120, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movq	(%rsi), %r13
	movq	8(%rsi), %r12
	movups	(%rdi), %xmm0
	movups	16(%rdi), %xmm1
	movaps	%xmm1, -80(%rbp)
	movaps	%xmm0, -96(%rbp)
	leaq	32(%rdi), %rax
	movq	%rax, -56(%rbp)                 ## 8-byte Spill
	movups	32(%rdi), %xmm0
	movups	48(%rdi), %xmm1
	movups	64(%rdi), %xmm2
	movups	80(%rdi), %xmm3
	movaps	%xmm3, -112(%rbp)
	movaps	%xmm2, -128(%rbp)
	movaps	%xmm1, -144(%rbp)
	movaps	%xmm0, -160(%rbp)
	movq	96(%rdi), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	testq	%r12, %r12
	je	LBB2_5
## %bb.1:
	movq	-48(%rbp), %rax                 ## 8-byte Reload
                                        ## kill: def $eax killed $eax killed $rax def $rax
	andl	$63, %eax
	xorl	%r14d, %r14d
	leaq	-160(%rbp), %r15
	jmp	LBB2_2
	.p2align	4
LBB2_4:                                 ##   in Loop: Header=BB2_2 Depth=1
	incq	%r14
	cmpq	%r14, %r12
	je	LBB2_5
LBB2_2:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%r13,%r14), %edx
	movb	%dl, -160(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB2_4
## %bb.3:                               ##   in Loop: Header=BB2_2 Depth=1
	leaq	-96(%rbp), %rdi
	movq	%r15, %rsi
	callq	_mk_fn18
	xorl	%eax, %eax
	jmp	LBB2_4
LBB2_5:
	movaps	-96(%rbp), %xmm0
	movaps	-80(%rbp), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	movaps	-160(%rbp), %xmm0
	movaps	-144(%rbp), %xmm1
	movaps	-128(%rbp), %xmm2
	movaps	-112(%rbp), %xmm3
	movq	-56(%rbp), %rax                 ## 8-byte Reload
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	addq	%r12, %rax
	movq	%rax, 96(%rbx)
	xorl	%eax, %eax
	addq	$120, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_4hmac_finalize    ## -- Begin function makoto_4hmac_4hmac_finalize
	.p2align	4
_makoto_4hmac_4hmac_finalize:           ## @makoto_4hmac_4hmac_finalize
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	pushq	%rax
	.cfi_offset %rbx, -24
	movq	%rdi, %rbx
	callq	_mk_fn44
	movq	%rbx, %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn44
_mk_fn44:                               ## @mk_fn44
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
	subq	$248, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %r14
	movq	%rdi, -152(%rbp)                ## 8-byte Spill
	leaq	-288(%rbp), %rdi
	callq	_mk_fn20
	movq	$0, -160(%rbp)
	movups	l_constinit.1+16(%rip), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	l_constinit.1(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	leaq	-224(%rbp), %r13
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorl	%eax, %eax
	leaq	-144(%rbp), %r15
	leaq	-112(%rbp), %r12
	xorl	%ebx, %ebx
	jmp	LBB4_1
	.p2align	4
LBB4_3:                                 ##   in Loop: Header=BB4_1 Depth=1
	incq	%rbx
	cmpq	$64, %rbx
	je	LBB4_4
LBB4_1:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	104(%r14,%rbx), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB4_3
## %bb.2:                               ##   in Loop: Header=BB4_1 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn18
	xorl	%eax, %eax
	jmp	LBB4_3
LBB4_4:
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm3, 48(%r13)
	movups	%xmm2, 32(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm0, (%r13)
	movaps	-256(%rbp), %xmm0
	movaps	-240(%rbp), %xmm1
	movaps	%xmm1, -128(%rbp)
	movaps	%xmm0, -144(%rbp)
	movups	(%r13), %xmm0
	movups	16(%r13), %xmm1
	movups	32(%r13), %xmm2
	movups	48(%r13), %xmm3
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm1, -96(%rbp)
	movaps	%xmm2, -80(%rbp)
	movaps	%xmm3, -64(%rbp)
	xorl	%eax, %eax
	leaq	-144(%rbp), %r14
	leaq	-112(%rbp), %r15
	xorl	%ebx, %ebx
	jmp	LBB4_5
	.p2align	4
LBB4_7:                                 ##   in Loop: Header=BB4_5 Depth=1
	incq	%rbx
	cmpq	$32, %rbx
	je	LBB4_8
LBB4_5:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	-288(%rbp,%rbx), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB4_7
## %bb.6:                               ##   in Loop: Header=BB4_5 Depth=1
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_mk_fn18
	xorl	%eax, %eax
	jmp	LBB4_7
LBB4_8:
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm3, 48(%r13)
	movups	%xmm2, 32(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm0, (%r13)
	movq	$96, -160(%rbp)
	leaq	-112(%rbp), %rdi
	leaq	-256(%rbp), %rsi
	callq	_mk_fn20
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movq	-152(%rbp), %rax                ## 8-byte Reload
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	addq	$248, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_4hmac_authenticate ## -- Begin function makoto_4hmac_4hmac_authenticate
	.p2align	4
_makoto_4hmac_4hmac_authenticate:       ## @makoto_4hmac_4hmac_authenticate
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
	subq	$296, %rsp                      ## imm = 0x128
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, -56(%rbp)                 ## 8-byte Spill
	movq	(%rdx), %rbx
	movq	8(%rdx), %r13
	leaq	-336(%rbp), %rdi
	callq	_mk_fn42
	movups	-336(%rbp), %xmm0
	movups	-320(%rbp), %xmm1
	movups	-304(%rbp), %xmm2
	movups	-288(%rbp), %xmm3
	movaps	%xmm1, -80(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm2, -160(%rbp)
	movaps	%xmm3, -144(%rbp)
	movups	-272(%rbp), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	-256(%rbp), %xmm0
	movaps	%xmm0, -112(%rbp)
	movq	-240(%rbp), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	testq	%r13, %r13
	je	LBB5_5
## %bb.1:
	movq	-48(%rbp), %rax                 ## 8-byte Reload
                                        ## kill: def $eax killed $eax killed $rax def $rax
	andl	$63, %eax
	xorl	%r14d, %r14d
	leaq	-96(%rbp), %r15
	leaq	-160(%rbp), %r12
	jmp	LBB5_2
	.p2align	4
LBB5_4:                                 ##   in Loop: Header=BB5_2 Depth=1
	incq	%r14
	cmpq	%r14, %r13
	je	LBB5_5
LBB5_2:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%rbx,%r14), %edx
	movb	%dl, -160(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB5_4
## %bb.3:                               ##   in Loop: Header=BB5_2 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn18
	xorl	%eax, %eax
	jmp	LBB5_4
LBB5_5:
	movaps	-96(%rbp), %xmm0
	movaps	-80(%rbp), %xmm1
	movaps	%xmm1, -320(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	-160(%rbp), %xmm0
	movaps	-144(%rbp), %xmm1
	movaps	-128(%rbp), %xmm2
	movaps	-112(%rbp), %xmm3
	leaq	-336(%rbp), %rax
	movups	%xmm3, 80(%rax)
	movups	%xmm2, 64(%rax)
	movups	%xmm1, 48(%rax)
	movups	%xmm0, 32(%rax)
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	addq	%r13, %rax
	movq	%rax, -240(%rbp)
	leaq	-336(%rbp), %rsi
	movq	-56(%rbp), %rbx                 ## 8-byte Reload
	movq	%rbx, %rdi
	callq	_mk_fn44
	movq	%rbx, %rax
	addq	$296, %rsp                      ## imm = 0x128
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ## -- Begin function makoto_4hmac_4hmac_verify
LCPI6_0:
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
LCPI6_1:
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.space	2
	.space	2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_4hmac_verify
	.p2align	4
_makoto_4hmac_4hmac_verify:             ## @makoto_4hmac_4hmac_verify
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r14
	pushq	%rbx
	subq	$32, %rsp
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	movq	%rdi, %rax
	movq	(%rsi), %rbx
	movq	8(%rsi), %r14
	leaq	-48(%rbp), %rdi
	movq	%rax, %rsi
	callq	_mk_fn44
	cmpq	$32, %r14
	jne	LBB6_1
## %bb.2:
	movdqa	-48(%rbp), %xmm2
	movq	-32(%rbp), %xmm1                ## xmm1 = mem[0],zero
	movq	-24(%rbp), %xmm0                ## xmm0 = mem[0],zero
	movd	-22(%rbp), %xmm3                ## xmm3 = mem[0],zero,zero,zero
	punpcklwd	%xmm0, %xmm3            ## xmm3 = xmm3[0],xmm0[0],xmm3[1],xmm0[1],xmm3[2],xmm0[2],xmm3[3],xmm0[3]
	movzbl	-18(%rbp), %ecx
	movzbl	-17(%rbp), %eax
	pxor	%xmm0, %xmm0
	pmovzxbw	%xmm2, %xmm4                    ## xmm4 = xmm2[0],zero,xmm2[1],zero,xmm2[2],zero,xmm2[3],zero,xmm2[4],zero,xmm2[5],zero,xmm2[6],zero,xmm2[7],zero
	pmovzxbw	8(%rbx), %xmm5                  ## xmm5 = mem[0],zero,mem[1],zero,mem[2],zero,mem[3],zero,mem[4],zero,mem[5],zero,mem[6],zero,mem[7],zero
	punpckhbw	%xmm0, %xmm2            ## xmm2 = xmm2[8],xmm0[8],xmm2[9],xmm0[9],xmm2[10],xmm0[10],xmm2[11],xmm0[11],xmm2[12],xmm0[12],xmm2[13],xmm0[13],xmm2[14],xmm0[14],xmm2[15],xmm0[15]
	pmovzxbw	(%rbx), %xmm6                   ## xmm6 = mem[0],zero,mem[1],zero,mem[2],zero,mem[3],zero,mem[4],zero,mem[5],zero,mem[6],zero,mem[7],zero
	movdqa	LCPI6_0(%rip), %xmm0            ## xmm0 = [256,256,256,256,256,256,256,256]
	por	%xmm0, %xmm2
	psubw	%xmm5, %xmm2
	por	%xmm0, %xmm4
	psubw	%xmm6, %xmm4
	pcmpeqw	%xmm0, %xmm2
	pcmpeqw	%xmm0, %xmm4
	packsswb	%xmm2, %xmm4
	pmovmskb	%xmm4, %edx
	xorl	$65535, %edx                    ## imm = 0xFFFF
	pshuflw	$225, %xmm3, %xmm2              ## xmm2 = xmm3[1,0,2,3,4,5,6,7]
	pmovzxbw	%xmm2, %xmm2                    ## xmm2 = xmm2[0],zero,xmm2[1],zero,xmm2[2],zero,xmm2[3],zero,xmm2[4],zero,xmm2[5],zero,xmm2[6],zero,xmm2[7],zero
	pmovzxbw	%xmm1, %xmm1                    ## xmm1 = xmm1[0],zero,xmm1[1],zero,xmm1[2],zero,xmm1[3],zero,xmm1[4],zero,xmm1[5],zero,xmm1[6],zero,xmm1[7],zero
	movd	26(%rbx), %xmm3                 ## xmm3 = mem[0],zero,zero,zero
	por	%xmm0, %xmm1
	movdqa	LCPI6_1(%rip), %xmm4            ## xmm4 = [256,256,256,256,256,256,u,u]
	por	%xmm4, %xmm2
	movzwl	24(%rbx), %esi
	movd	%esi, %xmm5
	pshuflw	$0, %xmm5, %xmm5                ## xmm5 = xmm5[0,0,0,0,4,5,6,7]
	punpcklwd	%xmm5, %xmm3            ## xmm3 = xmm3[0],xmm5[0],xmm3[1],xmm5[1],xmm3[2],xmm5[2],xmm3[3],xmm5[3]
	pshuflw	$225, %xmm3, %xmm3              ## xmm3 = xmm3[1,0,2,3,4,5,6,7]
	pmovzxbw	%xmm3, %xmm3                    ## xmm3 = xmm3[0],zero,xmm3[1],zero,xmm3[2],zero,xmm3[3],zero,xmm3[4],zero,xmm3[5],zero,xmm3[6],zero,xmm3[7],zero
	pmovzxbw	16(%rbx), %xmm5                 ## xmm5 = mem[0],zero,mem[1],zero,mem[2],zero,mem[3],zero,mem[4],zero,mem[5],zero,mem[6],zero,mem[7],zero
	psubw	%xmm3, %xmm2
	psubw	%xmm5, %xmm1
	pcmpeqw	%xmm4, %xmm2
	pcmpeqw	%xmm0, %xmm1
	packsswb	%xmm2, %xmm1
	movzbl	30(%rbx), %esi
	orl	$256, %ecx                      ## imm = 0x100
	subl	%esi, %ecx
	xorl	%esi, %esi
	cmpl	$256, %ecx                      ## imm = 0x100
	setne	%sil
	pmovmskb	%xmm1, %ecx
	notl	%ecx
	shll	$16, %ecx
	orl	%edx, %ecx
	movl	%ecx, %edx
	andl	$1073741823, %edx               ## imm = 0x3FFFFFFF
	shrl	%ecx
	andl	$357913941, %ecx                ## imm = 0x15555555
	subl	%ecx, %edx
	movl	%edx, %ecx
	andl	$858993459, %ecx                ## imm = 0x33333333
	shrl	$2, %edx
	andl	$858993459, %edx                ## imm = 0x33333333
	addl	%ecx, %edx
	movl	%edx, %ecx
	shrl	$4, %ecx
	addl	%edx, %ecx
	andl	$252645135, %ecx                ## imm = 0xF0F0F0F
	imull	$16843009, %ecx, %ecx           ## imm = 0x1010101
	shrl	$24, %ecx
	addq	%rsi, %rcx
	movzbl	31(%rbx), %edx
	orl	$256, %eax                      ## imm = 0x100
	subl	%edx, %eax
	xorl	%edx, %edx
	cmpl	$256, %eax                      ## imm = 0x100
	setne	%dl
	orq	%rcx, %rdx
	sete	%al
	jmp	LBB6_3
LBB6_1:
	xorl	%eax, %eax
LBB6_3:
	movzbl	%al, %eax
	addq	$32, %rsp
	popq	%rbx
	popq	%r14
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ## -- Begin function makoto_4hmac_4hmac_tags_equal
LCPI7_0:
	.quad	256                             ## 0x100
	.quad	256                             ## 0x100
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_4hmac_tags_equal
	.p2align	4
_makoto_4hmac_4hmac_tags_equal:         ## @makoto_4hmac_4hmac_tags_equal
	.cfi_startproc
## %bb.0:
	movq	8(%rdi), %rax
	cmpq	8(%rsi), %rax
	jne	LBB7_1
## %bb.2:
	testq	%rax, %rax
	je	LBB7_3
## %bb.4:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	movq	(%rdi), %rcx
	movq	(%rsi), %rdx
	cmpq	$4, %rax
	jae	LBB7_7
## %bb.5:
	xorl	%esi, %esi
	xorl	%edi, %edi
	jmp	LBB7_6
LBB7_1:
	xorl	%eax, %eax
	movzbl	%al, %eax
	retq
LBB7_3:
	movb	$1, %al
	movzbl	%al, %eax
	retq
LBB7_7:
	cmpq	$16, %rax
	jae	LBB7_9
## %bb.8:
	xorl	%esi, %esi
	xorl	%edi, %edi
	jmp	LBB7_13
LBB7_9:
	movq	%rax, %rsi
	andq	$-16, %rsi
	pxor	%xmm0, %xmm0
	xorl	%edi, %edi
	pxor	%xmm3, %xmm3
	pxor	%xmm6, %xmm6
	pxor	%xmm2, %xmm2
	pxor	%xmm4, %xmm4
	pxor	%xmm8, %xmm8
	pxor	%xmm5, %xmm5
	pxor	%xmm9, %xmm9
	.p2align	4
LBB7_10:                                ## =>This Inner Loop Header: Depth=1
	movdqa	%xmm6, -16(%rbp)                ## 16-byte Spill
	movdqa	%xmm0, -32(%rbp)                ## 16-byte Spill
	pmovzxbq	8(%rcx,%rdi), %xmm10            ## xmm10 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	6(%rcx,%rdi), %xmm11            ## xmm11 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	4(%rcx,%rdi), %xmm12            ## xmm12 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	2(%rcx,%rdi), %xmm13            ## xmm13 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	(%rcx,%rdi), %xmm14             ## xmm14 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	10(%rcx,%rdi), %xmm15           ## xmm15 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	12(%rcx,%rdi), %xmm7            ## xmm7 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	14(%rcx,%rdi), %xmm6            ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	14(%rdx,%rdi), %xmm0            ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	movdqa	LCPI7_0(%rip), %xmm1            ## xmm1 = [256,256]
	por	%xmm1, %xmm6
	psubq	%xmm0, %xmm6
	pmovzxbq	12(%rdx,%rdi), %xmm0            ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm7
	psubq	%xmm0, %xmm7
	pmovzxbq	10(%rdx,%rdi), %xmm0            ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm15
	psubq	%xmm0, %xmm15
	pmovzxbq	(%rdx,%rdi), %xmm0              ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm14
	psubq	%xmm0, %xmm14
	pmovzxbq	2(%rdx,%rdi), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm13
	psubq	%xmm0, %xmm13
	pmovzxbq	4(%rdx,%rdi), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm12
	psubq	%xmm0, %xmm12
	pmovzxbq	6(%rdx,%rdi), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm11
	psubq	%xmm0, %xmm11
	pmovzxbq	8(%rdx,%rdi), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm10
	psubq	%xmm0, %xmm10
	movdqa	-32(%rbp), %xmm0                ## 16-byte Reload
	pcmpeqq	%xmm1, %xmm6
	paddq	%xmm6, %xmm9
	movdqa	-16(%rbp), %xmm6                ## 16-byte Reload
	pcmpeqq	%xmm1, %xmm7
	paddq	%xmm7, %xmm5
	pcmpeqq	%xmm1, %xmm15
	paddq	%xmm15, %xmm8
	pcmpeqq	%xmm1, %xmm14
	paddq	%xmm14, %xmm0
	pcmpeqq	%xmm1, %xmm13
	paddq	%xmm13, %xmm3
	pcmpeqq	%xmm1, %xmm12
	paddq	%xmm12, %xmm6
	pcmpeqq	%xmm1, %xmm11
	paddq	%xmm11, %xmm2
	pcmpeqq	%xmm1, %xmm10
	paddq	%xmm10, %xmm4
	pcmpeqd	%xmm1, %xmm1
	psubq	%xmm1, %xmm4
	psubq	%xmm1, %xmm2
	psubq	%xmm1, %xmm6
	psubq	%xmm1, %xmm3
	psubq	%xmm1, %xmm0
	psubq	%xmm1, %xmm8
	psubq	%xmm1, %xmm5
	psubq	%xmm1, %xmm9
	addq	$16, %rdi
	cmpq	%rdi, %rsi
	jne	LBB7_10
## %bb.11:
	paddq	%xmm8, %xmm3
	paddq	%xmm9, %xmm2
	paddq	%xmm3, %xmm2
	paddq	%xmm4, %xmm0
	paddq	%xmm5, %xmm6
	paddq	%xmm0, %xmm6
	paddq	%xmm2, %xmm6
	pshufd	$238, %xmm6, %xmm0              ## xmm0 = xmm6[2,3,2,3]
	paddq	%xmm6, %xmm0
	movq	%xmm0, %rdi
	cmpq	%rsi, %rax
	je	LBB7_17
## %bb.12:
	testb	$12, %al
	je	LBB7_6
LBB7_13:
	movq	%rsi, %r8
	movq	%rax, %rsi
	andq	$-4, %rsi
	movq	%rdi, %xmm0
	pxor	%xmm1, %xmm1
	movdqa	LCPI7_0(%rip), %xmm2            ## xmm2 = [256,256]
	pcmpeqd	%xmm3, %xmm3
	.p2align	4
LBB7_14:                                ## =>This Inner Loop Header: Depth=1
	pmovzxbq	2(%rcx,%r8), %xmm4              ## xmm4 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	(%rcx,%r8), %xmm5               ## xmm5 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	(%rdx,%r8), %xmm6               ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	2(%rdx,%r8), %xmm7              ## xmm7 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm2, %xmm5
	psubq	%xmm6, %xmm5
	por	%xmm2, %xmm4
	psubq	%xmm7, %xmm4
	pcmpeqq	%xmm2, %xmm5
	paddq	%xmm5, %xmm0
	pcmpeqq	%xmm2, %xmm4
	paddq	%xmm4, %xmm1
	psubq	%xmm3, %xmm1
	psubq	%xmm3, %xmm0
	addq	$4, %r8
	cmpq	%r8, %rsi
	jne	LBB7_14
## %bb.15:
	paddq	%xmm1, %xmm0
	pshufd	$238, %xmm0, %xmm1              ## xmm1 = xmm0[2,3,2,3]
	paddq	%xmm0, %xmm1
	movq	%xmm1, %rdi
	jmp	LBB7_16
LBB7_6:
	movzbl	(%rcx,%rsi), %r8d
	movzbl	(%rdx,%rsi), %r9d
	orl	$256, %r8d                      ## imm = 0x100
	subl	%r9d, %r8d
	xorl	%r9d, %r9d
	cmpl	$256, %r8d                      ## imm = 0x100
	setne	%r9b
	addq	%r9, %rdi
	incq	%rsi
LBB7_16:
	cmpq	%rsi, %rax
	jne	LBB7_6
LBB7_17:
	testq	%rdi, %rdi
	sete	%al
	popq	%rbp
	movzbl	%al, %eax
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_9hmac_sha1_new    ## -- Begin function makoto_4hmac_9hmac_sha1_new
	.p2align	4
_makoto_4hmac_9hmac_sha1_new:           ## @makoto_4hmac_9hmac_sha1_new
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	pushq	%rax
	.cfi_offset %rbx, -24
	movq	%rdi, %rbx
	callq	_mk_fn52
	movq	%rbx, %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn52
_mk_fn52:                               ## @mk_fn52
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
	subq	$392, %rsp                      ## imm = 0x188
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movq	(%rsi), %r12
	movq	8(%rsi), %r13
	movups	l_constinit.3(%rip), %xmm0
	movaps	%xmm0, -208(%rbp)
	movl	$151509167, -192(%rbp)          ## imm = 0x907D8AF
	cmpq	$65, %r13
	jb	LBB9_6
## %bb.1:
	movl	$0, -252(%rbp)
	movups	l_constinit.4(%rip), %xmm0
	movaps	%xmm0, -176(%rbp)
	movl	$-1009589776, -160(%rbp)        ## imm = 0xC3D2E1F0
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorl	%eax, %eax
	leaq	-112(%rbp), %r15
	xorl	%r14d, %r14d
	jmp	LBB9_2
	.p2align	4
LBB9_4:                                 ##   in Loop: Header=BB9_2 Depth=1
	incq	%r14
	cmpq	%r14, %r13
	je	LBB9_5
LBB9_2:                                 ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%r12,%r14), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB9_4
## %bb.3:                               ##   in Loop: Header=BB9_2 Depth=1
	leaq	-176(%rbp), %rdi
	movq	%r15, %rsi
	callq	_mk_fn11
	xorl	%eax, %eax
	jmp	LBB9_4
LBB9_5:
	movl	-160(%rbp), %eax
	movl	%eax, -320(%rbp)
	movaps	-176(%rbp), %xmm0
	movaps	%xmm0, -336(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm0, -316(%rbp)
	movups	%xmm1, -300(%rbp)
	movups	%xmm2, -284(%rbp)
	movups	%xmm3, -268(%rbp)
	movq	%r13, -248(%rbp)
	leaq	-208(%rbp), %rdi
	leaq	-336(%rbp), %rsi
	callq	_mk_fn8
LBB9_6:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	xorl	%eax, %eax
	cmpq	$64, %r13
	ja	LBB9_9
	jmp	LBB9_7
	.p2align	4
LBB9_14:                                ##   in Loop: Header=BB9_9 Depth=1
	movzbl	-207(%rbp,%rax), %ecx
LBB9_15:                                ##   in Loop: Header=BB9_9 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -111(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -175(%rbp,%rax)
	addq	$2, %rax
	cmpq	$64, %rax
	je	LBB9_21
LBB9_9:                                 ## =>This Inner Loop Header: Depth=1
	cmpq	$19, %rax
	ja	LBB9_10
## %bb.11:                              ##   in Loop: Header=BB9_9 Depth=1
	movzbl	-208(%rbp,%rax), %ecx
	jmp	LBB9_12
	.p2align	4
LBB9_10:                                ##   in Loop: Header=BB9_9 Depth=1
	xorl	%ecx, %ecx
LBB9_12:                                ##   in Loop: Header=BB9_9 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -112(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -176(%rbp,%rax)
	cmpq	$19, %rax
	jbe	LBB9_14
## %bb.13:                              ##   in Loop: Header=BB9_9 Depth=1
	xorl	%ecx, %ecx
	jmp	LBB9_15
	.p2align	4
LBB9_19:                                ##   in Loop: Header=BB9_7 Depth=1
	movzbl	1(%r12,%rax), %edx
LBB9_20:                                ##   in Loop: Header=BB9_7 Depth=1
	movl	%edx, %esi
	xorb	$54, %sil
	movb	%sil, -111(%rbp,%rax)
	xorb	$92, %dl
	movb	%dl, -175(%rbp,%rax)
	incq	%rcx
	movq	%rcx, %rax
	cmpq	$64, %rcx
	je	LBB9_21
LBB9_7:                                 ## =>This Inner Loop Header: Depth=1
	cmpq	%r13, %rax
	jae	LBB9_8
## %bb.16:                              ##   in Loop: Header=BB9_7 Depth=1
	movzbl	(%r12,%rax), %ecx
	jmp	LBB9_17
	.p2align	4
LBB9_8:                                 ##   in Loop: Header=BB9_7 Depth=1
	xorl	%ecx, %ecx
LBB9_17:                                ##   in Loop: Header=BB9_7 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -112(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -176(%rbp,%rax)
	leaq	1(%rax), %rcx
	cmpq	%r13, %rcx
	jb	LBB9_19
## %bb.18:                              ##   in Loop: Header=BB9_7 Depth=1
	xorl	%edx, %edx
	jmp	LBB9_20
LBB9_21:
	movups	l_constinit.4(%rip), %xmm0
	movaps	%xmm0, -240(%rbp)
	movl	$-1009589776, -224(%rbp)        ## imm = 0xC3D2E1F0
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	xorl	%eax, %eax
	leaq	-240(%rbp), %r14
	leaq	-336(%rbp), %r15
	xorl	%r12d, %r12d
	jmp	LBB9_22
	.p2align	4
LBB9_24:                                ##   in Loop: Header=BB9_22 Depth=1
	incq	%r12
	cmpq	$64, %r12
	je	LBB9_25
LBB9_22:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	-112(%rbp,%r12), %edx
	movb	%dl, -336(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB9_24
## %bb.23:                              ##   in Loop: Header=BB9_22 Depth=1
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_mk_fn11
	xorl	%eax, %eax
	jmp	LBB9_24
LBB9_25:
	movl	-224(%rbp), %eax
	movl	%eax, -416(%rbp)
	movaps	-240(%rbp), %xmm0
	movaps	%xmm0, -432(%rbp)
	movaps	-336(%rbp), %xmm1
	movaps	-320(%rbp), %xmm2
	movaps	-304(%rbp), %xmm3
	movaps	-288(%rbp), %xmm4
	movups	%xmm1, -412(%rbp)
	movups	%xmm4, -364(%rbp)
	movups	%xmm3, -380(%rbp)
	movups	%xmm2, -396(%rbp)
	movl	-352(%rbp), %eax
	movl	%eax, 80(%rbx)
	movaps	-368(%rbp), %xmm1
	movups	%xmm1, 64(%rbx)
	movaps	-384(%rbp), %xmm1
	movups	%xmm1, 48(%rbx)
	movaps	-400(%rbp), %xmm1
	movups	%xmm1, 32(%rbx)
	movl	-416(%rbp), %eax
	movl	%eax, 16(%rbx)
	movq	-412(%rbp), %rax
	movq	%rax, 20(%rbx)
	movl	-404(%rbp), %eax
	movl	%eax, 28(%rbx)
	movups	%xmm0, (%rbx)
	movl	$0, 84(%rbx)
	movq	$64, 88(%rbx)
	movaps	-176(%rbp), %xmm0
	movaps	-160(%rbp), %xmm1
	movaps	-144(%rbp), %xmm2
	movaps	-128(%rbp), %xmm3
	movups	%xmm0, 96(%rbx)
	movups	%xmm1, 112(%rbx)
	movups	%xmm2, 128(%rbx)
	movups	%xmm3, 144(%rbx)
	addq	$392, %rsp                      ## imm = 0x188
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_9hmac_sha1_update ## -- Begin function makoto_4hmac_9hmac_sha1_update
	.p2align	4
_makoto_4hmac_9hmac_sha1_update:        ## @makoto_4hmac_9hmac_sha1_update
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
	subq	$120, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movq	(%rsi), %r13
	movq	8(%rsi), %r12
	movq	88(%rdi), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movl	16(%rdi), %eax
	movl	%eax, -64(%rbp)
	movups	(%rdi), %xmm0
	movaps	%xmm0, -80(%rbp)
	leaq	20(%rdi), %rax
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movups	20(%rdi), %xmm0
	movups	36(%rdi), %xmm1
	movups	52(%rdi), %xmm2
	movups	68(%rdi), %xmm3
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm1, -144(%rbp)
	movaps	%xmm2, -128(%rbp)
	movaps	%xmm3, -112(%rbp)
	testq	%r12, %r12
	je	LBB10_5
## %bb.1:
	movq	-48(%rbp), %rax                 ## 8-byte Reload
                                        ## kill: def $eax killed $eax killed $rax def $rax
	andl	$63, %eax
	xorl	%r14d, %r14d
	leaq	-160(%rbp), %r15
	jmp	LBB10_2
	.p2align	4
LBB10_4:                                ##   in Loop: Header=BB10_2 Depth=1
	incq	%r14
	cmpq	%r14, %r12
	je	LBB10_5
LBB10_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%r13,%r14), %edx
	movb	%dl, -160(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB10_4
## %bb.3:                               ##   in Loop: Header=BB10_2 Depth=1
	leaq	-80(%rbp), %rdi
	movq	%r15, %rsi
	callq	_mk_fn11
	xorl	%eax, %eax
	jmp	LBB10_4
LBB10_5:
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	addq	%r12, %rcx
	movl	-64(%rbp), %eax
	movl	%eax, 16(%rbx)
	movaps	-80(%rbp), %xmm0
	movups	%xmm0, (%rbx)
	movaps	-160(%rbp), %xmm0
	movaps	-144(%rbp), %xmm1
	movaps	-128(%rbp), %xmm2
	movaps	-112(%rbp), %xmm3
	movq	-88(%rbp), %rax                 ## 8-byte Reload
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movq	%rcx, 88(%rbx)
	xorl	%eax, %eax
	addq	$120, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_9hmac_sha1_finalize ## -- Begin function makoto_4hmac_9hmac_sha1_finalize
	.p2align	4
_makoto_4hmac_9hmac_sha1_finalize:      ## @makoto_4hmac_9hmac_sha1_finalize
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	pushq	%rax
	.cfi_offset %rbx, -24
	movq	%rdi, %rbx
	callq	_mk_fn54
	movq	%rbx, %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn54
_mk_fn54:                               ## @mk_fn54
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
	subq	$232, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %r14
	movq	%rdi, %rbx
	leaq	-240(%rbp), %rdi
	callq	_mk_fn8
	movaps	-240(%rbp), %xmm0
	movaps	%xmm0, -272(%rbp)               ## 16-byte Spill
	movaps	-224(%rbp), %xmm0
	movaps	%xmm0, -256(%rbp)               ## 16-byte Spill
	movl	$0, -156(%rbp)
	movups	l_constinit.4(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	movl	$-1009589776, -128(%rbp)        ## imm = 0xC3D2E1F0
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorl	%eax, %eax
	leaq	-144(%rbp), %r15
	leaq	-112(%rbp), %r12
	xorl	%r13d, %r13d
	jmp	LBB12_1
	.p2align	4
LBB12_3:                                ##   in Loop: Header=BB12_1 Depth=1
	incq	%r13
	cmpq	$64, %r13
	je	LBB12_4
LBB12_1:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	96(%r14,%r13), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB12_3
## %bb.2:                               ##   in Loop: Header=BB12_1 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn11
	xorl	%eax, %eax
	jmp	LBB12_3
LBB12_4:
	movl	-128(%rbp), %eax
	movl	%eax, -224(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	%xmm0, -240(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm3, -172(%rbp)
	movups	%xmm2, -188(%rbp)
	movups	%xmm1, -204(%rbp)
	movups	%xmm0, -220(%rbp)
	movups	%xmm3, -84(%rbp)
	movups	-184(%rbp), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	-200(%rbp), %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	-272(%rbp), %xmm1               ## 16-byte Reload
	movups	%xmm1, -220(%rbp)
	movaps	-256(%rbp), %xmm1               ## 16-byte Reload
	movss	%xmm1, -204(%rbp)
	movups	-84(%rbp), %xmm1
	movups	%xmm1, -172(%rbp)
	movaps	-96(%rbp), %xmm1
	movups	%xmm1, -184(%rbp)
	movups	%xmm0, -200(%rbp)
	movq	$84, -152(%rbp)
	leaq	-112(%rbp), %rdi
	leaq	-240(%rbp), %rsi
	callq	_mk_fn8
	movl	-96(%rbp), %eax
	movl	%eax, 16(%rbx)
	movups	-112(%rbp), %xmm0
	movups	%xmm0, (%rbx)
	addq	$232, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_9hmac_sha1_authenticate ## -- Begin function makoto_4hmac_9hmac_sha1_authenticate
	.p2align	4
_makoto_4hmac_9hmac_sha1_authenticate:  ## @makoto_4hmac_9hmac_sha1_authenticate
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
	subq	$280, %rsp                      ## imm = 0x118
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, -88(%rbp)                 ## 8-byte Spill
	movq	(%rdx), %r14
	movq	8(%rdx), %rbx
	leaq	-320(%rbp), %rdi
	callq	_mk_fn52
	movq	-232(%rbp), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movups	-320(%rbp), %xmm0
	movaps	%xmm0, -80(%rbp)
	movl	-304(%rbp), %eax
	movl	%eax, -64(%rbp)
	movups	-300(%rbp), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	-284(%rbp), %xmm0
	movaps	%xmm0, -144(%rbp)
	movups	-268(%rbp), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	-252(%rbp), %xmm0
	movaps	%xmm0, -112(%rbp)
	testq	%rbx, %rbx
	je	LBB13_5
## %bb.1:
	movq	-48(%rbp), %rax                 ## 8-byte Reload
                                        ## kill: def $eax killed $eax killed $rax def $rax
	andl	$63, %eax
	xorl	%r13d, %r13d
	leaq	-80(%rbp), %r15
	leaq	-160(%rbp), %r12
	jmp	LBB13_2
	.p2align	4
LBB13_4:                                ##   in Loop: Header=BB13_2 Depth=1
	incq	%r13
	cmpq	%r13, %rbx
	je	LBB13_5
LBB13_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%r14,%r13), %edx
	movb	%dl, -160(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB13_4
## %bb.3:                               ##   in Loop: Header=BB13_2 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn11
	xorl	%eax, %eax
	jmp	LBB13_4
LBB13_5:
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	addq	%rbx, %rcx
	movl	-64(%rbp), %eax
	movl	%eax, -304(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -320(%rbp)
	movaps	-160(%rbp), %xmm0
	movaps	-144(%rbp), %xmm1
	movaps	-128(%rbp), %xmm2
	movaps	-112(%rbp), %xmm3
	leaq	-320(%rbp), %rax
	movups	%xmm3, 68(%rax)
	movups	%xmm2, 52(%rax)
	movups	%xmm1, 36(%rax)
	movups	%xmm0, 20(%rax)
	movq	%rcx, -232(%rbp)
	leaq	-320(%rbp), %rsi
	movq	-88(%rbp), %rbx                 ## 8-byte Reload
	movq	%rbx, %rdi
	callq	_mk_fn54
	movq	%rbx, %rax
	addq	$280, %rsp                      ## imm = 0x118
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ## -- Begin function makoto_4hmac_9hmac_sha1_verify
LCPI14_0:
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.short	256                             ## 0x100
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_9hmac_sha1_verify
	.p2align	4
_makoto_4hmac_9hmac_sha1_verify:        ## @makoto_4hmac_9hmac_sha1_verify
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r14
	pushq	%rbx
	subq	$32, %rsp
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	movq	%rdi, %rax
	movq	(%rsi), %rbx
	movq	8(%rsi), %r14
	leaq	-48(%rbp), %rdi
	movq	%rax, %rsi
	callq	_mk_fn54
	cmpq	$20, %r14
	jne	LBB14_1
## %bb.2:
	movdqa	-48(%rbp), %xmm0
	movzbl	-32(%rbp), %edi
	movzbl	-31(%rbp), %edx
	movzbl	-30(%rbp), %ecx
	movzbl	-29(%rbp), %eax
	pxor	%xmm2, %xmm2
	pmovzxbw	%xmm0, %xmm1                    ## xmm1 = xmm0[0],zero,xmm0[1],zero,xmm0[2],zero,xmm0[3],zero,xmm0[4],zero,xmm0[5],zero,xmm0[6],zero,xmm0[7],zero
	punpckhbw	%xmm2, %xmm0            ## xmm0 = xmm0[8],xmm2[8],xmm0[9],xmm2[9],xmm0[10],xmm2[10],xmm0[11],xmm2[11],xmm0[12],xmm2[12],xmm0[13],xmm2[13],xmm0[14],xmm2[14],xmm0[15],xmm2[15]
	pmovzxbw	8(%rbx), %xmm3                  ## xmm3 = mem[0],zero,mem[1],zero,mem[2],zero,mem[3],zero,mem[4],zero,mem[5],zero,mem[6],zero,mem[7],zero
	pmovzxbw	(%rbx), %xmm4                   ## xmm4 = mem[0],zero,mem[1],zero,mem[2],zero,mem[3],zero,mem[4],zero,mem[5],zero,mem[6],zero,mem[7],zero
	movdqa	LCPI14_0(%rip), %xmm2           ## xmm2 = [256,256,256,256,256,256,256,256]
	por	%xmm2, %xmm0
	psubw	%xmm3, %xmm0
	por	%xmm2, %xmm1
	psubw	%xmm4, %xmm1
	movzbl	16(%rbx), %esi
	orl	$256, %edi                      ## imm = 0x100
	subl	%esi, %edi
	xorl	%esi, %esi
	cmpl	$256, %edi                      ## imm = 0x100
	setne	%sil
	movzbl	17(%rbx), %edi
	orl	$256, %edx                      ## imm = 0x100
	subl	%edi, %edx
	xorl	%edi, %edi
	cmpl	$256, %edx                      ## imm = 0x100
	setne	%dil
	movzbl	18(%rbx), %edx
	orl	$256, %ecx                      ## imm = 0x100
	subl	%edx, %ecx
	xorl	%edx, %edx
	cmpl	$256, %ecx                      ## imm = 0x100
	setne	%dl
	addq	%rdi, %rdx
	addq	%rsi, %rdx
	pcmpeqw	%xmm2, %xmm0
	pcmpeqw	%xmm2, %xmm1
	packsswb	%xmm0, %xmm1
	pmovmskb	%xmm1, %ecx
	notl	%ecx
	movl	%ecx, %esi
	shrl	%esi
	andl	$21845, %esi                    ## imm = 0x5555
	subl	%esi, %ecx
	movl	%ecx, %esi
	andl	$13107, %esi                    ## imm = 0x3333
	shrl	$2, %ecx
	andl	$13107, %ecx                    ## imm = 0x3333
	addl	%esi, %ecx
	movl	%ecx, %esi
	shrl	$4, %esi
	addl	%ecx, %esi
	andl	$3855, %esi                     ## imm = 0xF0F
	movl	%esi, %ecx
	shrl	$8, %ecx
	addl	%esi, %ecx
	movzbl	%cl, %ecx
	addq	%rdx, %rcx
	movzbl	19(%rbx), %edx
	orl	$256, %eax                      ## imm = 0x100
	subl	%edx, %eax
	xorl	%edx, %edx
	cmpl	$256, %eax                      ## imm = 0x100
	setne	%dl
	orq	%rcx, %rdx
	sete	%al
	jmp	LBB14_3
LBB14_1:
	xorl	%eax, %eax
LBB14_3:
	movzbl	%al, %eax
	addq	$32, %rsp
	popq	%rbx
	popq	%r14
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_11hmac_sha512_new ## -- Begin function makoto_4hmac_11hmac_sha512_new
	.p2align	4
_makoto_4hmac_11hmac_sha512_new:        ## @makoto_4hmac_11hmac_sha512_new
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	pushq	%rax
	.cfi_offset %rbx, -24
	movq	%rdi, %rbx
	callq	_mk_fn59
	movq	%rbx, %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn59
_mk_fn59:                               ## @mk_fn59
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
	subq	$936, %rsp                      ## imm = 0x3A8
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movq	(%rsi), %r12
	movq	8(%rsi), %r13
	movups	l_constinit.6(%rip), %xmm0
	movaps	%xmm0, -624(%rbp)
	movups	l_constinit.6+16(%rip), %xmm0
	movaps	%xmm0, -608(%rbp)
	movups	l_constinit.6+32(%rip), %xmm0
	movaps	%xmm0, -592(%rbp)
	movups	l_constinit.6+48(%rip), %xmm0
	movaps	%xmm0, -576(%rbp)
	cmpq	$129, %r13
	jb	LBB16_6
## %bb.1:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -432(%rbp)
	movaps	%xmm0, -416(%rbp)
	movaps	%xmm0, -400(%rbp)
	movaps	%xmm0, -384(%rbp)
	movaps	%xmm0, -368(%rbp)
	movaps	%xmm0, -352(%rbp)
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm0, -320(%rbp)
	movq	$1, -968(%rbp)
	movq	$0, -760(%rbp)
	movups	l_constinit.8+48(%rip), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	l_constinit.8+32(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	movups	l_constinit.8+16(%rip), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	l_constinit.8(%rip), %xmm0
	movaps	%xmm0, -176(%rbp)
	xorl	%eax, %eax
	leaq	-432(%rbp), %r15
	xorl	%r14d, %r14d
	jmp	LBB16_2
	.p2align	4
LBB16_4:                                ##   in Loop: Header=BB16_2 Depth=1
	incq	%r14
	cmpq	%r14, %r13
	je	LBB16_5
LBB16_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$127, %ecx
	movzbl	(%r12,%r14), %edx
	movb	%dl, -432(%rbp,%rcx)
	incq	%rax
	cmpq	$128, %rax
	jne	LBB16_4
## %bb.3:                               ##   in Loop: Header=BB16_2 Depth=1
	leaq	-176(%rbp), %rdi
	movq	%r15, %rsi
	callq	_mk_fn36
	xorl	%eax, %eax
	jmp	LBB16_4
LBB16_5:
	movaps	-176(%rbp), %xmm0
	movaps	-160(%rbp), %xmm1
	movaps	-144(%rbp), %xmm2
	movaps	-128(%rbp), %xmm3
	leaq	-960(%rbp), %rax
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movaps	-320(%rbp), %xmm0
	movups	%xmm0, 176(%rax)
	movaps	-336(%rbp), %xmm0
	movups	%xmm0, 160(%rax)
	movaps	-352(%rbp), %xmm0
	movups	%xmm0, 144(%rax)
	movaps	-368(%rbp), %xmm0
	movups	%xmm0, 128(%rax)
	movaps	-432(%rbp), %xmm0
	movaps	-416(%rbp), %xmm1
	movaps	-400(%rbp), %xmm2
	movaps	-384(%rbp), %xmm3
	movups	%xmm3, 112(%rax)
	movups	%xmm2, 96(%rax)
	movups	%xmm1, 80(%rax)
	movups	%xmm0, 64(%rax)
	movq	%r13, -768(%rbp)
	leaq	-624(%rbp), %rdi
	leaq	-968(%rbp), %rsi
	callq	_mk_fn33
LBB16_6:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -752(%rbp)
	movaps	%xmm0, -736(%rbp)
	movaps	%xmm0, -720(%rbp)
	movaps	%xmm0, -704(%rbp)
	movaps	%xmm0, -688(%rbp)
	movaps	%xmm0, -672(%rbp)
	movaps	%xmm0, -656(%rbp)
	movaps	%xmm0, -640(%rbp)
	movaps	%xmm0, -304(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	xorl	%eax, %eax
	cmpq	$128, %r13
	ja	LBB16_9
	jmp	LBB16_7
	.p2align	4
LBB16_14:                               ##   in Loop: Header=BB16_9 Depth=1
	movzbl	-623(%rbp,%rax), %ecx
LBB16_15:                               ##   in Loop: Header=BB16_9 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -751(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -303(%rbp,%rax)
	addq	$2, %rax
	cmpq	$128, %rax
	je	LBB16_21
LBB16_9:                                ## =>This Inner Loop Header: Depth=1
	cmpq	$63, %rax
	ja	LBB16_10
## %bb.11:                              ##   in Loop: Header=BB16_9 Depth=1
	movzbl	-624(%rbp,%rax), %ecx
	jmp	LBB16_12
	.p2align	4
LBB16_10:                               ##   in Loop: Header=BB16_9 Depth=1
	xorl	%ecx, %ecx
LBB16_12:                               ##   in Loop: Header=BB16_9 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -752(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -304(%rbp,%rax)
	cmpq	$63, %rax
	jbe	LBB16_14
## %bb.13:                              ##   in Loop: Header=BB16_9 Depth=1
	xorl	%ecx, %ecx
	jmp	LBB16_15
	.p2align	4
LBB16_19:                               ##   in Loop: Header=BB16_7 Depth=1
	movzbl	1(%r12,%rax), %edx
LBB16_20:                               ##   in Loop: Header=BB16_7 Depth=1
	movl	%edx, %esi
	xorb	$54, %sil
	movb	%sil, -751(%rbp,%rax)
	xorb	$92, %dl
	movb	%dl, -303(%rbp,%rax)
	incq	%rcx
	movq	%rcx, %rax
	cmpq	$128, %rcx
	je	LBB16_21
LBB16_7:                                ## =>This Inner Loop Header: Depth=1
	cmpq	%r13, %rax
	jae	LBB16_8
## %bb.16:                              ##   in Loop: Header=BB16_7 Depth=1
	movzbl	(%r12,%rax), %ecx
	jmp	LBB16_17
	.p2align	4
LBB16_8:                                ##   in Loop: Header=BB16_7 Depth=1
	xorl	%ecx, %ecx
LBB16_17:                               ##   in Loop: Header=BB16_7 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -752(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -304(%rbp,%rax)
	leaq	1(%rax), %rcx
	cmpq	%r13, %rcx
	jb	LBB16_19
## %bb.18:                              ##   in Loop: Header=BB16_7 Depth=1
	xorl	%edx, %edx
	jmp	LBB16_20
LBB16_21:
	movups	l_constinit.8+48(%rip), %xmm0
	movaps	%xmm0, -448(%rbp)
	movups	l_constinit.8+32(%rip), %xmm0
	movaps	%xmm0, -464(%rbp)
	movups	l_constinit.8+16(%rip), %xmm0
	movaps	%xmm0, -480(%rbp)
	movups	l_constinit.8(%rip), %xmm0
	movaps	%xmm0, -496(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorl	%eax, %eax
	leaq	-496(%rbp), %r14
	leaq	-176(%rbp), %r15
	xorl	%r12d, %r12d
	jmp	LBB16_22
	.p2align	4
LBB16_24:                               ##   in Loop: Header=BB16_22 Depth=1
	incq	%r12
	cmpq	$128, %r12
	je	LBB16_25
LBB16_22:                               ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$127, %ecx
	movzbl	-752(%rbp,%r12), %edx
	movb	%dl, -176(%rbp,%rcx)
	incq	%rax
	cmpq	$128, %rax
	jne	LBB16_24
## %bb.23:                              ##   in Loop: Header=BB16_22 Depth=1
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_mk_fn36
	xorl	%eax, %eax
	jmp	LBB16_24
LBB16_25:
	movaps	-496(%rbp), %xmm0
	movaps	-480(%rbp), %xmm1
	movaps	-464(%rbp), %xmm2
	movaps	-448(%rbp), %xmm3
	movaps	%xmm3, -512(%rbp)
	movaps	%xmm2, -528(%rbp)
	movaps	%xmm1, -544(%rbp)
	movaps	%xmm0, -560(%rbp)
	movaps	-176(%rbp), %xmm0
	movaps	-160(%rbp), %xmm1
	movaps	-144(%rbp), %xmm2
	movaps	-128(%rbp), %xmm3
	movaps	-112(%rbp), %xmm4
	movaps	-96(%rbp), %xmm5
	movaps	-80(%rbp), %xmm6
	movaps	-64(%rbp), %xmm7
	movq	$1, (%rbx)
	movaps	-560(%rbp), %xmm8
	movaps	-544(%rbp), %xmm9
	movaps	-528(%rbp), %xmm10
	movaps	-512(%rbp), %xmm11
	movups	%xmm8, 8(%rbx)
	movups	%xmm9, 24(%rbx)
	movups	%xmm10, 40(%rbx)
	movups	%xmm11, 56(%rbx)
	movups	%xmm0, 72(%rbx)
	movups	%xmm1, 88(%rbx)
	movups	%xmm2, 104(%rbx)
	movups	%xmm3, 120(%rbx)
	movups	%xmm4, 136(%rbx)
	movups	%xmm5, 152(%rbx)
	movups	%xmm6, 168(%rbx)
	movups	%xmm7, 184(%rbx)
	movq	$128, 200(%rbx)
	movq	$0, 208(%rbx)
	movaps	-304(%rbp), %xmm0
	movaps	-288(%rbp), %xmm1
	movaps	-272(%rbp), %xmm2
	movaps	-256(%rbp), %xmm3
	movups	%xmm0, 216(%rbx)
	movups	%xmm1, 232(%rbx)
	movups	%xmm2, 248(%rbx)
	movups	%xmm3, 264(%rbx)
	movaps	-240(%rbp), %xmm0
	movups	%xmm0, 280(%rbx)
	movaps	-224(%rbp), %xmm0
	movups	%xmm0, 296(%rbx)
	movaps	-208(%rbp), %xmm0
	movups	%xmm0, 312(%rbx)
	movaps	-192(%rbp), %xmm0
	movups	%xmm0, 328(%rbx)
	addq	$936, %rsp                      ## imm = 0x3A8
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_11hmac_sha512_update ## -- Begin function makoto_4hmac_11hmac_sha512_update
	.p2align	4
_makoto_4hmac_11hmac_sha512_update:     ## @makoto_4hmac_11hmac_sha512_update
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
	subq	$216, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movq	(%rsi), %r14
	movq	8(%rsi), %r12
	leaq	8(%rdi), %rax
	movq	%rax, -56(%rbp)                 ## 8-byte Spill
	movups	8(%rdi), %xmm0
	movups	24(%rdi), %xmm1
	movups	40(%rdi), %xmm2
	movups	56(%rdi), %xmm3
	movaps	%xmm3, -80(%rbp)
	movaps	%xmm2, -96(%rbp)
	movaps	%xmm1, -112(%rbp)
	movaps	%xmm0, -128(%rbp)
	leaq	72(%rdi), %r13
	movups	184(%rdi), %xmm0
	movaps	%xmm0, -144(%rbp)
	movups	168(%rdi), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	152(%rdi), %xmm0
	movaps	%xmm0, -176(%rbp)
	movups	136(%rdi), %xmm0
	movaps	%xmm0, -192(%rbp)
	movups	72(%rdi), %xmm0
	movups	88(%rdi), %xmm1
	movups	104(%rdi), %xmm2
	movups	120(%rdi), %xmm3
	movaps	%xmm3, -208(%rbp)
	movaps	%xmm2, -224(%rbp)
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm0, -256(%rbp)
	movq	200(%rdi), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	testq	%r12, %r12
	je	LBB17_5
## %bb.1:
	movq	-48(%rbp), %rax                 ## 8-byte Reload
                                        ## kill: def $eax killed $eax killed $rax def $rax
	andl	$127, %eax
	xorl	%r15d, %r15d
	jmp	LBB17_2
	.p2align	4
LBB17_4:                                ##   in Loop: Header=BB17_2 Depth=1
	incq	%r15
	cmpq	%r15, %r12
	je	LBB17_5
LBB17_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$127, %ecx
	movzbl	(%r14,%r15), %edx
	movb	%dl, -256(%rbp,%rcx)
	incq	%rax
	cmpq	$128, %rax
	jne	LBB17_4
## %bb.3:                               ##   in Loop: Header=BB17_2 Depth=1
	leaq	-128(%rbp), %rdi
	leaq	-256(%rbp), %rsi
	callq	_mk_fn36
	xorl	%eax, %eax
	jmp	LBB17_4
LBB17_5:
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movaps	-96(%rbp), %xmm2
	movaps	-80(%rbp), %xmm3
	movq	-56(%rbp), %rax                 ## 8-byte Reload
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movaps	-144(%rbp), %xmm0
	movups	%xmm0, 112(%r13)
	movaps	-160(%rbp), %xmm0
	movups	%xmm0, 96(%r13)
	movaps	-176(%rbp), %xmm0
	movups	%xmm0, 80(%r13)
	movaps	-192(%rbp), %xmm0
	movups	%xmm0, 64(%r13)
	movaps	-256(%rbp), %xmm0
	movaps	-240(%rbp), %xmm1
	movaps	-224(%rbp), %xmm2
	movaps	-208(%rbp), %xmm3
	movups	%xmm3, 48(%r13)
	movups	%xmm2, 32(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm0, (%r13)
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	addq	%r12, %rax
	jae	LBB17_7
## %bb.6:
	incq	208(%rbx)
LBB17_7:
	movq	%rax, 200(%rbx)
	xorl	%eax, %eax
	addq	$216, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_11hmac_sha512_finalize ## -- Begin function makoto_4hmac_11hmac_sha512_finalize
	.p2align	4
_makoto_4hmac_11hmac_sha512_finalize:   ## @makoto_4hmac_11hmac_sha512_finalize
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	pushq	%rax
	.cfi_offset %rbx, -24
	movq	%rdi, %rbx
	callq	_mk_fn61
	movq	%rbx, %rax
	addq	$8, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn61
_mk_fn61:                               ## @mk_fn61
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
	subq	$504, %rsp                      ## imm = 0x1F8
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %r14
	movq	%rdi, -120(%rbp)                ## 8-byte Spill
	leaq	-536(%rbp), %rdi
	callq	_mk_fn33
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movq	$1, -472(%rbp)
	leaq	-464(%rbp), %r13
	movups	%xmm0, -400(%rbp)
	movups	%xmm0, -384(%rbp)
	movups	%xmm0, -368(%rbp)
	movups	%xmm0, -352(%rbp)
	movups	%xmm0, -336(%rbp)
	movups	%xmm0, -320(%rbp)
	movups	%xmm0, -304(%rbp)
	movups	%xmm0, -288(%rbp)
	movups	%xmm0, -272(%rbp)
	movups	l_constinit.8+48(%rip), %xmm0
	movaps	%xmm0, -64(%rbp)
	movups	l_constinit.8+32(%rip), %xmm0
	movaps	%xmm0, -80(%rbp)
	movups	l_constinit.8+16(%rip), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	l_constinit.8(%rip), %xmm0
	movaps	%xmm0, -112(%rbp)
	xorl	%eax, %eax
	leaq	-112(%rbp), %r15
	leaq	-256(%rbp), %r12
	xorl	%ebx, %ebx
	jmp	LBB19_1
	.p2align	4
LBB19_3:                                ##   in Loop: Header=BB19_1 Depth=1
	incq	%rbx
	cmpq	$128, %rbx
	je	LBB19_4
LBB19_1:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$127, %ecx
	movzbl	216(%r14,%rbx), %edx
	movb	%dl, -256(%rbp,%rcx)
	incq	%rax
	cmpq	$128, %rax
	jne	LBB19_3
## %bb.2:                               ##   in Loop: Header=BB19_1 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn36
	xorl	%eax, %eax
	jmp	LBB19_3
LBB19_4:
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm3, 48(%r13)
	movups	%xmm2, 32(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm0, (%r13)
	movups	(%r13), %xmm0
	movups	16(%r13), %xmm1
	movups	32(%r13), %xmm2
	movups	48(%r13), %xmm3
	movaps	%xmm3, -64(%rbp)
	movaps	%xmm2, -80(%rbp)
	movaps	%xmm1, -96(%rbp)
	movaps	%xmm0, -112(%rbp)
	xorl	%eax, %eax
	leaq	-112(%rbp), %r14
	leaq	-256(%rbp), %r15
	xorl	%ebx, %ebx
	jmp	LBB19_5
	.p2align	4
LBB19_7:                                ##   in Loop: Header=BB19_5 Depth=1
	incq	%rbx
	cmpq	$64, %rbx
	je	LBB19_8
LBB19_5:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$127, %ecx
	movzbl	-536(%rbp,%rbx), %edx
	movb	%dl, -256(%rbp,%rcx)
	incq	%rax
	cmpq	$128, %rax
	jne	LBB19_7
## %bb.6:                               ##   in Loop: Header=BB19_5 Depth=1
	movq	%r14, %rdi
	movq	%r15, %rsi
	callq	_mk_fn36
	xorl	%eax, %eax
	jmp	LBB19_7
LBB19_8:
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm3, 48(%r13)
	movups	%xmm2, 32(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm0, (%r13)
	movaps	-144(%rbp), %xmm0
	movups	%xmm0, 176(%r13)
	movaps	-160(%rbp), %xmm0
	movups	%xmm0, 160(%r13)
	movaps	-176(%rbp), %xmm0
	movups	%xmm0, 144(%r13)
	movaps	-192(%rbp), %xmm0
	movups	%xmm0, 128(%r13)
	movaps	-256(%rbp), %xmm0
	movaps	-240(%rbp), %xmm1
	movaps	-224(%rbp), %xmm2
	movaps	-208(%rbp), %xmm3
	movups	%xmm3, 112(%r13)
	movups	%xmm2, 96(%r13)
	movups	%xmm1, 80(%r13)
	movups	%xmm0, 64(%r13)
	movq	$192, -272(%rbp)
	leaq	-112(%rbp), %rdi
	leaq	-472(%rbp), %rsi
	callq	_mk_fn33
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	-80(%rbp), %xmm2
	movups	-64(%rbp), %xmm3
	movq	-120(%rbp), %rax                ## 8-byte Reload
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	addq	$504, %rsp                      ## imm = 0x1F8
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4hmac_11hmac_sha512_authenticate ## -- Begin function makoto_4hmac_11hmac_sha512_authenticate
	.p2align	4
_makoto_4hmac_11hmac_sha512_authenticate: ## @makoto_4hmac_11hmac_sha512_authenticate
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
	subq	$568, %rsp                      ## imm = 0x238
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, -56(%rbp)                 ## 8-byte Spill
	movq	(%rdx), %rbx
	movq	8(%rdx), %r13
	leaq	-600(%rbp), %rdi
	callq	_mk_fn59
	movups	-592(%rbp), %xmm0
	movups	-576(%rbp), %xmm1
	movups	-560(%rbp), %xmm2
	movups	-544(%rbp), %xmm3
	movaps	%xmm3, -80(%rbp)
	movaps	%xmm2, -96(%rbp)
	movaps	%xmm1, -112(%rbp)
	movaps	%xmm0, -128(%rbp)
	movups	-528(%rbp), %xmm0
	movaps	%xmm0, -256(%rbp)
	movups	-512(%rbp), %xmm0
	movaps	%xmm0, -240(%rbp)
	movups	-496(%rbp), %xmm0
	movaps	%xmm0, -224(%rbp)
	movups	-480(%rbp), %xmm0
	movaps	%xmm0, -208(%rbp)
	movups	-464(%rbp), %xmm0
	movaps	%xmm0, -192(%rbp)
	movups	-448(%rbp), %xmm0
	movaps	%xmm0, -176(%rbp)
	movups	-432(%rbp), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	-416(%rbp), %xmm0
	movaps	%xmm0, -144(%rbp)
	movq	-400(%rbp), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	testq	%r13, %r13
	je	LBB20_5
## %bb.1:
	movq	-48(%rbp), %rax                 ## 8-byte Reload
                                        ## kill: def $eax killed $eax killed $rax def $rax
	andl	$127, %eax
	xorl	%r14d, %r14d
	leaq	-128(%rbp), %r15
	leaq	-256(%rbp), %r12
	jmp	LBB20_2
	.p2align	4
LBB20_4:                                ##   in Loop: Header=BB20_2 Depth=1
	incq	%r14
	cmpq	%r14, %r13
	je	LBB20_5
LBB20_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$127, %ecx
	movzbl	(%rbx,%r14), %edx
	movb	%dl, -256(%rbp,%rcx)
	incq	%rax
	cmpq	$128, %rax
	jne	LBB20_4
## %bb.3:                               ##   in Loop: Header=BB20_2 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn36
	xorl	%eax, %eax
	jmp	LBB20_4
LBB20_5:
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movaps	-96(%rbp), %xmm2
	movaps	-80(%rbp), %xmm3
	leaq	-600(%rbp), %rax
	movups	%xmm3, 56(%rax)
	movups	%xmm2, 40(%rax)
	movups	%xmm1, 24(%rax)
	movups	%xmm0, 8(%rax)
	movaps	-144(%rbp), %xmm0
	movups	%xmm0, 184(%rax)
	movaps	-160(%rbp), %xmm0
	movups	%xmm0, 168(%rax)
	movaps	-176(%rbp), %xmm0
	movups	%xmm0, 152(%rax)
	movaps	-192(%rbp), %xmm0
	movups	%xmm0, 136(%rax)
	movaps	-256(%rbp), %xmm0
	movaps	-240(%rbp), %xmm1
	movaps	-224(%rbp), %xmm2
	movaps	-208(%rbp), %xmm3
	movups	%xmm3, 120(%rax)
	movups	%xmm2, 104(%rax)
	movups	%xmm1, 88(%rax)
	movups	%xmm0, 72(%rax)
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	addq	%r13, %rax
	jae	LBB20_7
## %bb.6:
	incq	-392(%rbp)
LBB20_7:
	movq	%rax, -400(%rbp)
	leaq	-600(%rbp), %rsi
	movq	-56(%rbp), %rbx                 ## 8-byte Reload
	movq	%rbx, %rdi
	callq	_mk_fn61
	movq	%rbx, %rax
	addq	$568, %rsp                      ## imm = 0x238
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ## -- Begin function makoto_4hmac_11hmac_sha512_verify
LCPI21_0:
	.quad	256                             ## 0x100
	.quad	256                             ## 0x100
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_makoto_4hmac_11hmac_sha512_verify
	.p2align	4
_makoto_4hmac_11hmac_sha512_verify:     ## @makoto_4hmac_11hmac_sha512_verify
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%r14
	pushq	%rbx
	subq	$96, %rsp
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	movq	%rdi, %rax
	movq	(%rsi), %rbx
	movq	8(%rsi), %r14
	leaq	-80(%rbp), %rdi
	movq	%rax, %rsi
	callq	_mk_fn61
	cmpq	$64, %r14
	jne	LBB21_1
## %bb.2:
	pxor	%xmm0, %xmm0
	xorl	%eax, %eax
	pxor	%xmm3, %xmm3
	pxor	%xmm6, %xmm6
	pxor	%xmm2, %xmm2
	pxor	%xmm4, %xmm4
	pxor	%xmm8, %xmm8
	pxor	%xmm5, %xmm5
	pxor	%xmm9, %xmm9
	.p2align	4
LBB21_3:                                ## =>This Inner Loop Header: Depth=1
	movdqa	%xmm6, -96(%rbp)                ## 16-byte Spill
	movdqa	%xmm0, -112(%rbp)               ## 16-byte Spill
	pmovzxbq	-72(%rbp,%rax), %xmm10          ## xmm10 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-74(%rbp,%rax), %xmm11          ## xmm11 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-76(%rbp,%rax), %xmm12          ## xmm12 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-78(%rbp,%rax), %xmm13          ## xmm13 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-80(%rbp,%rax), %xmm14          ## xmm14 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-70(%rbp,%rax), %xmm15          ## xmm15 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-68(%rbp,%rax), %xmm7           ## xmm7 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	-66(%rbp,%rax), %xmm6           ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	14(%rbx,%rax), %xmm0            ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	movdqa	LCPI21_0(%rip), %xmm1           ## xmm1 = [256,256]
	por	%xmm1, %xmm6
	psubq	%xmm0, %xmm6
	pmovzxbq	12(%rbx,%rax), %xmm0            ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm7
	psubq	%xmm0, %xmm7
	pmovzxbq	10(%rbx,%rax), %xmm0            ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm15
	psubq	%xmm0, %xmm15
	pmovzxbq	(%rbx,%rax), %xmm0              ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm14
	psubq	%xmm0, %xmm14
	pmovzxbq	2(%rbx,%rax), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm13
	psubq	%xmm0, %xmm13
	pmovzxbq	4(%rbx,%rax), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm12
	psubq	%xmm0, %xmm12
	pmovzxbq	6(%rbx,%rax), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm11
	psubq	%xmm0, %xmm11
	pmovzxbq	8(%rbx,%rax), %xmm0             ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	por	%xmm1, %xmm10
	psubq	%xmm0, %xmm10
	movdqa	-112(%rbp), %xmm0               ## 16-byte Reload
	pcmpeqq	%xmm1, %xmm6
	paddq	%xmm6, %xmm9
	movdqa	-96(%rbp), %xmm6                ## 16-byte Reload
	pcmpeqq	%xmm1, %xmm7
	paddq	%xmm7, %xmm5
	pcmpeqq	%xmm1, %xmm15
	paddq	%xmm15, %xmm8
	pcmpeqq	%xmm1, %xmm14
	paddq	%xmm14, %xmm0
	pcmpeqq	%xmm1, %xmm13
	paddq	%xmm13, %xmm3
	pcmpeqq	%xmm1, %xmm12
	paddq	%xmm12, %xmm6
	pcmpeqq	%xmm1, %xmm11
	paddq	%xmm11, %xmm2
	pcmpeqq	%xmm1, %xmm10
	paddq	%xmm10, %xmm4
	pcmpeqd	%xmm1, %xmm1
	psubq	%xmm1, %xmm4
	psubq	%xmm1, %xmm2
	psubq	%xmm1, %xmm6
	psubq	%xmm1, %xmm3
	psubq	%xmm1, %xmm0
	psubq	%xmm1, %xmm8
	psubq	%xmm1, %xmm5
	psubq	%xmm1, %xmm9
	addq	$16, %rax
	cmpq	$64, %rax
	jne	LBB21_3
## %bb.4:
	paddq	%xmm8, %xmm3
	paddq	%xmm9, %xmm2
	paddq	%xmm3, %xmm2
	paddq	%xmm4, %xmm0
	paddq	%xmm5, %xmm6
	paddq	%xmm0, %xmm6
	paddq	%xmm2, %xmm6
	pshufd	$238, %xmm6, %xmm0              ## xmm0 = xmm6[2,3,2,3]
	paddq	%xmm6, %xmm0
	movq	%xmm0, %rax
	testq	%rax, %rax
	sete	%al
	jmp	LBB21_5
LBB21_1:
	xorl	%eax, %eax
LBB21_5:
	movzbl	%al, %eax
	addq	$96, %rsp
	popq	%rbx
	popq	%r14
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn20
_mk_fn20:                               ## @mk_fn20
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
	subq	$104, %rsp
	.cfi_offset %rbx, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movups	(%rsi), %xmm0
	movups	16(%rsi), %xmm1
	movaps	%xmm1, -48(%rbp)
	movaps	%xmm0, -64(%rbp)
	movups	32(%rsi), %xmm0
	movups	48(%rsi), %xmm1
	movups	64(%rsi), %xmm2
	movups	80(%rsi), %xmm3
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm1, -112(%rbp)
	movaps	%xmm2, -96(%rbp)
	movaps	%xmm3, -80(%rbp)
	movq	96(%rsi), %r14
	movl	%r14d, %r15d
	andl	$63, %r15d
	movb	$-128, -128(%rbp,%r15)
	cmpq	$63, %r15
	je	LBB22_2
## %bb.1:
	leaq	(%r15,%rbp), %rdi
	addq	$-128, %rdi
	incq	%rdi
	movq	%r15, %rsi
	xorq	$63, %rsi
	callq	___bzero
	cmpq	$56, %r15
	jb	LBB22_3
LBB22_2:
	leaq	-64(%rbp), %rdi
	leaq	-128(%rbp), %rsi
	callq	_mk_fn18
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movq	$0, -80(%rbp)
LBB22_3:
	shlq	$3, %r14
	bswapq	%r14
	movq	%r14, -72(%rbp)
	leaq	-64(%rbp), %rdi
	leaq	-128(%rbp), %rsi
	callq	_mk_fn18
	movl	-64(%rbp), %eax
	bswapl	%eax
	movl	%eax, (%rbx)
	movl	-60(%rbp), %eax
	bswapl	%eax
	movl	%eax, 4(%rbx)
	movl	-56(%rbp), %eax
	bswapl	%eax
	movl	%eax, 8(%rbx)
	movl	-52(%rbp), %eax
	bswapl	%eax
	movl	%eax, 12(%rbx)
	movl	-48(%rbp), %eax
	bswapl	%eax
	movl	%eax, 16(%rbx)
	movl	-44(%rbp), %eax
	bswapl	%eax
	movl	%eax, 20(%rbx)
	movl	-40(%rbp), %eax
	bswapl	%eax
	movl	%eax, 24(%rbx)
	movl	-36(%rbp), %eax
	bswapl	%eax
	movl	%eax, 28(%rbx)
	addq	$104, %rsp
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn18
_mk_fn18:                               ## @mk_fn18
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
	subq	$128, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	xorps	%xmm0, %xmm0
	movups	%xmm0, -232(%rbp)
	movups	%xmm0, -216(%rbp)
	movups	%xmm0, -200(%rbp)
	movups	%xmm0, -184(%rbp)
	movups	%xmm0, -168(%rbp)
	movups	%xmm0, -152(%rbp)
	movups	%xmm0, -136(%rbp)
	movups	%xmm0, -120(%rbp)
	movups	%xmm0, -104(%rbp)
	movups	%xmm0, -88(%rbp)
	movups	%xmm0, -72(%rbp)
	movups	%xmm0, -56(%rbp)
	movl	(%rsi), %eax
	bswapl	%eax
	movl	%eax, -296(%rbp)
	movl	4(%rsi), %eax
	bswapl	%eax
	movl	%eax, -292(%rbp)
	movl	8(%rsi), %eax
	bswapl	%eax
	movl	%eax, -288(%rbp)
	movl	12(%rsi), %eax
	bswapl	%eax
	movl	%eax, -284(%rbp)
	movl	16(%rsi), %eax
	bswapl	%eax
	movl	%eax, -280(%rbp)
	movl	20(%rsi), %eax
	bswapl	%eax
	movl	%eax, -276(%rbp)
	movl	24(%rsi), %eax
	bswapl	%eax
	movl	%eax, -272(%rbp)
	movl	28(%rsi), %eax
	bswapl	%eax
	movl	%eax, -268(%rbp)
	movl	32(%rsi), %eax
	bswapl	%eax
	movl	%eax, -264(%rbp)
	movl	36(%rsi), %eax
	bswapl	%eax
	movl	%eax, -260(%rbp)
	movl	40(%rsi), %eax
	bswapl	%eax
	movl	%eax, -256(%rbp)
	movl	44(%rsi), %eax
	bswapl	%eax
	movl	%eax, -252(%rbp)
	movl	48(%rsi), %eax
	bswapl	%eax
	movl	%eax, -248(%rbp)
	movl	52(%rsi), %eax
	bswapl	%eax
	movl	%eax, -244(%rbp)
	movl	56(%rsi), %eax
	bswapl	%eax
	movl	%eax, -240(%rbp)
	movl	60(%rsi), %eax
	bswapl	%eax
	movl	%eax, -236(%rbp)
	movl	$16, %eax
	.p2align	4
LBB23_1:                                ## =>This Inner Loop Header: Depth=1
	movl	-356(%rbp,%rax,4), %ecx
	movl	%ecx, %edx
	roll	$25, %edx
	movl	-304(%rbp,%rax,4), %esi
	movl	%ecx, %r8d
	roll	$14, %r8d
	xorl	%edx, %r8d
	movl	%esi, %edx
	roll	$15, %edx
	shrl	$3, %ecx
	movl	%esi, %r9d
	roll	$13, %r9d
	xorl	%r8d, %ecx
	xorl	%edx, %r9d
	shrl	$10, %esi
	xorl	%r9d, %esi
	addl	-360(%rbp,%rax,4), %ecx
	addl	-324(%rbp,%rax,4), %ecx
	addl	%esi, %ecx
	movl	%ecx, -296(%rbp,%rax,4)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB23_1
## %bb.2:
	movdqu	(%rdi), %xmm1
	movl	(%rdi), %ebx
	movl	4(%rdi), %r14d
	movl	8(%rdi), %r8d
	movl	12(%rdi), %r9d
	movdqu	16(%rdi), %xmm0
	movl	16(%rdi), %esi
	movl	20(%rdi), %edx
	movl	24(%rdi), %ecx
	movl	28(%rdi), %eax
	xorl	%r10d, %r10d
	leaq	_mk_table0(%rip), %r11
	.p2align	4
LBB23_3:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %r12d
	movl	%ecx, %eax
	movl	%edx, %ecx
	movl	%esi, %edx
	movl	%r9d, %esi
	movl	%edx, %r15d
	roll	$26, %r15d
	movl	%r8d, %r9d
	movl	%edx, %r13d
	roll	$21, %r13d
	movl	%r14d, %r8d
	movl	%edx, %r14d
	roll	$7, %r14d
	xorl	%r15d, %r13d
	xorl	%r13d, %r14d
	movl	%ecx, %r15d
	xorl	%eax, %r15d
	andl	%edx, %r15d
	xorl	%eax, %r15d
	addl	%r12d, %r15d
	addl	%r14d, %r15d
	addl	(%r10,%r11), %r15d
	addl	-296(%rbp,%r10), %r15d
	movl	%ebx, %r14d
	roll	$30, %ebx
	movl	%r14d, %r12d
	roll	$19, %r12d
	xorl	%ebx, %r12d
	movl	%r14d, %r13d
	roll	$10, %r13d
	xorl	%r12d, %r13d
	movl	%r8d, %r12d
	xorl	%r9d, %r12d
	andl	%r14d, %r12d
	movl	%r8d, %ebx
	andl	%r9d, %ebx
	xorl	%r12d, %ebx
	addl	%r13d, %ebx
	addl	%r15d, %esi
	addl	%r15d, %ebx
	addq	$4, %r10
	cmpq	$256, %r10                      ## imm = 0x100
	jne	LBB23_3
## %bb.4:
	movd	%ebx, %xmm2
	pinsrd	$1, %r14d, %xmm2
	pinsrd	$2, %r8d, %xmm2
	pinsrd	$3, %r9d, %xmm2
	paddd	%xmm1, %xmm2
	movdqu	%xmm2, (%rdi)
	movd	%esi, %xmm1
	pinsrd	$1, %edx, %xmm1
	pinsrd	$2, %ecx, %xmm1
	pinsrd	$3, %eax, %xmm1
	paddd	%xmm0, %xmm1
	movdqu	%xmm1, 16(%rdi)
	addq	$128, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn8
_mk_fn8:                                ## @mk_fn8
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
	subq	$88, %rsp
	.cfi_offset %rbx, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movl	16(%rsi), %eax
	movl	%eax, -32(%rbp)
	movups	(%rsi), %xmm0
	movaps	%xmm0, -48(%rbp)
	movups	20(%rsi), %xmm0
	movups	36(%rsi), %xmm1
	movups	52(%rsi), %xmm2
	movups	68(%rsi), %xmm3
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm1, -96(%rbp)
	movaps	%xmm2, -80(%rbp)
	movaps	%xmm3, -64(%rbp)
	movq	88(%rsi), %r14
	movl	%r14d, %r15d
	andl	$63, %r15d
	movb	$-128, -112(%rbp,%r15)
	cmpq	$63, %r15
	je	LBB24_2
## %bb.1:
	leaq	(%r15,%rbp), %rdi
	addq	$-112, %rdi
	incq	%rdi
	movq	%r15, %rsi
	xorq	$63, %rsi
	callq	___bzero
	cmpq	$56, %r15
	jb	LBB24_3
LBB24_2:
	leaq	-48(%rbp), %rdi
	leaq	-112(%rbp), %rsi
	callq	_mk_fn11
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movq	$0, -64(%rbp)
LBB24_3:
	shlq	$3, %r14
	bswapq	%r14
	movq	%r14, -56(%rbp)
	leaq	-48(%rbp), %rdi
	leaq	-112(%rbp), %rsi
	callq	_mk_fn11
	movl	-48(%rbp), %eax
	bswapl	%eax
	movl	%eax, (%rbx)
	movl	-44(%rbp), %eax
	bswapl	%eax
	movl	%eax, 4(%rbx)
	movl	-40(%rbp), %eax
	bswapl	%eax
	movl	%eax, 8(%rbx)
	movl	-36(%rbp), %eax
	bswapl	%eax
	movl	%eax, 12(%rbx)
	movl	-32(%rbp), %eax
	bswapl	%eax
	movl	%eax, 16(%rbx)
	addq	$88, %rsp
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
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
	pushq	%rbx
	subq	$192, %rsp
	.cfi_offset %rbx, -24
	xorps	%xmm0, %xmm0
	movups	%xmm0, -264(%rbp)
	movups	%xmm0, -248(%rbp)
	movups	%xmm0, -232(%rbp)
	movups	%xmm0, -216(%rbp)
	movups	%xmm0, -200(%rbp)
	movups	%xmm0, -184(%rbp)
	movups	%xmm0, -168(%rbp)
	movups	%xmm0, -152(%rbp)
	movups	%xmm0, -136(%rbp)
	movups	%xmm0, -120(%rbp)
	movups	%xmm0, -104(%rbp)
	movups	%xmm0, -88(%rbp)
	movups	%xmm0, -72(%rbp)
	movups	%xmm0, -56(%rbp)
	movups	%xmm0, -40(%rbp)
	movups	%xmm0, -24(%rbp)
	movl	(%rsi), %eax
	bswapl	%eax
	movl	%eax, -328(%rbp)
	movl	4(%rsi), %eax
	bswapl	%eax
	movl	%eax, -324(%rbp)
	movl	8(%rsi), %eax
	bswapl	%eax
	movl	%eax, -320(%rbp)
	movl	12(%rsi), %eax
	bswapl	%eax
	movl	%eax, -316(%rbp)
	movl	16(%rsi), %eax
	bswapl	%eax
	movl	%eax, -312(%rbp)
	movl	20(%rsi), %eax
	bswapl	%eax
	movl	%eax, -308(%rbp)
	movl	24(%rsi), %eax
	bswapl	%eax
	movl	%eax, -304(%rbp)
	movl	28(%rsi), %eax
	bswapl	%eax
	movl	%eax, -300(%rbp)
	movl	32(%rsi), %eax
	bswapl	%eax
	movl	%eax, -296(%rbp)
	movl	36(%rsi), %eax
	bswapl	%eax
	movl	%eax, -292(%rbp)
	movl	40(%rsi), %eax
	bswapl	%eax
	movl	%eax, -288(%rbp)
	movl	44(%rsi), %eax
	bswapl	%eax
	movl	%eax, -284(%rbp)
	movl	48(%rsi), %eax
	bswapl	%eax
	movl	%eax, -280(%rbp)
	movl	52(%rsi), %eax
	bswapl	%eax
	movl	%eax, -276(%rbp)
	movl	56(%rsi), %eax
	bswapl	%eax
	movl	%eax, -272(%rbp)
	movl	60(%rsi), %eax
	bswapl	%eax
	movl	%eax, -268(%rbp)
	movl	$16, %eax
	.p2align	4
LBB25_1:                                ## =>This Inner Loop Header: Depth=1
	movl	-360(%rbp,%rax,4), %ecx
	xorl	-340(%rbp,%rax,4), %ecx
	xorl	-384(%rbp,%rax,4), %ecx
	xorl	-392(%rbp,%rax,4), %ecx
	roll	%ecx
	movl	%ecx, -328(%rbp,%rax,4)
	incq	%rax
	cmpq	$80, %rax
	jne	LBB25_1
## %bb.2:
	movdqu	(%rdi), %xmm0
	movl	(%rdi), %r11d
	movl	4(%rdi), %esi
	movl	8(%rdi), %edx
	movl	12(%rdi), %ecx
	movl	16(%rdi), %eax
	xorl	%r9d, %r9d
	movl	%eax, %r8d
	jmp	LBB25_3
	.p2align	4
LBB25_4:                                ##   in Loop: Header=BB25_3 Depth=1
	movl	%ecx, %ebx
	xorl	%r8d, %ebx
	andl	%edx, %ebx
	xorl	%r8d, %ebx
	addl	$1518500249, %ebx               ## imm = 0x5A827999
LBB25_10:                               ##   in Loop: Header=BB25_3 Depth=1
	movl	%esi, %r11d
	roll	$5, %r11d
	addl	%r10d, %r11d
	addl	%ebx, %r11d
	addl	-328(%rbp,%r9,4), %r11d
	roll	$30, %edx
	incq	%r9
	cmpq	$80, %r9
	je	LBB25_11
LBB25_3:                                ## =>This Inner Loop Header: Depth=1
	movl	%r8d, %r10d
	movl	%ecx, %r8d
	movl	%edx, %ecx
	movl	%esi, %edx
	movl	%r11d, %esi
	cmpq	$19, %r9
	jbe	LBB25_4
## %bb.5:                               ##   in Loop: Header=BB25_3 Depth=1
	cmpq	$39, %r9
	ja	LBB25_7
## %bb.6:                               ##   in Loop: Header=BB25_3 Depth=1
	movl	%ecx, %ebx
	xorl	%r8d, %ebx
	xorl	%edx, %ebx
	addl	$1859775393, %ebx               ## imm = 0x6ED9EBA1
	jmp	LBB25_10
	.p2align	4
LBB25_7:                                ##   in Loop: Header=BB25_3 Depth=1
	cmpq	$59, %r9
	ja	LBB25_9
## %bb.8:                               ##   in Loop: Header=BB25_3 Depth=1
	movl	%ecx, %r11d
	orl	%r8d, %r11d
	andl	%edx, %r11d
	movl	%ecx, %ebx
	andl	%r8d, %ebx
	orl	%r11d, %ebx
	addl	$-1894007588, %ebx              ## imm = 0x8F1BBCDC
	jmp	LBB25_10
LBB25_9:                                ##   in Loop: Header=BB25_3 Depth=1
	movl	%ecx, %ebx
	xorl	%r8d, %ebx
	xorl	%edx, %ebx
	addl	$-899497514, %ebx               ## imm = 0xCA62C1D6
	jmp	LBB25_10
LBB25_11:
	movd	%r11d, %xmm1
	pinsrd	$1, %esi, %xmm1
	pinsrd	$2, %edx, %xmm1
	pinsrd	$3, %ecx, %xmm1
	paddd	%xmm0, %xmm1
	movdqu	%xmm1, (%rdi)
	addl	%eax, %r8d
	movl	%r8d, 16(%rdi)
	addq	$192, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ## -- Begin function mk_fn33
LCPI26_0:
	.byte	3                               ## 0x3
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	10                              ## 0xa
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
LCPI26_1:
	.byte	255                             ## 0xff
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	255                             ## 0xff
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
	.byte	0                               ## 0x0
LCPI26_2:
	.byte	7                               ## 0x7
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	14                              ## 0xe
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	5                               ## 0x5
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	12                              ## 0xc
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.byte	128                             ## 0x80
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	4
_mk_fn33:                               ## @mk_fn33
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
	subq	$192, %rsp
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %r14
	movq	%rdi, %rbx
	movups	8(%rsi), %xmm0
	movups	24(%rsi), %xmm1
	movups	40(%rsi), %xmm2
	movups	56(%rsi), %xmm3
	movaps	%xmm3, -176(%rbp)
	movaps	%xmm2, -192(%rbp)
	movaps	%xmm1, -208(%rbp)
	movaps	%xmm0, -224(%rbp)
	movups	72(%rsi), %xmm0
	movups	88(%rsi), %xmm1
	movups	104(%rsi), %xmm2
	movups	120(%rsi), %xmm3
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm1, -144(%rbp)
	movaps	%xmm2, -128(%rbp)
	movaps	%xmm3, -112(%rbp)
	movups	136(%rsi), %xmm0
	movaps	%xmm0, -96(%rbp)
	movups	152(%rsi), %xmm0
	movaps	%xmm0, -80(%rbp)
	movups	168(%rsi), %xmm0
	movaps	%xmm0, -64(%rbp)
	movups	184(%rsi), %xmm0
	movaps	%xmm0, -48(%rbp)
	movq	200(%rsi), %r15
	movl	%r15d, %r12d
	andl	$127, %r12d
	movb	$-128, -160(%rbp,%r12)
	cmpq	$127, %r12
	je	LBB26_2
## %bb.1:
	leaq	(%r12,%rbp), %rdi
	addq	$-160, %rdi
	incq	%rdi
	movq	%r12, %rsi
	xorq	$127, %rsi
	callq	___bzero
	cmpq	$112, %r12
	jb	LBB26_3
LBB26_2:
	leaq	-224(%rbp), %rdi
	leaq	-160(%rbp), %rsi
	callq	_mk_fn36
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
LBB26_3:
	movq	208(%r14), %rax
	shldq	$3, %r15, %rax
	leal	(,%r15,8), %ecx
	movb	%al, -41(%rbp)
	movb	%cl, -33(%rbp)
	movb	%ah, -42(%rbp)
	movl	%r15d, %ecx
	shrl	$5, %ecx
	movb	%cl, -34(%rbp)
	movl	%eax, %ecx
	shrl	$16, %ecx
	movb	%cl, -43(%rbp)
	movl	%r15d, %ecx
	shrl	$13, %ecx
	movb	%cl, -35(%rbp)
	movl	%eax, %ecx
	shrl	$24, %ecx
	movb	%cl, -44(%rbp)
	movl	%r15d, %ecx
	shrl	$21, %ecx
	movb	%cl, -36(%rbp)
	movq	%rax, %rcx
	shrq	$32, %rcx
	movb	%cl, -45(%rbp)
	movq	%r15, %rcx
	shrq	$29, %rcx
	movb	%cl, -37(%rbp)
	movq	%rax, %rcx
	shrq	$40, %rcx
	movb	%cl, -46(%rbp)
	movq	%r15, %rcx
	shrq	$37, %rcx
	movb	%cl, -38(%rbp)
	movq	%rax, %rcx
	shrq	$48, %rcx
	movb	%cl, -47(%rbp)
	movq	%r15, %rcx
	shrq	$45, %rcx
	movb	%cl, -39(%rbp)
	shrq	$56, %rax
	movb	%al, -48(%rbp)
	shrq	$53, %r15
	movb	%r15b, -40(%rbp)
	leaq	-224(%rbp), %rdi
	leaq	-160(%rbp), %rsi
	callq	_mk_fn36
	xorps	%xmm0, %xmm0
	movups	%xmm0, (%rbx)
	movups	%xmm0, 16(%rbx)
	movups	%xmm0, 32(%rbx)
	movups	%xmm0, 48(%rbx)
	movq	-224(%rbp), %xmm2               ## xmm2 = mem[0],zero
	pshufd	$68, %xmm2, %xmm3               ## xmm3 = xmm2[0,1,0,1]
	psrlq	$8, %xmm2
	pblendw	$240, %xmm3, %xmm2              ## xmm2 = xmm2[0,1,2,3],xmm3[4,5,6,7]
	movdqa	LCPI26_0(%rip), %xmm0           ## xmm0 = [3,128,128,128,128,128,128,128,10,128,128,128,128,128,128,128]
	movdqa	%xmm3, %xmm4
	pshufb	%xmm0, %xmm4
	movdqa	LCPI26_1(%rip), %xmm1           ## xmm1 = [255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0]
	pand	%xmm1, %xmm2
	packusdw	%xmm2, %xmm4
	movdqa	LCPI26_2(%rip), %xmm2           ## xmm2 = [7,128,128,128,14,128,128,128,5,128,128,128,12,128,128,128]
	pshufb	%xmm2, %xmm3
	packusdw	%xmm4, %xmm3
	packuswb	%xmm3, %xmm3
	movq	%xmm3, (%rbx)
	movq	-216(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 8(%rbx)
	movq	-208(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 16(%rbx)
	movq	-200(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 24(%rbx)
	movq	-192(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 32(%rbx)
	movq	-184(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 40(%rbx)
	movq	-176(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 48(%rbx)
	movq	-168(%rbp), %xmm3               ## xmm3 = mem[0],zero
	pshufd	$68, %xmm3, %xmm4               ## xmm4 = xmm3[0,1,0,1]
	psrlq	$8, %xmm3
	pblendw	$240, %xmm4, %xmm3              ## xmm3 = xmm3[0,1,2,3],xmm4[4,5,6,7]
	movdqa	%xmm4, %xmm5
	pshufb	%xmm0, %xmm5
	pand	%xmm1, %xmm3
	packusdw	%xmm3, %xmm5
	pshufb	%xmm2, %xmm4
	packusdw	%xmm5, %xmm4
	packuswb	%xmm4, %xmm4
	movq	%xmm4, 56(%rbx)
	addq	$192, %rsp
	popq	%rbx
	popq	%r12
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn36
_mk_fn36:                               ## @mk_fn36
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
	subq	$576, %rsp                      ## imm = 0x240
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	xorps	%xmm0, %xmm0
	movups	%xmm0, -728(%rbp)
	movups	%xmm0, -744(%rbp)
	movups	%xmm0, -696(%rbp)
	movups	%xmm0, -712(%rbp)
	movups	%xmm0, -664(%rbp)
	movups	%xmm0, -680(%rbp)
	movups	%xmm0, -632(%rbp)
	movups	%xmm0, -648(%rbp)
	movups	%xmm0, -600(%rbp)
	movups	%xmm0, -616(%rbp)
	movups	%xmm0, -568(%rbp)
	movups	%xmm0, -584(%rbp)
	movups	%xmm0, -536(%rbp)
	movups	%xmm0, -552(%rbp)
	movups	%xmm0, -504(%rbp)
	movups	%xmm0, -520(%rbp)
	movups	%xmm0, -472(%rbp)
	movups	%xmm0, -488(%rbp)
	movups	%xmm0, -440(%rbp)
	movups	%xmm0, -456(%rbp)
	movups	%xmm0, -408(%rbp)
	movups	%xmm0, -424(%rbp)
	movups	%xmm0, -376(%rbp)
	movups	%xmm0, -392(%rbp)
	movups	%xmm0, -344(%rbp)
	movups	%xmm0, -360(%rbp)
	movups	%xmm0, -312(%rbp)
	movups	%xmm0, -328(%rbp)
	movups	%xmm0, -280(%rbp)
	movups	%xmm0, -296(%rbp)
	movups	%xmm0, -248(%rbp)
	movups	%xmm0, -264(%rbp)
	movups	%xmm0, -216(%rbp)
	movups	%xmm0, -232(%rbp)
	movups	%xmm0, -184(%rbp)
	movups	%xmm0, -200(%rbp)
	movups	%xmm0, -152(%rbp)
	movups	%xmm0, -168(%rbp)
	movups	%xmm0, -120(%rbp)
	movups	%xmm0, -136(%rbp)
	xorl	%eax, %eax
	.p2align	4
LBB27_1:                                ## =>This Inner Loop Header: Depth=1
	movq	%rax, %rcx
	andq	$-8, %rcx
	movq	-744(%rbp,%rcx), %rdx
	shlq	$8, %rdx
	movzbl	(%rsi,%rax), %r8d
	orq	%rdx, %r8
	movq	%r8, -744(%rbp,%rcx)
	shlq	$8, %r8
	movzbl	1(%rsi,%rax), %edx
	orq	%r8, %rdx
	movq	%rdx, -744(%rbp,%rcx)
	addq	$2, %rax
	cmpq	$128, %rax
	jne	LBB27_1
## %bb.2:
	movl	$16, %eax
	movq	-744(%rbp), %rdx
	.p2align	4
LBB27_3:                                ## =>This Inner Loop Header: Depth=1
	movq	-864(%rbp,%rax,8), %rcx
	movq	-760(%rbp,%rax,8), %rsi
	movq	%rcx, %r8
	rorq	%r8
	movq	%rcx, %r9
	rolq	$56, %r9
	xorq	%r8, %r9
	movq	%rcx, %r8
	shrq	$7, %r8
	xorq	%r9, %r8
	addq	%rdx, %r8
	movq	%rsi, %rdx
	rolq	$45, %rdx
	movq	%rsi, %r9
	rolq	$3, %r9
	xorq	%rdx, %r9
	shrq	$6, %rsi
	xorq	%r9, %rsi
	addq	-800(%rbp,%rax,8), %r8
	addq	%rsi, %r8
	movq	%r8, -744(%rbp,%rax,8)
	incq	%rax
	movq	%rcx, %rdx
	cmpq	$80, %rax
	jne	LBB27_3
## %bb.4:
	movq	(%rdi), %r9
	movq	8(%rdi), %rcx
	movq	16(%rdi), %rsi
	movq	24(%rdi), %r13
	movq	32(%rdi), %r12
	movq	40(%rdi), %r8
	movq	48(%rdi), %rbx
	movq	56(%rdi), %r11
	xorl	%eax, %eax
	leaq	_mk_table1(%rip), %rdx
	movq	%r9, -48(%rbp)                  ## 8-byte Spill
	movq	%rcx, -56(%rbp)                 ## 8-byte Spill
	movq	%rsi, -64(%rbp)                 ## 8-byte Spill
	movq	%r13, -72(%rbp)                 ## 8-byte Spill
	movq	%r12, -80(%rbp)                 ## 8-byte Spill
	movq	%r8, -88(%rbp)                  ## 8-byte Spill
	movq	%rbx, -96(%rbp)                 ## 8-byte Spill
	movq	%r11, -104(%rbp)                ## 8-byte Spill
	.p2align	4
LBB27_5:                                ## =>This Inner Loop Header: Depth=1
	movq	%r11, %r10
	movq	%rbx, %r11
	movq	%r8, %rbx
	movq	%r12, %r8
	movq	%r13, %r12
	movq	%r8, %r14
	rolq	$50, %r14
	movq	%rsi, %r13
	movq	%r8, %r15
	rolq	$46, %r15
	movq	%rcx, %rsi
	movq	%r8, %rcx
	rolq	$23, %rcx
	xorq	%r14, %r15
	xorq	%r15, %rcx
	movq	%rbx, %r14
	xorq	%r11, %r14
	andq	%r8, %r14
	xorq	%r11, %r14
	addq	%r10, %r14
	addq	%rcx, %r14
	addq	(%rax,%rdx), %r14
	addq	-744(%rbp,%rax), %r14
	movq	%r9, %rcx
	rolq	$36, %r9
	movq	%rcx, %r10
	rolq	$30, %r10
	xorq	%r9, %r10
	movq	%rcx, %r15
	rolq	$25, %r15
	xorq	%r10, %r15
	movq	%rsi, %r10
	xorq	%r13, %r10
	andq	%rcx, %r10
	movq	%rsi, %r9
	andq	%r13, %r9
	xorq	%r10, %r9
	addq	%r15, %r9
	addq	%r14, %r12
	addq	%r14, %r9
	addq	$8, %rax
	cmpq	$640, %rax                      ## imm = 0x280
	jne	LBB27_5
## %bb.6:
	addq	-48(%rbp), %r9                  ## 8-byte Folded Reload
	movq	%r9, (%rdi)
	addq	-56(%rbp), %rcx                 ## 8-byte Folded Reload
	movq	%rcx, 8(%rdi)
	addq	-64(%rbp), %rsi                 ## 8-byte Folded Reload
	movq	%rsi, 16(%rdi)
	addq	-72(%rbp), %r13                 ## 8-byte Folded Reload
	movq	%r13, 24(%rdi)
	addq	-80(%rbp), %r12                 ## 8-byte Folded Reload
	movq	%r12, 32(%rdi)
	addq	-88(%rbp), %r8                  ## 8-byte Folded Reload
	movq	%r8, 40(%rdi)
	addq	-96(%rbp), %rbx                 ## 8-byte Folded Reload
	movq	%rbx, 48(%rdi)
	addq	-104(%rbp), %r11                ## 8-byte Folded Reload
	movq	%r11, 56(%rdi)
	addq	$576, %rsp                      ## imm = 0x240
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.section	__TEXT,__const
l_constinit:                            ## @constinit
	.ascii	"\343\260\304B\230\374\034\024\232\373\364\310\231o\271$'\256A\344d\233\223L\244\225\231\033xR\270U"

	.p2align	2, 0x0                          ## @mk_table0
_mk_table0:
	.long	1116352408                      ## 0x428a2f98
	.long	1899447441                      ## 0x71374491
	.long	3049323471                      ## 0xb5c0fbcf
	.long	3921009573                      ## 0xe9b5dba5
	.long	961987163                       ## 0x3956c25b
	.long	1508970993                      ## 0x59f111f1
	.long	2453635748                      ## 0x923f82a4
	.long	2870763221                      ## 0xab1c5ed5
	.long	3624381080                      ## 0xd807aa98
	.long	310598401                       ## 0x12835b01
	.long	607225278                       ## 0x243185be
	.long	1426881987                      ## 0x550c7dc3
	.long	1925078388                      ## 0x72be5d74
	.long	2162078206                      ## 0x80deb1fe
	.long	2614888103                      ## 0x9bdc06a7
	.long	3248222580                      ## 0xc19bf174
	.long	3835390401                      ## 0xe49b69c1
	.long	4022224774                      ## 0xefbe4786
	.long	264347078                       ## 0xfc19dc6
	.long	604807628                       ## 0x240ca1cc
	.long	770255983                       ## 0x2de92c6f
	.long	1249150122                      ## 0x4a7484aa
	.long	1555081692                      ## 0x5cb0a9dc
	.long	1996064986                      ## 0x76f988da
	.long	2554220882                      ## 0x983e5152
	.long	2821834349                      ## 0xa831c66d
	.long	2952996808                      ## 0xb00327c8
	.long	3210313671                      ## 0xbf597fc7
	.long	3336571891                      ## 0xc6e00bf3
	.long	3584528711                      ## 0xd5a79147
	.long	113926993                       ## 0x6ca6351
	.long	338241895                       ## 0x14292967
	.long	666307205                       ## 0x27b70a85
	.long	773529912                       ## 0x2e1b2138
	.long	1294757372                      ## 0x4d2c6dfc
	.long	1396182291                      ## 0x53380d13
	.long	1695183700                      ## 0x650a7354
	.long	1986661051                      ## 0x766a0abb
	.long	2177026350                      ## 0x81c2c92e
	.long	2456956037                      ## 0x92722c85
	.long	2730485921                      ## 0xa2bfe8a1
	.long	2820302411                      ## 0xa81a664b
	.long	3259730800                      ## 0xc24b8b70
	.long	3345764771                      ## 0xc76c51a3
	.long	3516065817                      ## 0xd192e819
	.long	3600352804                      ## 0xd6990624
	.long	4094571909                      ## 0xf40e3585
	.long	275423344                       ## 0x106aa070
	.long	430227734                       ## 0x19a4c116
	.long	506948616                       ## 0x1e376c08
	.long	659060556                       ## 0x2748774c
	.long	883997877                       ## 0x34b0bcb5
	.long	958139571                       ## 0x391c0cb3
	.long	1322822218                      ## 0x4ed8aa4a
	.long	1537002063                      ## 0x5b9cca4f
	.long	1747873779                      ## 0x682e6ff3
	.long	1955562222                      ## 0x748f82ee
	.long	2024104815                      ## 0x78a5636f
	.long	2227730452                      ## 0x84c87814
	.long	2361852424                      ## 0x8cc70208
	.long	2428436474                      ## 0x90befffa
	.long	2756734187                      ## 0xa4506ceb
	.long	3204031479                      ## 0xbef9a3f7
	.long	3329325298                      ## 0xc67178f2

	.p2align	2, 0x0                          ## @constinit.1
l_constinit.1:
	.long	1779033703                      ## 0x6a09e667
	.long	3144134277                      ## 0xbb67ae85
	.long	1013904242                      ## 0x3c6ef372
	.long	2773480762                      ## 0xa54ff53a
	.long	1359893119                      ## 0x510e527f
	.long	2600822924                      ## 0x9b05688c
	.long	528734635                       ## 0x1f83d9ab
	.long	1541459225                      ## 0x5be0cd19

l_constinit.3:                          ## @constinit.3
	.ascii	"\3329\243\356^kK\r2U\277\357\225`\030\220\257\330\007\t"

	.p2align	2, 0x0                          ## @constinit.4
l_constinit.4:
	.long	1732584193                      ## 0x67452301
	.long	4023233417                      ## 0xefcdab89
	.long	2562383102                      ## 0x98badcfe
	.long	271733878                       ## 0x10325476
	.long	3285377520                      ## 0xc3d2e1f0

l_constinit.6:                          ## @constinit.6
	.ascii	"\317\203\3415~\357\270\275\361T(P\326m\200\007\326 \344\005\013W\025\334\203\364\251!\323l\351\316G\320\321<]\205\362\260\377\203\030\322\207~\354/c\2711\275GAz\201\24582z\371'\332>"

	.p2align	3, 0x0                          ## @constinit.8
l_constinit.8:
	.quad	7640891576956012808             ## 0x6a09e667f3bcc908
	.quad	-4942790177534073029            ## 0xbb67ae8584caa73b
	.quad	4354685564936845355             ## 0x3c6ef372fe94f82b
	.quad	-6534734903238641935            ## 0xa54ff53a5f1d36f1
	.quad	5840696475078001361             ## 0x510e527fade682d1
	.quad	-7276294671716946913            ## 0x9b05688c2b3e6c1f
	.quad	2270897969802886507             ## 0x1f83d9abfb41bd6b
	.quad	6620516959819538809             ## 0x5be0cd19137e2179

	.p2align	3, 0x0                          ## @mk_table1
_mk_table1:
	.quad	4794697086780616226             ## 0x428a2f98d728ae22
	.quad	8158064640168781261             ## 0x7137449123ef65cd
	.quad	-5349999486874862801            ## 0xb5c0fbcfec4d3b2f
	.quad	-1606136188198331460            ## 0xe9b5dba58189dbbc
	.quad	4131703408338449720             ## 0x3956c25bf348b538
	.quad	6480981068601479193             ## 0x59f111f1b605d019
	.quad	-7908458776815382629            ## 0x923f82a4af194f9b
	.quad	-6116909921290321640            ## 0xab1c5ed5da6d8118
	.quad	-2880145864133508542            ## 0xd807aa98a3030242
	.quad	1334009975649890238             ## 0x12835b0145706fbe
	.quad	2608012711638119052             ## 0x243185be4ee4b28c
	.quad	6128411473006802146             ## 0x550c7dc3d5ffb4e2
	.quad	8268148722764581231             ## 0x72be5d74f27b896f
	.quad	-9160688886553864527            ## 0x80deb1fe3b1696b1
	.quad	-7215885187991268811            ## 0x9bdc06a725c71235
	.quad	-4495734319001033068            ## 0xc19bf174cf692694
	.quad	-1973867731355612462            ## 0xe49b69c19ef14ad2
	.quad	-1171420211273849373            ## 0xefbe4786384f25e3
	.quad	1135362057144423861             ## 0xfc19dc68b8cd5b5
	.quad	2597628984639134821             ## 0x240ca1cc77ac9c65
	.quad	3308224258029322869             ## 0x2de92c6f592b0275
	.quad	5365058923640841347             ## 0x4a7484aa6ea6e483
	.quad	6679025012923562964             ## 0x5cb0a9dcbd41fbd4
	.quad	8573033837759648693             ## 0x76f988da831153b5
	.quad	-7476448914759557205            ## 0x983e5152ee66dfab
	.quad	-6327057829258317296            ## 0xa831c66d2db43210
	.quad	-5763719355590565569            ## 0xb00327c898fb213f
	.quad	-4658551843659510044            ## 0xbf597fc7beef0ee4
	.quad	-4116276920077217854            ## 0xc6e00bf33da88fc2
	.quad	-3051310485924567259            ## 0xd5a79147930aa725
	.quad	489312712824947311              ## 0x6ca6351e003826f
	.quad	1452737877330783856             ## 0x142929670a0e6e70
	.quad	2861767655752347644             ## 0x27b70a8546d22ffc
	.quad	3322285676063803686             ## 0x2e1b21385c26c926
	.quad	5560940570517711597             ## 0x4d2c6dfc5ac42aed
	.quad	5996557281743188959             ## 0x53380d139d95b3df
	.quad	7280758554555802590             ## 0x650a73548baf63de
	.quad	8532644243296465576             ## 0x766a0abb3c77b2a8
	.quad	-9096487096722542874            ## 0x81c2c92e47edaee6
	.quad	-7894198246740708037            ## 0x92722c851482353b
	.quad	-6719396339535248540            ## 0xa2bfe8a14cf10364
	.quad	-6333637450476146687            ## 0xa81a664bbc423001
	.quad	-4446306890439682159            ## 0xc24b8b70d0f89791
	.quad	-4076793802049405392            ## 0xc76c51a30654be30
	.quad	-3345356375505022440            ## 0xd192e819d6ef5218
	.quad	-2983346525034927856            ## 0xd69906245565a910
	.quad	-860691631967231958             ## 0xf40e35855771202a
	.quad	1182934255886127544             ## 0x106aa07032bbd1b8
	.quad	1847814050463011016             ## 0x19a4c116b8d2d0c8
	.quad	2177327727835720531             ## 0x1e376c085141ab53
	.quad	2830643537854262169             ## 0x2748774cdf8eeb99
	.quad	3796741975233480872             ## 0x34b0bcb5e19b48a8
	.quad	4115178125766777443             ## 0x391c0cb3c5c95a63
	.quad	5681478168544905931             ## 0x4ed8aa4ae3418acb
	.quad	6601373596472566643             ## 0x5b9cca4f7763e373
	.quad	7507060721942968483             ## 0x682e6ff3d6b2b8a3
	.quad	8399075790359081724             ## 0x748f82ee5defb2fc
	.quad	8693463985226723168             ## 0x78a5636f43172f60
	.quad	-8878714635349349518            ## 0x84c87814a1f0ab72
	.quad	-8302665154208450068            ## 0x8cc702081a6439ec
	.quad	-8016688836872298968            ## 0x90befffa23631e28
	.quad	-6606660893046293015            ## 0xa4506cebde82bde9
	.quad	-4685533653050689259            ## 0xbef9a3f7b2c67915
	.quad	-4147400797238176981            ## 0xc67178f2e372532b
	.quad	-3880063495543823972            ## 0xca273eceea26619c
	.quad	-3348786107499101689            ## 0xd186b8c721c0c207
	.quad	-1523767162380948706            ## 0xeada7dd6cde0eb1e
	.quad	-757361751448694408             ## 0xf57d4f7fee6ed178
	.quad	500013540394364858              ## 0x6f067aa72176fba
	.quad	748580250866718886              ## 0xa637dc5a2c898a6
	.quad	1242879168328830382             ## 0x113f9804bef90dae
	.quad	1977374033974150939             ## 0x1b710b35131c471b
	.quad	2944078676154940804             ## 0x28db77f523047d84
	.quad	3659926193048069267             ## 0x32caab7b40c72493
	.quad	4368137639120453308             ## 0x3c9ebe0a15c9bebc
	.quad	4836135668995329356             ## 0x431d67c49c100d4c
	.quad	5532061633213252278             ## 0x4cc5d4becb3e42b6
	.quad	6448918945643986474             ## 0x597f299cfc657e2a
	.quad	6902733635092675308             ## 0x5fcb6fab3ad6faec
	.quad	7801388544844847127             ## 0x6c44198c4a475817

.subsections_via_symbols
