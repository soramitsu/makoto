	.build_version macos, 14, 0	sdk_version 27, 2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_mk_fn110                       ## -- Begin function mk_fn110
	.p2align	4
_mk_fn110:                              ## @mk_fn110
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	movq	%rdi, %rax
	movq	%rsi, %xmm0
	notq	%rsi
	pshufd	$68, %xmm0, %xmm0               ## xmm0 = xmm0[0,1,0,1]
	movdqa	16(%rbp), %xmm2
	pand	%xmm0, %xmm2
	movq	%rsi, %xmm1
	pshufd	$68, %xmm1, %xmm1               ## xmm1 = xmm1[0,1,0,1]
	movdqa	112(%rbp), %xmm3
	pand	%xmm1, %xmm3
	por	%xmm2, %xmm3
	movdqu	%xmm3, (%rdi)
	movdqa	32(%rbp), %xmm2
	pand	%xmm0, %xmm2
	movdqa	128(%rbp), %xmm3
	pand	%xmm1, %xmm3
	por	%xmm2, %xmm3
	movdqu	%xmm3, 16(%rdi)
	movdqa	48(%rbp), %xmm2
	pand	%xmm0, %xmm2
	movdqa	144(%rbp), %xmm3
	pand	%xmm1, %xmm3
	por	%xmm2, %xmm3
	movdqu	%xmm3, 32(%rdi)
	movdqa	64(%rbp), %xmm2
	pand	%xmm0, %xmm2
	movdqa	160(%rbp), %xmm3
	pand	%xmm1, %xmm3
	por	%xmm2, %xmm3
	movdqu	%xmm3, 48(%rdi)
	movdqa	80(%rbp), %xmm2
	pand	%xmm0, %xmm2
	movdqa	176(%rbp), %xmm3
	pand	%xmm1, %xmm3
	por	%xmm2, %xmm3
	pand	96(%rbp), %xmm0
	pand	192(%rbp), %xmm1
	movdqu	%xmm3, 64(%rdi)
	por	%xmm0, %xmm1
	movdqu	%xmm1, 80(%rdi)
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_mk_fn113                       ## -- Begin function mk_fn113
	.p2align	4
_mk_fn113:                              ## @mk_fn113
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
	movq	%rdx, %r15
	movq	%rsi, %r14
	movq	%rdi, %rbx
	xorl	%esi, %esi
	cmpq	$1, %rdx
	sbbq	%rsi, %rsi
	xorl	%r13d, %r13d
	cmpq	$1, %rdx
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -160(%rbp)
	movups	l_constinit.203(%rip), %xmm1
	movaps	%xmm1, -208(%rbp)
	movups	l_constinit.203+16(%rip), %xmm2
	movaps	%xmm2, -192(%rbp)
	movups	%xmm0, (%rdi)
	movups	%xmm0, 16(%rdi)
	movups	%xmm1, 32(%rdi)
	movups	%xmm2, 48(%rdi)
	movups	%xmm0, 64(%rdi)
	movups	%xmm0, 80(%rdi)
	sete	%r13b
	movups	(%r14), %xmm0
	movups	16(%r14), %xmm1
	movups	32(%r14), %xmm2
	movups	48(%r14), %xmm3
	movups	%xmm0, (%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm3, 48(%rsp)
	movups	64(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	80(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	(%rdi), %xmm0
	movups	16(%rdi), %xmm1
	movups	32(%rdi), %xmm2
	movups	48(%rdi), %xmm3
	movups	%xmm0, 96(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm3, 144(%rsp)
	movups	64(%rdi), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	80(%rdi), %xmm0
	movups	%xmm0, 176(%rsp)
	leaq	-136(%rbp), %r12
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm0, (%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm3, 48(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	negq	%r13
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	176(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	160(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	96(%r14), %xmm0
	movups	112(%r14), %xmm1
	movups	128(%r14), %xmm2
	movups	144(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	movq	%r13, %rsi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$2, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	272(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	256(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	192(%r14), %xmm0
	movups	208(%r14), %xmm1
	movups	224(%r14), %xmm2
	movups	240(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$3, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	368(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	352(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	288(%r14), %xmm0
	movups	304(%r14), %xmm1
	movups	320(%r14), %xmm2
	movups	336(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$4, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	464(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	448(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	384(%r14), %xmm0
	movups	400(%r14), %xmm1
	movups	416(%r14), %xmm2
	movups	432(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$5, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	560(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	544(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	480(%r14), %xmm0
	movups	496(%r14), %xmm1
	movups	512(%r14), %xmm2
	movups	528(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$6, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	656(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	640(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	576(%r14), %xmm0
	movups	592(%r14), %xmm1
	movups	608(%r14), %xmm2
	movups	624(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$7, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	752(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	736(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	672(%r14), %xmm0
	movups	688(%r14), %xmm1
	movups	704(%r14), %xmm2
	movups	720(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$8, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	848(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	832(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	768(%r14), %xmm0
	movups	784(%r14), %xmm1
	movups	800(%r14), %xmm2
	movups	816(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$9, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	944(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	928(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	864(%r14), %xmm0
	movups	880(%r14), %xmm1
	movups	896(%r14), %xmm2
	movups	912(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$10, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	1040(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	1024(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	960(%r14), %xmm0
	movups	976(%r14), %xmm1
	movups	992(%r14), %xmm2
	movups	1008(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$11, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	1136(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	1120(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	1056(%r14), %xmm0
	movups	1072(%r14), %xmm1
	movups	1088(%r14), %xmm2
	movups	1104(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$12, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	1232(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	1216(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	1152(%r14), %xmm0
	movups	1168(%r14), %xmm1
	movups	1184(%r14), %xmm2
	movups	1200(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$13, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	1328(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	1312(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	1248(%r14), %xmm0
	movups	1264(%r14), %xmm1
	movups	1280(%r14), %xmm2
	movups	1296(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$14, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	1424(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	1408(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	1344(%r14), %xmm0
	movups	1360(%r14), %xmm1
	movups	1376(%r14), %xmm2
	movups	1392(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	xorl	%esi, %esi
	cmpq	$15, %r15
	sete	%sil
	negq	%rsi
	movups	80(%rbx), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	1520(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	1504(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	1440(%r14), %xmm0
	movups	1456(%r14), %xmm1
	movups	1472(%r14), %xmm2
	movups	1488(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r12, %rdi
	callq	_mk_fn110
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	movq	%rbx, %rax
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
	.globl	_makoto_4p256_4p256_public_key_valid ## -- Begin function makoto_4p256_4p256_public_key_valid
	.p2align	4
_makoto_4p256_4p256_public_key_valid:   ## @makoto_4p256_4p256_public_key_valid
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	subq	$112, %rsp
	movups	(%rdi), %xmm0
	movaps	%xmm0, -16(%rbp)
	leaq	-16(%rbp), %rdi
	leaq	-112(%rbp), %rsi
	callq	_mk_fn117
	movzbl	%al, %eax
	addq	$112, %rsp
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_public_key_uncompressed ## -- Begin function makoto_4p256_4p256_public_key_uncompressed
	.p2align	4
_makoto_4p256_4p256_public_key_uncompressed: ## @makoto_4p256_4p256_public_key_uncompressed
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
	subq	$456, %rsp                      ## imm = 0x1C8
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %rbx
	movups	(%rdi), %xmm0
	movaps	%xmm0, -336(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -432(%rbp)
	movaps	%xmm0, -416(%rbp)
	movaps	%xmm0, -368(%rbp)
	movaps	%xmm0, -352(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -400(%rbp)
	movdqu	l_constinit.203+16(%rip), %xmm0
	movdqa	%xmm0, -384(%rbp)
	leaq	-336(%rbp), %rdi
	leaq	-432(%rbp), %rsi
	callq	_mk_fn117
	testb	%al, %al
	je	LBB3_1
## %bb.2:
	cmpq	$65, -328(%rbp)
	jne	LBB3_4
## %bb.3:
	movq	-336(%rbp), %rsi
	movdqu	(%rsi), %xmm0
	movzbl	16(%rsi), %eax
	movq	%rax, -272(%rbp)                ## 8-byte Spill
	movzbl	17(%rsi), %eax
	movq	%rax, -200(%rbp)                ## 8-byte Spill
	movzbl	18(%rsi), %eax
	movq	%rax, -208(%rbp)                ## 8-byte Spill
	movzbl	19(%rsi), %eax
	movq	%rax, -216(%rbp)                ## 8-byte Spill
	movzbl	20(%rsi), %eax
	movq	%rax, -224(%rbp)                ## 8-byte Spill
	movzbl	21(%rsi), %eax
	movl	%eax, -80(%rbp)                 ## 4-byte Spill
	movzbl	22(%rsi), %eax
	movl	%eax, -84(%rbp)                 ## 4-byte Spill
	movzbl	23(%rsi), %eax
	movl	%eax, -88(%rbp)                 ## 4-byte Spill
	movzbl	24(%rsi), %eax
	movq	%rax, -264(%rbp)                ## 8-byte Spill
	movzbl	25(%rsi), %eax
	movq	%rax, -232(%rbp)                ## 8-byte Spill
	movzbl	26(%rsi), %eax
	movq	%rax, -240(%rbp)                ## 8-byte Spill
	movzbl	27(%rsi), %eax
	movq	%rax, -248(%rbp)                ## 8-byte Spill
	movzbl	28(%rsi), %eax
	movq	%rax, -256(%rbp)                ## 8-byte Spill
	movzbl	29(%rsi), %eax
	movl	%eax, -92(%rbp)                 ## 4-byte Spill
	movzbl	30(%rsi), %eax
	movl	%eax, -96(%rbp)                 ## 4-byte Spill
	movzbl	31(%rsi), %eax
	movl	%eax, -100(%rbp)                ## 4-byte Spill
	movzbl	32(%rsi), %eax
	movq	%rax, -280(%rbp)                ## 8-byte Spill
	movzbl	33(%rsi), %r12d
	movzbl	34(%rsi), %r14d
	movzbl	35(%rsi), %eax
	movzbl	36(%rsi), %edx
	movzbl	37(%rsi), %r11d
	movzbl	38(%rsi), %r10d
	movzbl	39(%rsi), %r8d
	movzbl	40(%rsi), %edi
	movzbl	41(%rsi), %r13d
	movzbl	42(%rsi), %ecx
	movq	%rcx, -112(%rbp)                ## 8-byte Spill
	movzbl	43(%rsi), %ecx
	movq	%rcx, -120(%rbp)                ## 8-byte Spill
	movzbl	44(%rsi), %ecx
	movq	%rcx, -128(%rbp)                ## 8-byte Spill
	movzbl	45(%rsi), %ecx
	movl	%ecx, -44(%rbp)                 ## 4-byte Spill
	movzbl	46(%rsi), %ecx
	movl	%ecx, -48(%rbp)                 ## 4-byte Spill
	movzbl	47(%rsi), %ecx
	movl	%ecx, -52(%rbp)                 ## 4-byte Spill
	movzbl	48(%rsi), %r9d
	movzbl	49(%rsi), %ecx
	movq	%rcx, -136(%rbp)                ## 8-byte Spill
	movzbl	50(%rsi), %ecx
	movq	%rcx, -144(%rbp)                ## 8-byte Spill
	movzbl	51(%rsi), %ecx
	movq	%rcx, -152(%rbp)                ## 8-byte Spill
	movzbl	52(%rsi), %ecx
	movq	%rcx, -160(%rbp)                ## 8-byte Spill
	movzbl	53(%rsi), %ecx
	movl	%ecx, -56(%rbp)                 ## 4-byte Spill
	movzbl	54(%rsi), %ecx
	movl	%ecx, -60(%rbp)                 ## 4-byte Spill
	movzbl	55(%rsi), %ecx
	movl	%ecx, -64(%rbp)                 ## 4-byte Spill
	movzbl	56(%rsi), %ecx
	movzbl	57(%rsi), %r15d
	movq	%r15, -168(%rbp)                ## 8-byte Spill
	movzbl	58(%rsi), %r15d
	movq	%r15, -176(%rbp)                ## 8-byte Spill
	movzbl	59(%rsi), %r15d
	movq	%r15, -184(%rbp)                ## 8-byte Spill
	movzbl	60(%rsi), %r15d
	movq	%r15, -192(%rbp)                ## 8-byte Spill
	movzbl	61(%rsi), %r15d
	movl	%r15d, -68(%rbp)                ## 4-byte Spill
	movzbl	62(%rsi), %r15d
	movl	%r15d, -72(%rbp)                ## 4-byte Spill
	movzbl	63(%rsi), %r15d
	movl	%r15d, -76(%rbp)                ## 4-byte Spill
	movzbl	64(%rsi), %esi
	jmp	LBB3_5
LBB3_1:
	xorl	%eax, %eax
	jmp	LBB3_6
LBB3_4:
	leaq	-400(%rbp), %r15
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movaps	-432(%rbp), %xmm0
	movaps	-416(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-312(%rbp), %rdi
	callq	_mk_fn92
	movq	-312(%rbp), %r12
	movq	-304(%rbp), %rax
	movq	-296(%rbp), %r13
	movq	-288(%rbp), %r14
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	(%r15), %xmm0
	movups	16(%r15), %xmm1
	movq	%rax, %r15
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-312(%rbp), %rdi
	callq	_mk_fn92
	movl	%r12d, %eax
	shrl	$8, %eax
	movl	%eax, -100(%rbp)                ## 4-byte Spill
	movl	%r12d, %eax
	shrl	$16, %eax
	movl	%eax, -96(%rbp)                 ## 4-byte Spill
	movl	%r12d, %eax
	shrl	$24, %eax
	movl	%eax, -92(%rbp)                 ## 4-byte Spill
	movq	%r12, %rax
	shrq	$32, %rax
	movq	%rax, -256(%rbp)                ## 8-byte Spill
	movq	%r12, %rax
	shrq	$40, %rax
	movq	%rax, -248(%rbp)                ## 8-byte Spill
	movq	%r12, %rax
	shrq	$48, %rax
	movq	%rax, -240(%rbp)                ## 8-byte Spill
	movq	%r12, -280(%rbp)                ## 8-byte Spill
	shrq	$56, %r12
	movq	%r12, -232(%rbp)                ## 8-byte Spill
	movl	%r15d, %eax
	shrl	$8, %eax
	movl	%eax, -88(%rbp)                 ## 4-byte Spill
	movl	%r15d, %eax
	shrl	$16, %eax
	movl	%eax, -84(%rbp)                 ## 4-byte Spill
	movl	%r15d, %eax
	shrl	$24, %eax
	movl	%eax, -80(%rbp)                 ## 4-byte Spill
	movq	%r15, %rax
	shrq	$32, %rax
	movq	%rax, -224(%rbp)                ## 8-byte Spill
	movl	$4, %eax
	movd	%eax, %xmm0
	movq	%r14, %rax
	shrq	$56, %rax
	pinsrb	$1, %eax, %xmm0
	movq	%r14, %rax
	shrq	$48, %rax
	pinsrb	$2, %eax, %xmm0
	movq	%r14, %rax
	shrq	$40, %rax
	pinsrb	$3, %eax, %xmm0
	movq	%r14, %rax
	shrq	$32, %rax
	pinsrb	$4, %eax, %xmm0
	movl	%r14d, %eax
	shrl	$24, %eax
	pinsrb	$5, %eax, %xmm0
	movl	%r14d, %eax
	shrl	$16, %eax
	pinsrb	$6, %eax, %xmm0
	movl	%r14d, %eax
	shrl	$8, %eax
	pinsrb	$7, %eax, %xmm0
	movq	%r15, %rax
	shrq	$40, %rax
	movq	%rax, -216(%rbp)                ## 8-byte Spill
	pinsrb	$8, %r14d, %xmm0
	movq	%r13, %rax
	shrq	$56, %rax
	pinsrb	$9, %eax, %xmm0
	movq	%r13, %rax
	shrq	$48, %rax
	pinsrb	$10, %eax, %xmm0
	movq	%r13, %rax
	shrq	$40, %rax
	pinsrb	$11, %eax, %xmm0
	movq	%r13, %rax
	shrq	$32, %rax
	pinsrb	$12, %eax, %xmm0
	movl	%r13d, %eax
	shrl	$24, %eax
	pinsrb	$13, %eax, %xmm0
	movl	%r13d, %eax
	shrl	$16, %eax
	pinsrb	$14, %eax, %xmm0
	movq	%r13, %rax
	movq	%r13, -272(%rbp)                ## 8-byte Spill
	shrl	$8, %eax
	pinsrb	$15, %eax, %xmm0
	movq	%r15, %rax
	shrq	$48, %rax
	movq	%rax, -208(%rbp)                ## 8-byte Spill
	movq	%r15, -264(%rbp)                ## 8-byte Spill
	shrq	$56, %r15
	movq	%r15, -200(%rbp)                ## 8-byte Spill
	movq	-312(%rbp), %rsi
	movl	%esi, %eax
	shrl	$8, %eax
	movl	%eax, -76(%rbp)                 ## 4-byte Spill
	movl	%esi, %eax
	shrl	$16, %eax
	movl	%eax, -72(%rbp)                 ## 4-byte Spill
	movl	%esi, %eax
	shrl	$24, %eax
	movl	%eax, -68(%rbp)                 ## 4-byte Spill
	movq	%rsi, %rax
	shrq	$32, %rax
	movq	%rax, -192(%rbp)                ## 8-byte Spill
	movq	%rsi, %rax
	shrq	$40, %rax
	movq	%rax, -184(%rbp)                ## 8-byte Spill
	movq	%rsi, %rax
	shrq	$48, %rax
	movq	%rax, -176(%rbp)                ## 8-byte Spill
	movq	%rsi, %rax
	shrq	$56, %rax
	movq	%rax, -168(%rbp)                ## 8-byte Spill
	movq	-304(%rbp), %rcx
	movl	%ecx, %eax
	shrl	$8, %eax
	movl	%eax, -64(%rbp)                 ## 4-byte Spill
	movl	%ecx, %eax
	shrl	$16, %eax
	movl	%eax, -60(%rbp)                 ## 4-byte Spill
	movl	%ecx, %eax
	shrl	$24, %eax
	movl	%eax, -56(%rbp)                 ## 4-byte Spill
	movq	%rcx, %rax
	shrq	$32, %rax
	movq	%rax, -160(%rbp)                ## 8-byte Spill
	movq	%rcx, %rax
	shrq	$40, %rax
	movq	%rax, -152(%rbp)                ## 8-byte Spill
	movq	%rcx, %rax
	shrq	$48, %rax
	movq	%rax, -144(%rbp)                ## 8-byte Spill
	movq	%rcx, %rax
	shrq	$56, %rax
	movq	%rax, -136(%rbp)                ## 8-byte Spill
	movq	-296(%rbp), %r9
	movl	%r9d, %eax
	shrl	$8, %eax
	movl	%eax, -52(%rbp)                 ## 4-byte Spill
	movl	%r9d, %eax
	shrl	$16, %eax
	movl	%eax, -48(%rbp)                 ## 4-byte Spill
	movl	%r9d, %eax
	shrl	$24, %eax
	movl	%eax, -44(%rbp)                 ## 4-byte Spill
	movq	%r9, %rax
	shrq	$32, %rax
	movq	%rax, -128(%rbp)                ## 8-byte Spill
	movq	%r9, %rax
	shrq	$40, %rax
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movq	%r9, %rax
	shrq	$48, %rax
	movq	%rax, -112(%rbp)                ## 8-byte Spill
	movq	%r9, %r13
	shrq	$56, %r13
	movq	-288(%rbp), %rdi
	movl	%edi, %r8d
	shrl	$8, %r8d
	movl	%edi, %r10d
	shrl	$16, %r10d
	movl	%edi, %r11d
	shrl	$24, %r11d
	movq	%rdi, %rdx
	shrq	$32, %rdx
	movq	%rdi, %rax
	shrq	$40, %rax
	movq	%rdi, %r14
	shrq	$48, %r14
	movq	%rdi, %r12
	shrq	$56, %r12
LBB3_5:
	movdqu	%xmm0, (%rbx)
	movq	-272(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 16(%rbx)
	movq	-200(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 17(%rbx)
	movq	-208(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 18(%rbx)
	movq	-216(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 19(%rbx)
	movq	-224(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 20(%rbx)
	movl	-80(%rbp), %r15d                ## 4-byte Reload
	movb	%r15b, 21(%rbx)
	movl	-84(%rbp), %r15d                ## 4-byte Reload
	movb	%r15b, 22(%rbx)
	movl	-88(%rbp), %r15d                ## 4-byte Reload
	movb	%r15b, 23(%rbx)
	movq	-264(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 24(%rbx)
	movq	-232(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 25(%rbx)
	movq	-240(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 26(%rbx)
	movq	-248(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 27(%rbx)
	movq	-256(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 28(%rbx)
	movl	-92(%rbp), %r15d                ## 4-byte Reload
	movb	%r15b, 29(%rbx)
	movl	-96(%rbp), %r15d                ## 4-byte Reload
	movb	%r15b, 30(%rbx)
	movl	-100(%rbp), %r15d               ## 4-byte Reload
	movb	%r15b, 31(%rbx)
	movq	-280(%rbp), %r15                ## 8-byte Reload
	movb	%r15b, 32(%rbx)
	movb	%r12b, 33(%rbx)
	movb	%r14b, 34(%rbx)
	movb	%al, 35(%rbx)
	movb	%dl, 36(%rbx)
	movb	%r11b, 37(%rbx)
	movb	%r10b, 38(%rbx)
	movb	%r8b, 39(%rbx)
	movb	%dil, 40(%rbx)
	movb	%r13b, 41(%rbx)
	movq	-112(%rbp), %rax                ## 8-byte Reload
	movb	%al, 42(%rbx)
	movq	-120(%rbp), %rax                ## 8-byte Reload
	movb	%al, 43(%rbx)
	movq	-128(%rbp), %rax                ## 8-byte Reload
	movb	%al, 44(%rbx)
	movl	-44(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 45(%rbx)
	movl	-48(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 46(%rbx)
	movl	-52(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 47(%rbx)
	movb	%r9b, 48(%rbx)
	movq	-136(%rbp), %rax                ## 8-byte Reload
	movb	%al, 49(%rbx)
	movq	-144(%rbp), %rax                ## 8-byte Reload
	movb	%al, 50(%rbx)
	movq	-152(%rbp), %rax                ## 8-byte Reload
	movb	%al, 51(%rbx)
	movq	-160(%rbp), %rax                ## 8-byte Reload
	movb	%al, 52(%rbx)
	movl	-56(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 53(%rbx)
	movl	-60(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 54(%rbx)
	movl	-64(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 55(%rbx)
	movb	%cl, 56(%rbx)
	movq	-168(%rbp), %rax                ## 8-byte Reload
	movb	%al, 57(%rbx)
	movq	-176(%rbp), %rax                ## 8-byte Reload
	movb	%al, 58(%rbx)
	movq	-184(%rbp), %rax                ## 8-byte Reload
	movb	%al, 59(%rbx)
	movq	-192(%rbp), %rax                ## 8-byte Reload
	movb	%al, 60(%rbx)
	movl	-68(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 61(%rbx)
	movl	-72(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 62(%rbx)
	movl	-76(%rbp), %eax                 ## 4-byte Reload
	movb	%al, 63(%rbx)
	movb	%sil, 64(%rbx)
	movb	$1, %al
LBB3_6:
	movzbl	%al, %eax
	addq	$456, %rsp                      ## imm = 0x1C8
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_public_key_compressed ## -- Begin function makoto_4p256_4p256_public_key_compressed
	.p2align	4
_makoto_4p256_4p256_public_key_compressed: ## @makoto_4p256_4p256_public_key_compressed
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
	movq	%rsi, %rbx
	movups	(%rdi), %xmm0
	movaps	%xmm0, -96(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -192(%rbp)
	movaps	%xmm0, -176(%rbp)
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -160(%rbp)
	movups	l_constinit.203+16(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	leaq	-96(%rbp), %rdi
	leaq	-192(%rbp), %rsi
	callq	_mk_fn117
	testb	%al, %al
	je	LBB4_1
## %bb.2:
	leaq	-160(%rbp), %r14
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movaps	-192(%rbp), %xmm0
	movaps	-176(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-80(%rbp), %rdi
	callq	_mk_fn92
	movq	-80(%rbp), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movq	-72(%rbp), %r12
	movq	-64(%rbp), %r13
	movq	-56(%rbp), %r15
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	(%r14), %xmm0
	movups	16(%r14), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-80(%rbp), %rdi
	callq	_mk_fn92
	movzbl	-80(%rbp), %eax
	andb	$1, %al
	orb	$2, %al
	movb	%al, (%rbx)
	movq	%r15, %rcx
	movq	%r15, %rax
	shrq	$56, %rax
	movb	%al, 1(%rbx)
	movq	%r15, %rax
	shrq	$48, %rax
	movb	%al, 2(%rbx)
	movq	%r15, %rax
	shrq	$40, %rax
	movb	%al, 3(%rbx)
	movq	%r15, %rax
	shrq	$32, %rax
	movb	%al, 4(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 5(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 6(%rbx)
	movb	%ch, 7(%rbx)
	movb	%cl, 8(%rbx)
	movq	%r13, %rcx
	movq	%r13, %rax
	shrq	$56, %rax
	movb	%al, 9(%rbx)
	movq	%r13, %rax
	shrq	$48, %rax
	movb	%al, 10(%rbx)
	movq	%r13, %rax
	shrq	$40, %rax
	movb	%al, 11(%rbx)
	movq	%r13, %rax
	shrq	$32, %rax
	movb	%al, 12(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 13(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 14(%rbx)
	movb	%ch, 15(%rbx)
	movb	%cl, 16(%rbx)
	movq	%r12, %rcx
	movq	%r12, %rax
	shrq	$56, %rax
	movb	%al, 17(%rbx)
	movq	%r12, %rax
	shrq	$48, %rax
	movb	%al, 18(%rbx)
	movq	%r12, %rax
	shrq	$40, %rax
	movb	%al, 19(%rbx)
	movq	%r12, %rax
	shrq	$32, %rax
	movb	%al, 20(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 21(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 22(%rbx)
	movb	%ch, 23(%rbx)
	movb	%cl, 24(%rbx)
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	movq	%rcx, %rax
	shrq	$56, %rax
	movb	%al, 25(%rbx)
	movq	%rcx, %rax
	shrq	$48, %rax
	movb	%al, 26(%rbx)
	movq	%rcx, %rax
	shrq	$40, %rax
	movb	%al, 27(%rbx)
	movq	%rcx, %rax
	shrq	$32, %rax
	movb	%al, 28(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 29(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 30(%rbx)
	movb	%ch, 31(%rbx)
	movb	%cl, 32(%rbx)
	movb	$1, %al
	jmp	LBB4_3
LBB4_1:
	xorl	%eax, %eax
LBB4_3:
	movzbl	%al, %eax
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
	.globl	_makoto_4p256_4p256_public_key_from_coordinates ## -- Begin function makoto_4p256_4p256_public_key_from_coordinates
	.p2align	4
_makoto_4p256_4p256_public_key_from_coordinates: ## @makoto_4p256_4p256_public_key_from_coordinates
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$184, %rsp
	.cfi_offset %rbx, -24
	movq	%rdx, %rbx
	movups	(%rdi), %xmm0
	movups	%xmm0, -88(%rbp)
	movups	16(%rdi), %xmm0
	movups	%xmm0, -72(%rbp)
	movups	(%rsi), %xmm0
	movups	%xmm0, -56(%rbp)
	movups	16(%rsi), %xmm0
	movups	%xmm0, -40(%rbp)
	movb	$4, -89(%rbp)
	leaq	-89(%rbp), %rax
	movq	%rax, -24(%rbp)
	movq	$65, -16(%rbp)
	leaq	-24(%rbp), %rdi
	leaq	-192(%rbp), %rsi
	callq	_mk_fn117
	testb	%al, %al
	je	LBB5_1
## %bb.2:
	movzbl	-25(%rbp), %eax
	movb	%al, 64(%rbx)
	movups	-89(%rbp), %xmm0
	movups	-73(%rbp), %xmm1
	movups	-57(%rbp), %xmm2
	movups	-41(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	movb	$1, %al
	jmp	LBB5_3
LBB5_1:
	xorl	%eax, %eax
LBB5_3:
	movzbl	%al, %eax
	addq	$184, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_secret_key_valid ## -- Begin function makoto_4p256_4p256_secret_key_valid
	.p2align	4
_makoto_4p256_4p256_secret_key_valid:   ## @makoto_4p256_4p256_secret_key_valid
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	subq	$32, %rsp
	leaq	-32(%rbp), %rsi
	callq	_mk_fn120
	movzbl	%al, %eax
	addq	$32, %rsp
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_public_key_from_secret ## -- Begin function makoto_4p256_4p256_public_key_from_secret
	.p2align	4
_makoto_4p256_4p256_public_key_from_secret: ## @makoto_4p256_4p256_public_key_from_secret
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$3368, %rsp                     ## imm = 0xD28
	.cfi_offset %rbx, -24
	movq	%rsi, %rbx
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -48(%rbp)
	movaps	%xmm0, -32(%rbp)
	leaq	-48(%rbp), %rsi
	callq	_mk_fn120
	testb	%al, %al
	je	LBB7_1
## %bb.2:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -1632(%rbp)
	movaps	%xmm0, -1648(%rbp)
	movaps	%xmm0, -1584(%rbp)
	movaps	%xmm0, -1568(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -1616(%rbp)
	movups	l_constinit.203+16(%rip), %xmm1
	movaps	%xmm1, -1600(%rbp)
	movups	l_constinit.159(%rip), %xmm2
	movaps	%xmm2, -1552(%rbp)
	movups	l_constinit.159+16(%rip), %xmm2
	movaps	%xmm2, -1536(%rbp)
	movups	l_constinit.160(%rip), %xmm2
	movaps	%xmm2, -1520(%rbp)
	movups	l_constinit.160+16(%rip), %xmm2
	movaps	%xmm2, -1504(%rbp)
	movaps	%xmm1, -1472(%rbp)
	movaps	%xmm0, -1488(%rbp)
	movups	l_constinit.162+16(%rip), %xmm2
	movaps	%xmm2, -1440(%rbp)
	movups	l_constinit.162(%rip), %xmm2
	movaps	%xmm2, -1456(%rbp)
	movups	l_constinit.163+16(%rip), %xmm2
	movaps	%xmm2, -1408(%rbp)
	movups	l_constinit.163(%rip), %xmm2
	movaps	%xmm2, -1424(%rbp)
	movaps	%xmm1, -1376(%rbp)
	movaps	%xmm0, -1392(%rbp)
	movups	l_constinit.165+16(%rip), %xmm2
	movaps	%xmm2, -1344(%rbp)
	movups	l_constinit.165(%rip), %xmm2
	movaps	%xmm2, -1360(%rbp)
	movups	l_constinit.166+16(%rip), %xmm2
	movaps	%xmm2, -1312(%rbp)
	movups	l_constinit.166(%rip), %xmm2
	movaps	%xmm2, -1328(%rbp)
	movaps	%xmm1, -1280(%rbp)
	movaps	%xmm0, -1296(%rbp)
	movups	l_constinit.168+16(%rip), %xmm2
	movaps	%xmm2, -1248(%rbp)
	movups	l_constinit.168(%rip), %xmm2
	movaps	%xmm2, -1264(%rbp)
	movups	l_constinit.169+16(%rip), %xmm2
	movaps	%xmm2, -1216(%rbp)
	movups	l_constinit.169(%rip), %xmm2
	movaps	%xmm2, -1232(%rbp)
	movaps	%xmm1, -1184(%rbp)
	movaps	%xmm0, -1200(%rbp)
	movups	l_constinit.171+16(%rip), %xmm2
	movaps	%xmm2, -1152(%rbp)
	movups	l_constinit.171(%rip), %xmm2
	movaps	%xmm2, -1168(%rbp)
	movups	l_constinit.172+16(%rip), %xmm2
	movaps	%xmm2, -1120(%rbp)
	movups	l_constinit.172(%rip), %xmm2
	movaps	%xmm2, -1136(%rbp)
	movaps	%xmm1, -1088(%rbp)
	movaps	%xmm0, -1104(%rbp)
	movups	l_constinit.174+16(%rip), %xmm2
	movaps	%xmm2, -1056(%rbp)
	movups	l_constinit.174(%rip), %xmm2
	movaps	%xmm2, -1072(%rbp)
	movups	l_constinit.175+16(%rip), %xmm2
	movaps	%xmm2, -1024(%rbp)
	movups	l_constinit.175(%rip), %xmm2
	movaps	%xmm2, -1040(%rbp)
	movaps	%xmm1, -992(%rbp)
	movaps	%xmm0, -1008(%rbp)
	movups	l_constinit.177+16(%rip), %xmm2
	movaps	%xmm2, -960(%rbp)
	movups	l_constinit.177(%rip), %xmm2
	movaps	%xmm2, -976(%rbp)
	movups	l_constinit.178+16(%rip), %xmm2
	movaps	%xmm2, -928(%rbp)
	movups	l_constinit.178(%rip), %xmm2
	movaps	%xmm2, -944(%rbp)
	movaps	%xmm1, -896(%rbp)
	movaps	%xmm0, -912(%rbp)
	movups	l_constinit.180+16(%rip), %xmm2
	movaps	%xmm2, -864(%rbp)
	movups	l_constinit.180(%rip), %xmm2
	movaps	%xmm2, -880(%rbp)
	movups	l_constinit.181+16(%rip), %xmm2
	movaps	%xmm2, -832(%rbp)
	movups	l_constinit.181(%rip), %xmm2
	movaps	%xmm2, -848(%rbp)
	movaps	%xmm1, -800(%rbp)
	movaps	%xmm0, -816(%rbp)
	movups	l_constinit.183+16(%rip), %xmm2
	movaps	%xmm2, -768(%rbp)
	movups	l_constinit.183(%rip), %xmm2
	movaps	%xmm2, -784(%rbp)
	movups	l_constinit.184+16(%rip), %xmm2
	movaps	%xmm2, -736(%rbp)
	movups	l_constinit.184(%rip), %xmm2
	movaps	%xmm2, -752(%rbp)
	movaps	%xmm1, -704(%rbp)
	movaps	%xmm0, -720(%rbp)
	movups	l_constinit.186+16(%rip), %xmm2
	movaps	%xmm2, -672(%rbp)
	movups	l_constinit.186(%rip), %xmm2
	movaps	%xmm2, -688(%rbp)
	movups	l_constinit.187+16(%rip), %xmm2
	movaps	%xmm2, -640(%rbp)
	movups	l_constinit.187(%rip), %xmm2
	movaps	%xmm2, -656(%rbp)
	movaps	%xmm1, -608(%rbp)
	movaps	%xmm0, -624(%rbp)
	movups	l_constinit.189+16(%rip), %xmm2
	movaps	%xmm2, -576(%rbp)
	movups	l_constinit.189(%rip), %xmm2
	movaps	%xmm2, -592(%rbp)
	movups	l_constinit.190+16(%rip), %xmm2
	movaps	%xmm2, -544(%rbp)
	movups	l_constinit.190(%rip), %xmm2
	movaps	%xmm2, -560(%rbp)
	movaps	%xmm1, -512(%rbp)
	movaps	%xmm0, -528(%rbp)
	movups	l_constinit.192+16(%rip), %xmm2
	movaps	%xmm2, -480(%rbp)
	movups	l_constinit.192(%rip), %xmm2
	movaps	%xmm2, -496(%rbp)
	movups	l_constinit.193+16(%rip), %xmm2
	movaps	%xmm2, -448(%rbp)
	movups	l_constinit.193(%rip), %xmm2
	movaps	%xmm2, -464(%rbp)
	movaps	%xmm1, -416(%rbp)
	movaps	%xmm0, -432(%rbp)
	movups	l_constinit.195+16(%rip), %xmm2
	movaps	%xmm2, -384(%rbp)
	movups	l_constinit.195(%rip), %xmm2
	movaps	%xmm2, -400(%rbp)
	movups	l_constinit.196+16(%rip), %xmm2
	movaps	%xmm2, -352(%rbp)
	movups	l_constinit.196(%rip), %xmm2
	movaps	%xmm2, -368(%rbp)
	movaps	%xmm1, -320(%rbp)
	movaps	%xmm0, -336(%rbp)
	movups	l_constinit.198+16(%rip), %xmm2
	movaps	%xmm2, -288(%rbp)
	movups	l_constinit.198(%rip), %xmm2
	movaps	%xmm2, -304(%rbp)
	movups	l_constinit.199+16(%rip), %xmm2
	movaps	%xmm2, -256(%rbp)
	movups	l_constinit.199(%rip), %xmm2
	movaps	%xmm2, -272(%rbp)
	movaps	%xmm1, -224(%rbp)
	movaps	%xmm0, -240(%rbp)
	movups	l_constinit.201+16(%rip), %xmm2
	movaps	%xmm2, -192(%rbp)
	movups	l_constinit.201(%rip), %xmm2
	movaps	%xmm2, -208(%rbp)
	movups	l_constinit.202+16(%rip), %xmm2
	movaps	%xmm2, -160(%rbp)
	movups	l_constinit.202(%rip), %xmm2
	movaps	%xmm2, -176(%rbp)
	movaps	%xmm1, -128(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	-1568(%rbp), %xmm0
	movaps	%xmm0, -3200(%rbp)
	movaps	-1584(%rbp), %xmm0
	movaps	%xmm0, -3216(%rbp)
	movaps	-1648(%rbp), %xmm0
	movaps	-1632(%rbp), %xmm1
	movaps	-1616(%rbp), %xmm2
	movaps	-1600(%rbp), %xmm3
	movaps	%xmm3, -3232(%rbp)
	movaps	%xmm2, -3248(%rbp)
	movaps	%xmm1, -3264(%rbp)
	movaps	%xmm0, -3280(%rbp)
	movaps	-1472(%rbp), %xmm0
	movaps	%xmm0, -3104(%rbp)
	movaps	-1488(%rbp), %xmm0
	movaps	%xmm0, -3120(%rbp)
	movaps	-1552(%rbp), %xmm0
	movaps	-1536(%rbp), %xmm1
	movaps	-1520(%rbp), %xmm2
	movaps	-1504(%rbp), %xmm3
	movaps	%xmm3, -3136(%rbp)
	movaps	%xmm2, -3152(%rbp)
	movaps	%xmm1, -3168(%rbp)
	movaps	%xmm0, -3184(%rbp)
	movaps	-1376(%rbp), %xmm0
	movaps	%xmm0, -3008(%rbp)
	movaps	-1392(%rbp), %xmm0
	movaps	%xmm0, -3024(%rbp)
	movaps	-1456(%rbp), %xmm0
	movaps	-1440(%rbp), %xmm1
	movaps	-1424(%rbp), %xmm2
	movaps	-1408(%rbp), %xmm3
	movaps	%xmm3, -3040(%rbp)
	movaps	%xmm2, -3056(%rbp)
	movaps	%xmm1, -3072(%rbp)
	movaps	%xmm0, -3088(%rbp)
	movaps	-1280(%rbp), %xmm0
	movaps	%xmm0, -2912(%rbp)
	movaps	-1296(%rbp), %xmm0
	movaps	%xmm0, -2928(%rbp)
	movaps	-1360(%rbp), %xmm0
	movaps	-1344(%rbp), %xmm1
	movaps	-1328(%rbp), %xmm2
	movaps	-1312(%rbp), %xmm3
	movaps	%xmm3, -2944(%rbp)
	movaps	%xmm2, -2960(%rbp)
	movaps	%xmm1, -2976(%rbp)
	movaps	%xmm0, -2992(%rbp)
	movaps	-1184(%rbp), %xmm0
	movaps	%xmm0, -2816(%rbp)
	movaps	-1200(%rbp), %xmm0
	movaps	%xmm0, -2832(%rbp)
	movaps	-1264(%rbp), %xmm0
	movaps	-1248(%rbp), %xmm1
	movaps	-1232(%rbp), %xmm2
	movaps	-1216(%rbp), %xmm3
	movaps	%xmm3, -2848(%rbp)
	movaps	%xmm2, -2864(%rbp)
	movaps	%xmm1, -2880(%rbp)
	movaps	%xmm0, -2896(%rbp)
	movaps	-1088(%rbp), %xmm0
	movaps	%xmm0, -2720(%rbp)
	movaps	-1104(%rbp), %xmm0
	movaps	%xmm0, -2736(%rbp)
	movaps	-1168(%rbp), %xmm0
	movaps	-1152(%rbp), %xmm1
	movaps	-1136(%rbp), %xmm2
	movaps	-1120(%rbp), %xmm3
	movaps	%xmm3, -2752(%rbp)
	movaps	%xmm2, -2768(%rbp)
	movaps	%xmm1, -2784(%rbp)
	movaps	%xmm0, -2800(%rbp)
	movaps	-992(%rbp), %xmm0
	movaps	%xmm0, -2624(%rbp)
	movaps	-1008(%rbp), %xmm0
	movaps	%xmm0, -2640(%rbp)
	movaps	-1072(%rbp), %xmm0
	movaps	-1056(%rbp), %xmm1
	movaps	-1040(%rbp), %xmm2
	movaps	-1024(%rbp), %xmm3
	movaps	%xmm3, -2656(%rbp)
	movaps	%xmm2, -2672(%rbp)
	movaps	%xmm1, -2688(%rbp)
	movaps	%xmm0, -2704(%rbp)
	movaps	-896(%rbp), %xmm0
	movaps	%xmm0, -2528(%rbp)
	movaps	-912(%rbp), %xmm0
	movaps	%xmm0, -2544(%rbp)
	movaps	-976(%rbp), %xmm0
	movaps	-960(%rbp), %xmm1
	movaps	-944(%rbp), %xmm2
	movaps	-928(%rbp), %xmm3
	movaps	%xmm3, -2560(%rbp)
	movaps	%xmm2, -2576(%rbp)
	movaps	%xmm1, -2592(%rbp)
	movaps	%xmm0, -2608(%rbp)
	movaps	-800(%rbp), %xmm0
	movaps	%xmm0, -2432(%rbp)
	movaps	-816(%rbp), %xmm0
	movaps	%xmm0, -2448(%rbp)
	movaps	-880(%rbp), %xmm0
	movaps	-864(%rbp), %xmm1
	movaps	-848(%rbp), %xmm2
	movaps	-832(%rbp), %xmm3
	movaps	%xmm3, -2464(%rbp)
	movaps	%xmm2, -2480(%rbp)
	movaps	%xmm1, -2496(%rbp)
	movaps	%xmm0, -2512(%rbp)
	movaps	-704(%rbp), %xmm0
	movaps	%xmm0, -2336(%rbp)
	movaps	-720(%rbp), %xmm0
	movaps	%xmm0, -2352(%rbp)
	movaps	-784(%rbp), %xmm0
	movaps	-768(%rbp), %xmm1
	movaps	-752(%rbp), %xmm2
	movaps	-736(%rbp), %xmm3
	movaps	%xmm3, -2368(%rbp)
	movaps	%xmm2, -2384(%rbp)
	movaps	%xmm1, -2400(%rbp)
	movaps	%xmm0, -2416(%rbp)
	movaps	-608(%rbp), %xmm0
	movaps	%xmm0, -2240(%rbp)
	movaps	-624(%rbp), %xmm0
	movaps	%xmm0, -2256(%rbp)
	movaps	-688(%rbp), %xmm0
	movaps	-672(%rbp), %xmm1
	movaps	-656(%rbp), %xmm2
	movaps	-640(%rbp), %xmm3
	movaps	%xmm3, -2272(%rbp)
	movaps	%xmm2, -2288(%rbp)
	movaps	%xmm1, -2304(%rbp)
	movaps	%xmm0, -2320(%rbp)
	movaps	-512(%rbp), %xmm0
	movaps	%xmm0, -2144(%rbp)
	movaps	-528(%rbp), %xmm0
	movaps	%xmm0, -2160(%rbp)
	movaps	-592(%rbp), %xmm0
	movaps	-576(%rbp), %xmm1
	movaps	-560(%rbp), %xmm2
	movaps	-544(%rbp), %xmm3
	movaps	%xmm3, -2176(%rbp)
	movaps	%xmm2, -2192(%rbp)
	movaps	%xmm1, -2208(%rbp)
	movaps	%xmm0, -2224(%rbp)
	movaps	-416(%rbp), %xmm0
	movaps	%xmm0, -2048(%rbp)
	movaps	-432(%rbp), %xmm0
	movaps	%xmm0, -2064(%rbp)
	movaps	-496(%rbp), %xmm0
	movaps	-480(%rbp), %xmm1
	movaps	-464(%rbp), %xmm2
	movaps	-448(%rbp), %xmm3
	movaps	%xmm3, -2080(%rbp)
	movaps	%xmm2, -2096(%rbp)
	movaps	%xmm1, -2112(%rbp)
	movaps	%xmm0, -2128(%rbp)
	movaps	-320(%rbp), %xmm0
	movaps	%xmm0, -1952(%rbp)
	movaps	-336(%rbp), %xmm0
	movaps	%xmm0, -1968(%rbp)
	movaps	-400(%rbp), %xmm0
	movaps	-384(%rbp), %xmm1
	movaps	-368(%rbp), %xmm2
	movaps	-352(%rbp), %xmm3
	movaps	%xmm3, -1984(%rbp)
	movaps	%xmm2, -2000(%rbp)
	movaps	%xmm1, -2016(%rbp)
	movaps	%xmm0, -2032(%rbp)
	movaps	-224(%rbp), %xmm0
	movaps	%xmm0, -1856(%rbp)
	movaps	-240(%rbp), %xmm0
	movaps	%xmm0, -1872(%rbp)
	movaps	-304(%rbp), %xmm0
	movaps	-288(%rbp), %xmm1
	movaps	-272(%rbp), %xmm2
	movaps	-256(%rbp), %xmm3
	movaps	%xmm3, -1888(%rbp)
	movaps	%xmm2, -1904(%rbp)
	movaps	%xmm1, -1920(%rbp)
	movaps	%xmm0, -1936(%rbp)
	movaps	-128(%rbp), %xmm0
	movaps	%xmm0, -1760(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	%xmm0, -1776(%rbp)
	movaps	-208(%rbp), %xmm0
	movaps	-192(%rbp), %xmm1
	movaps	-176(%rbp), %xmm2
	movaps	-160(%rbp), %xmm3
	movaps	%xmm3, -1792(%rbp)
	movaps	%xmm2, -1808(%rbp)
	movaps	%xmm1, -1824(%rbp)
	movaps	%xmm0, -1840(%rbp)
	movaps	-48(%rbp), %xmm0
	movaps	-32(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-1744(%rbp), %rdi
	leaq	-3280(%rbp), %rsi
	callq	_mk_fn114
	movups	-1664(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-1680(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-1744(%rbp), %xmm0
	movups	-1728(%rbp), %xmm1
	movups	-1712(%rbp), %xmm2
	movups	-1696(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-112(%rbp), %rdi
	callq	_mk_fn116
	movq	-112(%rbp), %rdi
	movq	-104(%rbp), %r9
	movq	-88(%rbp), %rdx
	movq	%rdx, %rsi
	shrq	$56, %rsi
	movq	-96(%rbp), %rax
	movq	-80(%rbp), %r8
	movq	-72(%rbp), %r10
	movq	-64(%rbp), %r11
	movq	-56(%rbp), %rcx
	movb	$4, (%rbx)
	movb	%sil, 1(%rbx)
	movq	%rdx, %rsi
	shrq	$48, %rsi
	movb	%sil, 2(%rbx)
	movq	%rdx, %rsi
	shrq	$40, %rsi
	movb	%sil, 3(%rbx)
	movq	%rdx, %rsi
	shrq	$32, %rsi
	movb	%sil, 4(%rbx)
	movl	%edx, %esi
	shrl	$24, %esi
	movb	%sil, 5(%rbx)
	movl	%edx, %esi
	shrl	$16, %esi
	movb	%sil, 6(%rbx)
	movb	%dh, 7(%rbx)
	movb	%dl, 8(%rbx)
	movq	%rax, %rdx
	shrq	$56, %rdx
	movb	%dl, 9(%rbx)
	movq	%rax, %rdx
	shrq	$48, %rdx
	movb	%dl, 10(%rbx)
	movq	%rax, %rdx
	shrq	$40, %rdx
	movb	%dl, 11(%rbx)
	movq	%rax, %rdx
	shrq	$32, %rdx
	movb	%dl, 12(%rbx)
	movl	%eax, %edx
	shrl	$24, %edx
	movb	%dl, 13(%rbx)
	movl	%eax, %edx
	shrl	$16, %edx
	movb	%dl, 14(%rbx)
	movb	%ah, 15(%rbx)
	movb	%al, 16(%rbx)
	movq	%r9, %rdx
	movq	%r9, %rax
	shrq	$56, %rax
	movb	%al, 17(%rbx)
	movq	%r9, %rax
	shrq	$48, %rax
	movb	%al, 18(%rbx)
	movq	%r9, %rax
	shrq	$40, %rax
	movb	%al, 19(%rbx)
	movq	%r9, %rax
	shrq	$32, %rax
	movb	%al, 20(%rbx)
	movl	%edx, %eax
	shrl	$24, %eax
	movb	%al, 21(%rbx)
	movl	%edx, %eax
	shrl	$16, %eax
	movb	%al, 22(%rbx)
	movb	%dh, 23(%rbx)
	movb	%dl, 24(%rbx)
	movq	%rdi, %rdx
	movq	%rdi, %rax
	shrq	$56, %rax
	movb	%al, 25(%rbx)
	movq	%rdi, %rax
	shrq	$48, %rax
	movb	%al, 26(%rbx)
	movq	%rdi, %rax
	shrq	$40, %rax
	movb	%al, 27(%rbx)
	movq	%rdi, %rax
	shrq	$32, %rax
	movb	%al, 28(%rbx)
	movl	%edx, %eax
	shrl	$24, %eax
	movb	%al, 29(%rbx)
	movl	%edx, %eax
	shrl	$16, %eax
	movb	%al, 30(%rbx)
	movb	%dh, 31(%rbx)
	movb	%dl, 32(%rbx)
	movq	%rcx, %rax
	shrq	$56, %rax
	movb	%al, 33(%rbx)
	movq	%rcx, %rax
	shrq	$48, %rax
	movb	%al, 34(%rbx)
	movq	%rcx, %rax
	shrq	$40, %rax
	movb	%al, 35(%rbx)
	movq	%rcx, %rax
	shrq	$32, %rax
	movb	%al, 36(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 37(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 38(%rbx)
	movb	%ch, 39(%rbx)
	movb	%cl, 40(%rbx)
	movq	%r11, %rcx
	movq	%r11, %rax
	shrq	$56, %rax
	movb	%al, 41(%rbx)
	movq	%r11, %rax
	shrq	$48, %rax
	movb	%al, 42(%rbx)
	movq	%r11, %rax
	shrq	$40, %rax
	movb	%al, 43(%rbx)
	movq	%r11, %rax
	shrq	$32, %rax
	movb	%al, 44(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 45(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 46(%rbx)
	movb	%ch, 47(%rbx)
	movb	%cl, 48(%rbx)
	movq	%r10, %rcx
	movq	%r10, %rax
	shrq	$56, %rax
	movb	%al, 49(%rbx)
	movq	%r10, %rax
	shrq	$48, %rax
	movb	%al, 50(%rbx)
	movq	%r10, %rax
	shrq	$40, %rax
	movb	%al, 51(%rbx)
	movq	%r10, %rax
	shrq	$32, %rax
	movb	%al, 52(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 53(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 54(%rbx)
	movb	%ch, 55(%rbx)
	movb	%cl, 56(%rbx)
	movq	%r8, %rcx
	movq	%r8, %rax
	shrq	$56, %rax
	movb	%al, 57(%rbx)
	movq	%r8, %rax
	shrq	$48, %rax
	movb	%al, 58(%rbx)
	movq	%r8, %rax
	shrq	$40, %rax
	movb	%al, 59(%rbx)
	movq	%r8, %rax
	shrq	$32, %rax
	movb	%al, 60(%rbx)
	movl	%ecx, %eax
	shrl	$24, %eax
	movb	%al, 61(%rbx)
	movl	%ecx, %eax
	shrl	$16, %eax
	movb	%al, 62(%rbx)
	movb	%ch, 63(%rbx)
	movb	%cl, 64(%rbx)
	movb	$1, %al
	jmp	LBB7_3
LBB7_1:
	xorl	%eax, %eax
LBB7_3:
	movzbl	%al, %eax
	addq	$3368, %rsp                     ## imm = 0xD28
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed ## -- Begin function makoto_4p256_4p256_verify_prehashed
	.p2align	4
_makoto_4p256_4p256_verify_prehashed:   ## @makoto_4p256_4p256_verify_prehashed
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	subq	$16, %rsp
	movups	(%rdi), %xmm0
	movaps	%xmm0, -16(%rbp)
	leaq	-16(%rbp), %rdi
	xorl	%r8d, %r8d
	callq	_mk_fn121
	movzbl	%al, %eax
	addq	$16, %rsp
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed_low_s ## -- Begin function makoto_4p256_4p256_verify_prehashed_low_s
	.p2align	4
_makoto_4p256_4p256_verify_prehashed_low_s: ## @makoto_4p256_4p256_verify_prehashed_low_s
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	subq	$16, %rsp
	movups	(%rdi), %xmm0
	movaps	%xmm0, -16(%rbp)
	leaq	-16(%rbp), %rdi
	movl	$1, %r8d
	callq	_mk_fn121
	movzbl	%al, %eax
	addq	$16, %rsp
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed_raw ## -- Begin function makoto_4p256_4p256_verify_prehashed_raw
	.p2align	4
_makoto_4p256_4p256_verify_prehashed_raw: ## @makoto_4p256_4p256_verify_prehashed_raw
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	subq	$80, %rsp
	movups	(%rdi), %xmm0
	movaps	%xmm0, -16(%rbp)
	cmpq	$64, 8(%rdx)
	jne	LBB10_1
## %bb.2:
	movq	(%rdx), %rax
	movups	(%rax), %xmm0
	movaps	%xmm0, -80(%rbp)
	movups	16(%rax), %xmm0
	movaps	%xmm0, -64(%rbp)
	movups	32(%rax), %xmm0
	movaps	%xmm0, -48(%rbp)
	movups	48(%rax), %xmm0
	movaps	%xmm0, -32(%rbp)
	leaq	-16(%rbp), %rdi
	leaq	-80(%rbp), %rdx
	leaq	-48(%rbp), %rcx
	xorl	%r8d, %r8d
	callq	_mk_fn121
                                        ## kill: def $al killed $al def $eax
	movzbl	%al, %eax
	addq	$80, %rsp
	popq	%rbp
	retq
LBB10_1:
	xorl	%eax, %eax
	movzbl	%al, %eax
	addq	$80, %rsp
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_verify_prehashed_der ## -- Begin function makoto_4p256_4p256_verify_prehashed_der
	.p2align	4
_makoto_4p256_4p256_verify_prehashed_der: ## @makoto_4p256_4p256_verify_prehashed_der
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	subq	$152, %rsp
	.cfi_offset %rbx, -24
	movq	%rsi, %rbx
	movups	(%rdi), %xmm0
	movaps	%xmm0, -96(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	movaps	%xmm0, -48(%rbp)
	movaps	%xmm0, -32(%rbp)
	leaq	-80(%rbp), %rsi
	movq	%rdx, %rdi
	callq	_mk_fn76
	testb	%al, %al
	je	LBB11_1
## %bb.2:
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movaps	-48(%rbp), %xmm2
	movaps	-32(%rbp), %xmm3
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm1, -144(%rbp)
	movaps	%xmm2, -128(%rbp)
	movaps	%xmm3, -112(%rbp)
	leaq	-96(%rbp), %rdi
	leaq	-160(%rbp), %rdx
	leaq	-128(%rbp), %rcx
	movq	%rbx, %rsi
	xorl	%r8d, %r8d
	callq	_mk_fn121
                                        ## kill: def $al killed $al def $eax
	jmp	LBB11_3
LBB11_1:
	xorl	%eax, %eax
LBB11_3:
	movzbl	%al, %eax
	addq	$152, %rsp
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_der_to_raw  ## -- Begin function makoto_4p256_4p256_der_to_raw
	.p2align	4
_makoto_4p256_4p256_der_to_raw:         ## @makoto_4p256_4p256_der_to_raw
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn76                        ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn76
_mk_fn76:                               ## @mk_fn76
	.cfi_startproc
## %bb.0:
	movq	8(%rdi), %r8
	leaq	-8(%r8), %rax
	cmpq	$64, %rax
	ja	LBB13_9
## %bb.1:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	.cfi_offset %rbx, -24
	movq	(%rdi), %rdi
	cmpb	$48, (%rdi)
	jne	LBB13_10
## %bb.2:
	movzbl	1(%rdi), %eax
	addq	$2, %rax
	cmpq	%r8, %rax
	jne	LBB13_10
## %bb.3:
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	movaps	%xmm0, -48(%rbp)
	movaps	%xmm0, -32(%rbp)
	cmpb	$2, 2(%rdi)
	jne	LBB13_10
## %bb.4:
	movzbl	3(%rdi), %r9d
	leal	-1(%r9), %eax
	cmpb	$33, %al
	setae	%al
	leaq	-4(%r8), %rcx
	cmpq	%r9, %rcx
	setb	%cl
	orb	%al, %cl
	jne	LBB13_10
## %bb.5:
	movzbl	4(%rdi), %ecx
	testb	%cl, %cl
	js	LBB13_10
## %bb.6:
	cmpb	$2, %r9b
	setb	%al
	testb	%cl, %cl
	setne	%dl
	orb	%al, %dl
	je	LBB13_15
## %bb.7:
	cmpq	$33, %r9
	setne	%al
	sete	%dl
	testb	%cl, %cl
	setne	%cl
	testb	%cl, %dl
	je	LBB13_18
	jmp	LBB13_10
LBB13_9:
	xorl	%eax, %eax
	movzbl	%al, %eax
	retq
LBB13_15:
	cmpb	$0, 5(%rdi)
	jns	LBB13_10
## %bb.17:
	cmpl	$33, %r9d
	setne	%al
LBB13_18:
	movl	%eax, %ecx
	xorb	$1, %cl
	movzbl	%cl, %r10d
	subq	%r9, %r10
	jne	LBB13_32
LBB13_19:
	leaq	4(%r9), %rcx
	movq	%r8, %rax
	subq	%rcx, %rax
	jbe	LBB13_40
## %bb.20:
	cmpq	$3, %rax
	jb	LBB13_40
## %bb.21:
	cmpb	$2, (%rdi,%rcx)
	jne	LBB13_40
## %bb.22:
	movzbl	1(%rdi,%rcx), %r10d
	leal	-1(%r10), %ecx
	xorl	%r11d, %r11d
	cmpb	$32, %cl
	ja	LBB13_41
## %bb.23:
	addq	$-2, %rax
	cmpq	%r10, %rax
	jb	LBB13_41
## %bb.24:
	movzbl	6(%rdi,%r9), %eax
	testb	%al, %al
	js	LBB13_40
## %bb.25:
	cmpb	$2, %r10b
	jb	LBB13_45
## %bb.26:
	testb	%al, %al
	jne	LBB13_45
## %bb.27:
	leaq	7(%r9), %rax
	cmpq	%r8, %rax
	jb	LBB13_30
## %bb.28:
	jb	LBB13_30
## %bb.29:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB13_30:
	cmpb	$0, (%rdi,%rax)
	jns	LBB13_40
## %bb.48:
	cmpl	$33, %r10d
	setne	%cl
	jmp	LBB13_49
LBB13_32:
	movzbl	%al, %ecx
	xorq	$5, %rcx
	jmp	LBB13_35
LBB13_33:                               ##   in Loop: Header=BB13_35 Depth=1
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%r8
LBB13_34:                               ##   in Loop: Header=BB13_35 Depth=1
	movl	%r10d, %eax
	andl	$63, %eax
	xorq	$32, %rax
	movzbl	(%rdi,%rdx), %edx
	movb	%dl, -80(%rbp,%rax)
	incq	%rcx
	incq	%r10
	je	LBB13_19
LBB13_35:                               ## =>This Inner Loop Header: Depth=1
	movq	%rcx, %rdx
	cmpq	%r8, %rcx
	jb	LBB13_34
## %bb.36:                              ##   in Loop: Header=BB13_35 Depth=1
	movq	%rcx, %rax
	orq	%r8, %rax
	shrq	$32, %rax
	jne	LBB13_33
## %bb.37:                              ##   in Loop: Header=BB13_35 Depth=1
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%r8d
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB13_34
LBB13_45:
	cmpq	$33, %r10
	setne	%cl
	cmpl	$33, %r10d
	jne	LBB13_49
## %bb.46:
	testb	%al, %al
	je	LBB13_49
LBB13_40:
	xorl	%r11d, %r11d
LBB13_41:
	cmpq	%r8, %r11
	jne	LBB13_10
LBB13_42:
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movaps	-48(%rbp), %xmm2
	movaps	-32(%rbp), %xmm3
	movups	%xmm3, 48(%rsi)
	movups	%xmm2, 32(%rsi)
	movups	%xmm1, 16(%rsi)
	movups	%xmm0, (%rsi)
	movb	$1, %al
	popq	%rbx
	popq	%rbp
	movzbl	%al, %eax
	retq
LBB13_49:
	leaq	6(%r9), %r11
	xorb	$1, %cl
	movzbl	%cl, %eax
	movq	%rax, %rbx
	subq	%r10, %rbx
	jne	LBB13_51
LBB13_50:
	addq	%r10, %r11
	cmpq	%r8, %r11
	je	LBB13_42
LBB13_10:
	xorl	%eax, %eax
	popq	%rbx
	popq	%rbp
	movzbl	%al, %eax
	retq
LBB13_51:
	leaq	(%r9,%rax), %rcx
	addq	$6, %rcx
	jmp	LBB13_54
LBB13_52:                               ##   in Loop: Header=BB13_54 Depth=1
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%r8
LBB13_53:                               ##   in Loop: Header=BB13_54 Depth=1
	movl	%ebx, %eax
	andl	$63, %eax
	movzbl	(%rdi,%rdx), %edx
	movb	%dl, -80(%rbp,%rax)
	incq	%rcx
	incq	%rbx
	je	LBB13_50
LBB13_54:                               ## =>This Inner Loop Header: Depth=1
	movq	%rcx, %rdx
	cmpq	%r8, %rcx
	jb	LBB13_53
## %bb.55:                              ##   in Loop: Header=BB13_54 Depth=1
	movq	%rcx, %rax
	orq	%r8, %rax
	shrq	$32, %rax
	jne	LBB13_52
## %bb.56:                              ##   in Loop: Header=BB13_54 Depth=1
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%r8d
                                        ## kill: def $edx killed $edx def $rdx
	jmp	LBB13_53
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_raw_to_der  ## -- Begin function makoto_4p256_4p256_raw_to_der
	.p2align	4
_makoto_4p256_4p256_raw_to_der:         ## @makoto_4p256_4p256_raw_to_der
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
	subq	$72, %rsp
	.cfi_offset %rbx, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %rbx
	movq	%rdi, %r14
	xorps	%xmm0, %xmm0
	movups	%xmm0, -94(%rbp)
	movups	%xmm0, -78(%rbp)
	movups	%xmm0, -62(%rbp)
	movups	%xmm0, -46(%rbp)
	movl	$0, -30(%rbp)
	movw	$0, -26(%rbp)
	movb	$48, -96(%rbp)
	leaq	-96(%rbp), %r15
	movl	$2, %ecx
	xorl	%esi, %esi
	movq	%r15, %rdx
	callq	_mk_fn124
	movl	$32, %esi
	movq	%r14, %rdi
	movq	%r15, %rdx
	movq	%rax, %rcx
	callq	_mk_fn124
	leal	-2(%rax), %ecx
	movb	%cl, -95(%rbp)
	movups	-80(%rbp), %xmm0
	movups	-64(%rbp), %xmm1
	movups	-48(%rbp), %xmm2
	movups	%xmm0, 16(%rbx)
	movups	%xmm1, 32(%rbx)
	movups	%xmm2, 48(%rbx)
	movq	-32(%rbp), %rcx
	movq	%rcx, 64(%rbx)
	movzbl	-96(%rbp), %ecx
	movb	%cl, (%rbx)
	movzbl	-95(%rbp), %ecx
	movb	%cl, 1(%rbx)
	movq	-94(%rbp), %rcx
	movq	%rcx, 2(%rbx)
	movl	-86(%rbp), %ecx
	movl	%ecx, 10(%rbx)
	movzwl	-82(%rbp), %ecx
	movw	%cx, 14(%rbx)
	addq	$72, %rsp
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_sign_prehashed ## -- Begin function makoto_4p256_4p256_sign_prehashed
	.p2align	4
_makoto_4p256_4p256_sign_prehashed:     ## @makoto_4p256_4p256_sign_prehashed
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn125                       ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_rfc6979_nonce ## -- Begin function makoto_4p256_4p256_rfc6979_nonce
	.p2align	4
_makoto_4p256_4p256_rfc6979_nonce:      ## @makoto_4p256_4p256_rfc6979_nonce
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	popq	%rbp
	jmp	_mk_fn127                       ## TAILCALL
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_sign_prehashed_rfc6979 ## -- Begin function makoto_4p256_4p256_sign_prehashed_rfc6979
	.p2align	4
_makoto_4p256_4p256_sign_prehashed_rfc6979: ## @makoto_4p256_4p256_sign_prehashed_rfc6979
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
	subq	$40, %rsp
	.cfi_offset %rbx, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r15
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -64(%rbp)
	movaps	%xmm0, -48(%rbp)
	leaq	-64(%rbp), %rdx
	callq	_mk_fn127
	testb	%al, %al
	je	LBB17_1
## %bb.2:
	leaq	-64(%rbp), %rdx
	movq	%r15, %rdi
	movq	%r14, %rsi
	movq	%rbx, %rcx
	callq	_mk_fn125
                                        ## kill: def $al killed $al def $eax
	jmp	LBB17_3
LBB17_1:
	xorl	%eax, %eax
LBB17_3:
	movzbl	%al, %eax
	addq	$40, %rsp
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.globl	_makoto_4p256_4p256_verify_sha256 ## -- Begin function makoto_4p256_4p256_verify_sha256
	.p2align	4
_makoto_4p256_4p256_verify_sha256:      ## @makoto_4p256_4p256_verify_sha256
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
	movq	%rcx, -56(%rbp)                 ## 8-byte Spill
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	movups	(%rdi), %xmm0
	movaps	%xmm0, -176(%rbp)
	movq	(%rsi), %rbx
	movq	8(%rsi), %r13
	movups	l_constinit.214+16(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	movups	l_constinit.214(%rip), %xmm0
	movaps	%xmm0, -160(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	testq	%r13, %r13
	je	LBB18_5
## %bb.1:
	xorl	%eax, %eax
	leaq	-160(%rbp), %r15
	leaq	-128(%rbp), %r12
	xorl	%r14d, %r14d
	jmp	LBB18_2
	.p2align	4
LBB18_4:                                ##   in Loop: Header=BB18_2 Depth=1
	incq	%r14
	cmpq	%r14, %r13
	je	LBB18_5
LBB18_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%rbx,%r14), %edx
	movb	%dl, -128(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB18_4
## %bb.3:                               ##   in Loop: Header=BB18_2 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn42
	xorl	%eax, %eax
	jmp	LBB18_4
LBB18_5:
	movaps	-160(%rbp), %xmm0
	movaps	-144(%rbp), %xmm1
	movaps	%xmm1, -272(%rbp)
	movaps	%xmm0, -288(%rbp)
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movaps	-96(%rbp), %xmm2
	movaps	-80(%rbp), %xmm3
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm2, -224(%rbp)
	movaps	%xmm3, -208(%rbp)
	movq	%r13, -192(%rbp)
	leaq	-128(%rbp), %r15
	leaq	-288(%rbp), %rsi
	movq	%r15, %rdi
	callq	_mk_fn44
	leaq	-176(%rbp), %rdi
	movq	%r15, %rsi
	movq	-48(%rbp), %rdx                 ## 8-byte Reload
	movq	-56(%rbp), %rcx                 ## 8-byte Reload
	xorl	%r8d, %r8d
	callq	_mk_fn121
	movzbl	%al, %eax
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
	.globl	_makoto_4p256_4p256_sign_sha256 ## -- Begin function makoto_4p256_4p256_sign_sha256
	.p2align	4
_makoto_4p256_4p256_sign_sha256:        ## @makoto_4p256_4p256_sign_sha256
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
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	movq	%rdi, -56(%rbp)                 ## 8-byte Spill
	movq	(%rsi), %rbx
	movq	8(%rsi), %r13
	movups	l_constinit.214+16(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	movups	l_constinit.214(%rip), %xmm0
	movaps	%xmm0, -160(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	testq	%r13, %r13
	je	LBB19_5
## %bb.1:
	xorl	%eax, %eax
	leaq	-160(%rbp), %r15
	leaq	-128(%rbp), %r12
	xorl	%r14d, %r14d
	jmp	LBB19_2
	.p2align	4
LBB19_4:                                ##   in Loop: Header=BB19_2 Depth=1
	incq	%r14
	cmpq	%r14, %r13
	je	LBB19_5
LBB19_2:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%rbx,%r14), %edx
	movb	%dl, -128(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB19_4
## %bb.3:                               ##   in Loop: Header=BB19_2 Depth=1
	movq	%r15, %rdi
	movq	%r12, %rsi
	callq	_mk_fn42
	xorl	%eax, %eax
	jmp	LBB19_4
LBB19_5:
	movaps	-160(%rbp), %xmm0
	movaps	-144(%rbp), %xmm1
	movaps	%xmm1, -256(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movaps	-96(%rbp), %xmm2
	movaps	-80(%rbp), %xmm3
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm1, -224(%rbp)
	movaps	%xmm2, -208(%rbp)
	movaps	%xmm3, -192(%rbp)
	movq	%r13, -176(%rbp)
	leaq	-128(%rbp), %r15
	leaq	-272(%rbp), %rsi
	movq	%r15, %rdi
	callq	_mk_fn44
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm0, -256(%rbp)
	leaq	-272(%rbp), %rdx
	movq	-56(%rbp), %rbx                 ## 8-byte Reload
	movq	%rbx, %rdi
	movq	%r15, %rsi
	callq	_mk_fn127
	testb	%al, %al
	je	LBB19_6
## %bb.7:
	leaq	-128(%rbp), %rsi
	leaq	-272(%rbp), %rdx
	movq	%rbx, %rdi
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	callq	_mk_fn125
                                        ## kill: def $al killed $al def $eax
	jmp	LBB19_8
LBB19_6:
	xorl	%eax, %eax
LBB19_8:
	movzbl	%al, %eax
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
	.p2align	4                               ## -- Begin function mk_fn117
_mk_fn117:                              ## @mk_fn117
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
	subq	$376, %rsp                      ## imm = 0x178
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %rax
	movq	(%rdi), %rbx
	movq	8(%rdi), %rcx
	cmpq	$33, %rcx
	je	LBB20_10
## %bb.1:
	cmpq	$65, %rcx
	jne	LBB20_18
## %bb.2:
	cmpb	$4, (%rbx)
	jne	LBB20_18
## %bb.3:
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	xorl	%r15d, %r15d
	leaq	-72(%rbp), %rdi
	movl	$65, %edx
	movl	$1, %ecx
	movq	%rbx, %rsi
	callq	_mk_fn105
	movq	-72(%rbp), %rax
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movq	-64(%rbp), %r12
	movq	-56(%rbp), %r14
	movq	-48(%rbp), %r13
	leaq	-72(%rbp), %rdi
	movl	$65, %edx
	movl	$33, %ecx
	movq	%rbx, %rsi
	callq	_mk_fn105
	movabsq	$-4294967295, %r9               ## imm = 0xFFFFFFFF00000001
	movq	-88(%rbp), %rdi                 ## 8-byte Reload
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	xorl	%eax, %eax
	cmpq	$-1, %rdi
	setne	%al
	addq	%rdx, %rax
	cmpq	%rax, %r12
	movl	$0, %eax
	sbbq	%rax, %rax
	setb	%al
	testq	%r14, %r14
	sete	%cl
	andb	%al, %cl
	movzbl	%cl, %eax
	addq	%r9, %rax
	cmpq	%rax, %r13
	movl	$0, %eax
	sbbq	%rax, %rax
	jae	LBB20_19
## %bb.4:
	movq	%r12, %r8
	movq	%r14, %rsi
	movabsq	$-4294967294, %rax              ## imm = 0xFFFFFFFF00000002
	movabsq	$4294967296, %rcx               ## imm = 0x100000000
	movq	-72(%rbp), %rbx
	movq	-64(%rbp), %r15
	movq	-56(%rbp), %r14
	movq	-48(%rbp), %r12
	cmpq	$-1, %rbx
	cmoveq	%rdx, %rcx
	cmpq	%r15, %rcx
	seta	%cl
	testq	%r14, %r14
	sete	%dl
	testb	%cl, %dl
	cmovneq	%rax, %r9
	cmpq	%r12, %r9
	jbe	LBB20_18
## %bb.5:
	movq	%rdi, -72(%rbp)
	movq	%r8, -64(%rbp)
	movq	%rsi, -56(%rbp)
	movq	%r13, -48(%rbp)
	movups	l_constinit.15+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.15(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-72(%rbp), %xmm0
	movups	-56(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-160(%rbp), %rdi
	callq	_mk_fn92
	movq	%rbx, -72(%rbp)
	movq	%r15, -64(%rbp)
	movq	%r14, -56(%rbp)
	movq	%r12, -48(%rbp)
	movups	l_constinit.15+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.15(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-72(%rbp), %xmm0
	movups	-56(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-248(%rbp), %rdi
	callq	_mk_fn92
	movups	-248(%rbp), %xmm0
	movups	-232(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-72(%rbp), %rdi
	callq	_mk_fn96
	movq	-72(%rbp), %r13
	movq	-64(%rbp), %r12
	movq	-56(%rbp), %r14
	movq	-48(%rbp), %rbx
	movups	-160(%rbp), %xmm0
	movups	-144(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-72(%rbp), %rdi
	callq	_mk_fn101
	xorl	%r15d, %r15d
	cmpq	%r13, -72(%rbp)
	jne	LBB20_19
## %bb.6:
	cmpq	%r12, -64(%rbp)
	jne	LBB20_19
## %bb.7:
	xorl	%r15d, %r15d
	cmpq	%r14, -56(%rbp)
	jne	LBB20_19
## %bb.8:
	cmpq	%rbx, -48(%rbp)
	jne	LBB20_19
## %bb.9:
	movups	-160(%rbp), %xmm0
	movups	-144(%rbp), %xmm1
	movaps	%xmm1, -336(%rbp)
	movaps	%xmm0, -352(%rbp)
	movups	-248(%rbp), %xmm2
	movups	-232(%rbp), %xmm3
	movaps	%xmm2, -320(%rbp)
	movaps	%xmm3, -304(%rbp)
	movups	l_constinit.203(%rip), %xmm4
	movaps	%xmm4, -288(%rbp)
	movups	l_constinit.203+16(%rip), %xmm5
	movaps	%xmm5, -272(%rbp)
	movq	-80(%rbp), %rax                 ## 8-byte Reload
	movups	%xmm0, (%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm3, 48(%rax)
	movups	%xmm4, 64(%rax)
	movups	%xmm5, 80(%rax)
	jmp	LBB20_27
LBB20_10:
	movzbl	(%rbx), %r12d
	movl	%r12d, %ecx
	andb	$-2, %cl
	cmpb	$2, %cl
	jne	LBB20_18
## %bb.11:
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	leaq	-72(%rbp), %rdi
	movl	$33, %edx
	movl	$1, %ecx
	movq	%rbx, %rsi
	callq	_mk_fn105
	movq	-72(%rbp), %rax
	movq	-64(%rbp), %rcx
	movq	-56(%rbp), %rdx
	xorl	%esi, %esi
	cmpq	$-1, %rax
	setne	%sil
	movl	$4294967295, %edi               ## imm = 0xFFFFFFFF
	addq	%rsi, %rdi
	xorl	%r15d, %r15d
	cmpq	%rdi, %rcx
	movl	$0, %esi
	sbbq	%rsi, %rsi
	movq	-48(%rbp), %rsi
	setb	%dil
	testq	%rdx, %rdx
	sete	%r8b
	andb	%dil, %r8b
	movzbl	%r8b, %edi
	movabsq	$-4294967295, %r8               ## imm = 0xFFFFFFFF00000001
	addq	%r8, %rdi
	cmpq	%rdi, %rsi
	movl	$0, %edi
	sbbq	%rdi, %rdi
	jae	LBB20_19
## %bb.12:
	movq	%rax, -72(%rbp)
	movq	%rcx, -64(%rbp)
	movq	%rdx, -56(%rbp)
	movq	%rsi, -48(%rbp)
	movups	l_constinit.15+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.15(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-72(%rbp), %xmm0
	movups	-56(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-216(%rbp), %rdi
	callq	_mk_fn92
	movups	-216(%rbp), %xmm0
	movups	-200(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-72(%rbp), %rbx
	movq	%rbx, %rdi
	callq	_mk_fn101
	movq	-72(%rbp), %rsi
	movq	-64(%rbp), %rdx
	movq	-56(%rbp), %rcx
	movq	-48(%rbp), %rax
	movq	%rsi, -88(%rbp)                 ## 8-byte Spill
	movq	%rsi, -160(%rbp)
	movq	%rdx, -184(%rbp)                ## 8-byte Spill
	movq	%rdx, -152(%rbp)
	movq	%rcx, -176(%rbp)                ## 8-byte Spill
	movq	%rcx, -144(%rbp)
	movq	%rax, -168(%rbp)                ## 8-byte Spill
	movq	%rax, -136(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	l_constinit.203+16(%rip), %xmm0
	movaps	%xmm0, -112(%rbp)
	movl	$255, %r15d
	leaq	l_constinit.11(%rip), %r13
	leaq	-128(%rbp), %r14
	jmp	LBB20_14
	.p2align	4
LBB20_13:                               ##   in Loop: Header=BB20_14 Depth=1
	addq	$-1, %r15
	jae	LBB20_20
LBB20_14:                               ## =>This Inner Loop Header: Depth=1
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%rbx, %rdi
	callq	_mk_fn96
	movups	-72(%rbp), %xmm0
	movups	-56(%rbp), %xmm1
	movaps	%xmm1, -112(%rbp)
	movaps	%xmm0, -128(%rbp)
	movq	%r15, %rax
	shrq	$6, %rax
	movq	(%r13,%rax,8), %rax
	btq	%r15, %rax
	jae	LBB20_13
## %bb.15:                              ##   in Loop: Header=BB20_14 Depth=1
	movups	-160(%rbp), %xmm0
	movups	-144(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-72(%rbp), %xmm0
	movups	-56(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r14, %rdi
	callq	_mk_fn92
	jmp	LBB20_13
LBB20_18:
	xorl	%r15d, %r15d
LBB20_19:
	movzbl	%r15b, %eax
	addq	$376, %rsp                      ## imm = 0x178
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB20_20:
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-72(%rbp), %rdi
	callq	_mk_fn96
	xorl	%r15d, %r15d
	movq	-88(%rbp), %rax                 ## 8-byte Reload
	cmpq	-72(%rbp), %rax
	jne	LBB20_19
## %bb.21:
	movq	-184(%rbp), %rax                ## 8-byte Reload
	cmpq	-64(%rbp), %rax
	movabsq	$-4294967295, %rbx              ## imm = 0xFFFFFFFF00000001
	jne	LBB20_19
## %bb.22:
	xorl	%r15d, %r15d
	movq	-176(%rbp), %rax                ## 8-byte Reload
	cmpq	-56(%rbp), %rax
	jne	LBB20_19
## %bb.23:
	movq	-168(%rbp), %rax                ## 8-byte Reload
	cmpq	-48(%rbp), %rax
	jne	LBB20_19
## %bb.24:
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movaps	-128(%rbp), %xmm0
	movaps	-112(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-72(%rbp), %rdi
	callq	_mk_fn92
	movl	-72(%rbp), %edi
	andl	$1, %edi
	movq	-128(%rbp), %rax
	movq	-120(%rbp), %rdx
	movq	-112(%rbp), %rsi
	movq	-104(%rbp), %rcx
	andl	$1, %r12d
	cmpl	%r12d, %edi
	je	LBB20_26
## %bb.25:
	xorl	%edi, %edi
	negq	%rax
	sbbq	%rdi, %rdi
	movq	%rdi, %r8
	subq	%rdx, %r8
	sbbq	$0, %rdi
	sarq	$63, %rdi
	movq	%rdi, %r9
	subq	%rsi, %r9
	sbbq	$0, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rsi
	subq	%rcx, %rsi
	sbbq	$0, %rdi
	sarq	$63, %rdi
	andq	%rdi, %rbx
	addq	%rdi, %rax
	movl	%edi, %edx
	adcq	%r8, %rdx
	adcq	$0, %r9
	adcq	%rsi, %rbx
	movq	%r9, %rsi
	movq	%rbx, %rcx
LBB20_26:
	movq	-80(%rbp), %rdi                 ## 8-byte Reload
	movups	-216(%rbp), %xmm0
	movups	-200(%rbp), %xmm1
	movups	%xmm1, 16(%rdi)
	movups	%xmm0, (%rdi)
	movq	%rax, 32(%rdi)
	movq	%rdx, 40(%rdi)
	movq	%rsi, 48(%rdi)
	movq	%rcx, 56(%rdi)
	movups	l_constinit.203(%rip), %xmm0
	movups	%xmm0, 64(%rdi)
	movups	l_constinit.203+16(%rip), %xmm0
	movups	%xmm0, 80(%rdi)
LBB20_27:
	movb	$1, %r15b
	jmp	LBB20_19
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn105
_mk_fn105:                              ## @mk_fn105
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
	movq	%rdx, %r8
	xorps	%xmm0, %xmm0
	movups	%xmm0, 16(%rdi)
	movups	%xmm0, (%rdi)
	cmpq	$1, %rdx
	movq	%rdx, %r9
	adcq	$0, %r9
	xorl	%r10d, %r10d
	jmp	LBB21_1
	.p2align	4
LBB21_32:                               ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
LBB21_33:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	-48(%rbp), %rdx                 ## 8-byte Reload
	shll	$16, %edx
	shll	$8, %ebx
	orl	%edx, %ebx
	orq	%rbx, %r14
	shlq	$16, %r14
	shll	$8, %r15d
	orq	%r14, %r15
	orq	%r15, %r12
	shlq	$16, %r12
	shll	$8, %r13d
	orq	%r12, %r13
	orq	%r13, %r11
	shlq	$8, %r11
	movzbl	(%rsi,%rax), %eax
	orq	%r11, %rax
	movq	%rax, (%rdi)
	addq	$-8, %r10
	addq	$8, %rdi
	cmpq	$-32, %r10
	je	LBB21_34
LBB21_1:                                ## =>This Inner Loop Header: Depth=1
	leaq	(%rcx,%r10), %rax
	addq	$24, %rax
	cmpq	%r8, %rax
	jb	LBB21_5
## %bb.2:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_3
## %bb.4:                               ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	jmp	LBB21_5
LBB21_3:                                ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	.p2align	4
LBB21_5:                                ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %eax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	leaq	(%rcx,%r10), %rax
	addq	$25, %rax
	cmpq	%r8, %rax
	jae	LBB21_6
## %bb.9:                               ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %ebx
	leaq	(%rcx,%r10), %rax
	addq	$26, %rax
	cmpq	%r8, %rax
	jae	LBB21_10
LBB21_13:                               ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %r14d
	leaq	(%rcx,%r10), %rax
	addq	$27, %rax
	cmpq	%r8, %rax
	jae	LBB21_14
LBB21_17:                               ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %r15d
	leaq	(%rcx,%r10), %rax
	addq	$28, %rax
	cmpq	%r8, %rax
	jae	LBB21_18
LBB21_21:                               ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %r12d
	leaq	(%rcx,%r10), %rax
	addq	$29, %rax
	cmpq	%r8, %rax
	jae	LBB21_22
LBB21_25:                               ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %r13d
	leaq	(%rcx,%r10), %rax
	addq	$30, %rax
	cmpq	%r8, %rax
	jae	LBB21_26
LBB21_29:                               ##   in Loop: Header=BB21_1 Depth=1
	movzbl	(%rsi,%rax), %r11d
	leaq	(%rcx,%r10), %rax
	addq	$31, %rax
	cmpq	%r8, %rax
	jb	LBB21_33
	jmp	LBB21_30
	.p2align	4
LBB21_6:                                ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_7
## %bb.8:                               ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	movzbl	(%rsi,%rax), %ebx
	leaq	(%rcx,%r10), %rax
	addq	$26, %rax
	cmpq	%r8, %rax
	jb	LBB21_13
	jmp	LBB21_10
LBB21_7:                                ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %ebx
	leaq	(%rcx,%r10), %rax
	addq	$26, %rax
	cmpq	%r8, %rax
	jb	LBB21_13
	.p2align	4
LBB21_10:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_11
## %bb.12:                              ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	movzbl	(%rsi,%rax), %r14d
	leaq	(%rcx,%r10), %rax
	addq	$27, %rax
	cmpq	%r8, %rax
	jb	LBB21_17
	jmp	LBB21_14
LBB21_11:                               ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r14d
	leaq	(%rcx,%r10), %rax
	addq	$27, %rax
	cmpq	%r8, %rax
	jb	LBB21_17
	.p2align	4
LBB21_14:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_15
## %bb.16:                              ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	movzbl	(%rsi,%rax), %r15d
	leaq	(%rcx,%r10), %rax
	addq	$28, %rax
	cmpq	%r8, %rax
	jb	LBB21_21
	jmp	LBB21_18
LBB21_15:                               ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r15d
	leaq	(%rcx,%r10), %rax
	addq	$28, %rax
	cmpq	%r8, %rax
	jb	LBB21_21
	.p2align	4
LBB21_18:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_19
## %bb.20:                              ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	movzbl	(%rsi,%rax), %r12d
	leaq	(%rcx,%r10), %rax
	addq	$29, %rax
	cmpq	%r8, %rax
	jb	LBB21_25
	jmp	LBB21_22
LBB21_19:                               ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r12d
	leaq	(%rcx,%r10), %rax
	addq	$29, %rax
	cmpq	%r8, %rax
	jb	LBB21_25
	.p2align	4
LBB21_22:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_23
## %bb.24:                              ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	movzbl	(%rsi,%rax), %r13d
	leaq	(%rcx,%r10), %rax
	addq	$30, %rax
	cmpq	%r8, %rax
	jb	LBB21_29
	jmp	LBB21_26
LBB21_23:                               ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r13d
	leaq	(%rcx,%r10), %rax
	addq	$30, %rax
	cmpq	%r8, %rax
	jb	LBB21_29
	.p2align	4
LBB21_26:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	je	LBB21_27
## %bb.28:                              ##   in Loop: Header=BB21_1 Depth=1
	xorl	%edx, %edx
	divq	%r9
	movq	%rdx, %rax
	movzbl	(%rsi,%rax), %r11d
	leaq	(%rcx,%r10), %rax
	addq	$31, %rax
	cmpq	%r8, %rax
	jb	LBB21_33
	jmp	LBB21_30
LBB21_27:                               ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	movzbl	(%rsi,%rax), %r11d
	leaq	(%rcx,%r10), %rax
	addq	$31, %rax
	cmpq	%r8, %rax
	jb	LBB21_33
	.p2align	4
LBB21_30:                               ##   in Loop: Header=BB21_1 Depth=1
	movq	%rax, %rdx
	orq	%r9, %rdx
	shrq	$32, %rdx
	jne	LBB21_32
## %bb.31:                              ##   in Loop: Header=BB21_1 Depth=1
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r9d
	movl	%edx, %eax
	jmp	LBB21_33
LBB21_34:
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn96
_mk_fn96:                               ## @mk_fn96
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
	movq	16(%rbp), %r9
	movq	24(%rbp), %r10
	movq	32(%rbp), %r8
	movq	%r10, %rax
	mulq	%r9
	movq	%rdx, -56(%rbp)                 ## 8-byte Spill
	movq	%rax, %r11
	movq	%r8, %rax
	mulq	%r9
	movq	%rax, %rbx
	movq	%rdx, -72(%rbp)                 ## 8-byte Spill
	movq	40(%rbp), %rsi
	movq	%rsi, %rax
	mulq	%r9
	movq	%rdx, %r13
	movq	%rax, %rcx
	movq	%r8, %rax
	mulq	%r10
	movq	%rdx, -64(%rbp)                 ## 8-byte Spill
	movq	%rax, %r12
	movq	%rsi, %rax
	mulq	%r10
	movq	%rax, %r15
	movq	%rdx, %r14
	addq	-56(%rbp), %rbx                 ## 8-byte Folded Reload
	adcq	-72(%rbp), %rcx                 ## 8-byte Folded Reload
	adcq	%r13, %r15
	adcq	$0, %r14
	addq	%r12, %rcx
	adcq	-64(%rbp), %r15                 ## 8-byte Folded Reload
	adcq	$0, %r14
	movq	%rsi, %rax
	mulq	%r8
	movq	%rdx, %r12
	movq	%rax, %r13
	addq	%r14, %r13
	adcq	$0, %r12
	movq	%r12, %rax
	shldq	$1, %r13, %r12
	shldq	$1, %r15, %r13
	shldq	$1, %rcx, %r15
	shldq	$1, %rbx, %rcx
	shldq	$1, %r11, %rbx
	shrq	$63, %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movq	%r9, %rax
	mulq	%r9
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	movq	%rdx, %r14
	addq	%r11, %r11
	movq	%r10, %rax
	mulq	%r10
	movq	%rdx, %r9
	addq	%r11, %r14
	movq	%r14, -56(%rbp)                 ## 8-byte Spill
	adcq	%rbx, %rax
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	setb	%r10b
	movq	%rdx, %rax
	adcq	$0, %rax
	setb	-41(%rbp)                       ## 1-byte Folded Spill
	movq	%r8, %rax
	mulq	%r8
	movq	%rax, %r11
	movq	%rdx, %r8
	xorl	%r14d, %r14d
	addq	%r15, %r11
	setb	%r14b
	xorl	%ebx, %ebx
	addq	%r13, %r8
	setb	%bl
	movq	%rsi, %rax
	mulq	%rsi
	xorl	%r15d, %r15d
	addq	%r12, %rax
	setb	%r15b
	addq	-80(%rbp), %rdx                 ## 8-byte Folded Reload
	addb	$255, %r10b
	adcq	%r9, %rcx
	movzbl	-41(%rbp), %r12d                ## 1-byte Folded Reload
	adcq	%r11, %r12
	adcq	%r8, %r14
	adcq	%rax, %rbx
	adcq	%rdx, %r15
	movq	-64(%rbp), %rax                 ## 8-byte Reload
	movq	%rax, %r8
	movq	%rax, %r13
	shrq	$32, %r13
	movabsq	$-4294967295, %r11              ## imm = 0xFFFFFFFF00000001
	mulq	%r11
	movq	%rax, %rsi
	movq	%rdx, %r9
	shlq	$32, %r8
	addq	-56(%rbp), %r8                  ## 8-byte Folded Reload
	adcq	-72(%rbp), %r13                 ## 8-byte Folded Reload
	adcq	$0, %rsi
	adcq	$0, %r9
	addq	%rcx, %rsi
	adcq	$0, %r9
	addq	%r12, %r9
	adcq	$0, %r14
	adcq	$0, %rbx
	adcq	$0, %r15
	setb	-56(%rbp)                       ## 1-byte Folded Spill
	movq	%r8, %rcx
	movq	%r8, %r12
	shrq	$32, %r12
	shlq	$32, %rcx
	movq	%r8, %rax
	mulq	%r11
	movq	%rdx, %r10
	movq	%rax, %r8
	addq	%r9, %r8
	adcq	$0, %r10
	addq	%r13, %rcx
	adcq	%rsi, %r12
	adcq	$0, %r8
	adcq	$0, %r10
	addq	%r14, %r10
	adcq	$0, %rbx
	adcq	$0, %r15
	setb	%r14b
	movq	%rcx, %r9
	movq	%rcx, %r13
	shrq	$32, %r13
	shlq	$32, %r9
	movq	%rcx, %rax
	mulq	%r11
	movq	%rdx, %rcx
	movq	%rax, %rsi
	addq	%r10, %rsi
	adcq	$0, %rcx
	addq	%r12, %r9
	adcq	%r8, %r13
	adcq	$0, %rsi
	adcq	$0, %rcx
	leaq	(%rcx,%rbx), %r12
	movq	%r9, %r10
	movq	%r9, %r8
	shrq	$32, %r8
	shlq	$32, %r10
	movq	%r9, %rax
	mulq	%r11
	addq	%r12, %rax
	adcq	$0, %rdx
	addq	%r13, %r10
	adcq	%rsi, %r8
	adcq	$0, %rax
	adcq	$0, %rdx
	addq	%rbx, %rcx
	movzbl	-56(%rbp), %ecx                 ## 1-byte Folded Reload
	movzbl	%r14b, %ebx
	adcq	%r15, %rdx
	adcq	%rcx, %rbx
	xorl	%ecx, %ecx
	movq	%r10, %rsi
	addq	$1, %rsi
	adcq	$-1, %rcx
	sarq	$63, %rcx
	movq	%rcx, %r9
	addq	%r8, %r9
	adcq	$0, %rcx
	addq	%r11, %r9
	adcq	$-1, %rcx
	sarq	$63, %rcx
	movq	%rcx, %r11
	addq	%rax, %r11
	adcq	$0, %rcx
	sarq	$63, %rcx
	movq	%rcx, %r15
	addq	%rdx, %r15
	adcq	$0, %rcx
	movl	$4294967295, %r14d              ## imm = 0xFFFFFFFF
	addq	%r15, %r14
	adcq	$-1, %rcx
	sarq	$63, %rcx
	addq	%rcx, %rbx
	adcq	$0, %rcx
	sarq	$63, %rcx
	andq	%rcx, %r10
	movq	%rcx, %rbx
	notq	%rbx
	andq	%rbx, %rsi
	orq	%r10, %rsi
	andq	%rcx, %r8
	andq	%rbx, %r9
	orq	%r8, %r9
	andq	%rcx, %rax
	andq	%rbx, %r11
	orq	%rax, %r11
	andq	%rdx, %rcx
	andq	%r14, %rbx
	orq	%rcx, %rbx
	movq	%rsi, (%rdi)
	movq	%r9, 8(%rdi)
	movq	%r11, 16(%rdi)
	movq	%rbx, 24(%rdi)
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn101
_mk_fn101:                              ## @mk_fn101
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
	subq	$136, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, -48(%rbp)                 ## 8-byte Spill
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-112(%rbp), %rdi
	callq	_mk_fn96
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-80(%rbp), %rdi
	callq	_mk_fn92
	movq	16(%rbp), %rbx
	movq	24(%rbp), %r9
	movq	32(%rbp), %r14
	movq	40(%rbp), %r8
	movq	%r9, %r15
	shldq	$1, %rbx, %r15
	movq	%r14, %rdi
	shldq	$1, %r9, %rdi
	movq	%r8, %rcx
	shrq	$63, %rcx
	movq	%r8, %r11
	shldq	$1, %r14, %r11
	xorl	%eax, %eax
	movabsq	$-4294967296, %rsi              ## imm = 0xFFFFFFFF00000000
	addq	%r15, %rsi
	movl	$0, %r13d
	adcq	$-1, %r13
	sarq	$63, %r13
	movq	%r13, %r10
	addq	%rdi, %r10
	adcq	$0, %r13
	sarq	$63, %r13
	movq	%r11, %r12
	addq	%r13, %r12
	adcq	$0, %r13
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	addq	%rdx, %r12
	adcq	$-1, %r13
	sarq	$63, %r13
	addq	%r13, %rcx
	adcq	$0, %r13
	movq	%r13, %rcx
	sarq	$63, %rcx
	xorl	%edx, %edx
	testq	%r13, %r13
	movq	%rcx, %r13
	notq	%r13
	setns	%dl
	andq	%rcx, %r15
	andq	%r13, %rsi
	orq	%r15, %rsi
	andq	%rcx, %rdi
	andq	%r13, %r10
	orq	%rdi, %r10
	andq	%r11, %rcx
	andq	%r12, %r13
	orq	%rcx, %r13
	leaq	(%rbx,%rbx,2), %r11
	addq	%rdx, %r11
	xorl	%edi, %edi
	addq	%r9, %rsi
	setb	%dil
	xorl	%r9d, %r9d
	addq	%r14, %r10
	setb	%r9b
	xorl	%r12d, %r12d
	addq	%r8, %r13
	setb	%r12b
	movq	%r11, %r8
	addq	$1, %r8
	movl	$0, %r15d
	adcq	$-1, %r15
	sarq	$63, %r15
	cmpq	%rbx, %r11
	adcq	$0, %rsi
	adcq	%r10, %rdi
	adcq	%r13, %r9
	setb	%cl
	movq	%r15, %r10
	addq	%rsi, %r10
	adcq	$0, %r15
	movabsq	$-4294967295, %rdx              ## imm = 0xFFFFFFFF00000001
	addq	%rdx, %r10
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%r15, %r14
	addq	%rdi, %r14
	adcq	$0, %r15
	sarq	$63, %r15
	movq	%r15, %r13
	addq	%r9, %r13
	adcq	$0, %r15
	movl	$4294967295, %ebx               ## imm = 0xFFFFFFFF
	addq	%rbx, %r13
	adcq	$-1, %r15
	sarq	$63, %r15
	addb	$255, %cl
	adcq	%r15, %r12
	adcq	$0, %r15
	movq	%r15, %rcx
	sarq	$63, %rcx
	testq	%r15, %r15
	cmovsq	%r11, %r8
	movq	%rcx, %r15
	notq	%r15
	andq	%rcx, %rsi
	andq	%r15, %r10
	orq	%rsi, %r10
	andq	%rcx, %rdi
	andq	%r15, %r14
	orq	%rdi, %r14
	movq	-80(%rbp), %r11
	andq	%r9, %rcx
	movq	-72(%rbp), %rsi
	andq	%r13, %r15
	movq	-64(%rbp), %rdi
	orq	%rcx, %r15
	movq	-56(%rbp), %r9
	subq	%r8, %r11
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	subq	%r10, %rsi
	movl	$0, %r8d
	sbbq	%r8, %r8
	addq	%rcx, %rsi
	adcq	%rcx, %r8
	sarq	$63, %r8
	subq	%r14, %rdi
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%r8, %rdi
	adcq	%r8, %rcx
	sarq	$63, %rcx
	subq	%r15, %r9
	movl	$0, %r8d
	sbbq	%r8, %r8
	addq	%rcx, %r9
	adcq	%rcx, %r8
	sarq	$63, %r8
	movq	%r8, %r10
	andq	%rdx, %r10
	addq	%r8, %r11
	movl	%r8d, %ecx
	adcq	%rsi, %rcx
	adcq	$0, %rdi
	adcq	%r9, %r10
	movabsq	$-2838148052449706529, %rsi     ## imm = 0xD89CDF6229C4BDDF
	addq	%r11, %rsi
	movabsq	$2838148052449706528, %r8       ## imm = 0x2763209DD63B4220
	xorl	%r9d, %r9d
	cmpq	%r8, %r11
	seta	%r9b
	xorl	%r11d, %r11d
	addq	%rcx, %r9
	setb	%r11b
	movabsq	$-5985277524727025520, %r8      ## imm = 0xACF005CD78843090
	addq	%r9, %r8
	adcq	%rdi, %r11
	setb	%cl
	movzbl	%cl, %edi
	movabsq	$-1899920169839284522, %r9      ## imm = 0xE5A220ABF7212ED6
	addq	%r11, %r9
	adcq	%r10, %rdi
	setb	%r15b
	movabsq	$-2580555864783501260, %rcx     ## imm = 0xDC30061D04874834
	leaq	(%rdi,%rcx), %r11
	movq	%rsi, %r10
	addq	$1, %r10
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %r14
	addq	%r8, %r14
	adcq	$0, %rax
	addq	%rdx, %r14
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rdx
	addq	%r9, %rdx
	adcq	$0, %rax
	sarq	$63, %rax
	addq	%rax, %r11
	adcq	$0, %rax
	addq	%rbx, %r11
	adcq	$-1, %rax
	sarq	$63, %rax
	addq	%rcx, %rdi
	movzbl	%r15b, %ecx
	adcq	%rax, %rcx
	adcq	$0, %rax
	movq	%rax, %rcx
	sarq	$63, %rcx
	testq	%rax, %rax
	cmovsq	%rsi, %r10
	movq	%rcx, %rax
	notq	%rax
	andq	%rcx, %r8
	andq	%rax, %r14
	orq	%r8, %r14
	andq	%rcx, %r9
	andq	%rax, %rdx
	orq	%r9, %rdx
	andq	%rdi, %rcx
	andq	%r11, %rax
	orq	%rcx, %rax
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	movq	%r10, (%rcx)
	movq	%r14, 8(%rcx)
	movq	%rdx, 16(%rcx)
	movq	%rax, 24(%rcx)
	addq	$136, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn92
_mk_fn92:                               ## @mk_fn92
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
	movq	16(%rbp), %rdx
	movq	%rdx, -56(%rbp)                 ## 8-byte Spill
	movq	24(%rbp), %r11
	movq	32(%rbp), %r8
	movq	%r8, -64(%rbp)                  ## 8-byte Spill
	movq	48(%rbp), %rsi
	movq	%rsi, %rax
	mulq	%rdx
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	movq	%rax, %r9
	movq	%rsi, %rax
	mulq	%r11
	movq	%r11, -72(%rbp)                 ## 8-byte Spill
	movq	%rax, %rcx
	movq	%rdx, %rbx
	movq	40(%rbp), %r10
	movq	%r10, -80(%rbp)                 ## 8-byte Spill
	movq	%rsi, %rax
	mulq	%r8
	movq	%rdx, %r14
	movq	%rax, %r8
	movq	%rsi, %rax
	mulq	%r10
	movq	%rax, %r15
	movq	%rdx, %r10
	movq	%r9, %r12
	shrq	$32, %r12
	movq	%r9, %r13
	movabsq	$-4294967295, %rdx              ## imm = 0xFFFFFFFF00000001
	movq	%r9, %rax
	mulq	%rdx
	movq	%rax, %r9
	movq	%rdx, %rsi
	shlq	$32, %r13
	addq	-48(%rbp), %rcx                 ## 8-byte Folded Reload
	adcq	%rbx, %r8
	adcq	%r14, %r15
	setb	%al
	addq	%r15, %r9
	adcq	$0, %rsi
	addq	%r13, %rcx
	adcq	%r12, %r8
	adcq	$0, %r9
	adcq	$0, %rsi
	movq	56(%rbp), %rbx
	addb	$255, %al
	adcq	%r10, %rsi
	setb	-48(%rbp)                       ## 1-byte Folded Spill
	movq	%rbx, %rax
	mulq	-56(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r14
	movq	%rax, %r13
	movq	%rbx, %rax
	mulq	%r11
	movq	%rdx, %r15
	movq	%rax, %r10
	addq	%r8, %r10
	adcq	$0, %r15
	addq	%rcx, %r13
	adcq	%r14, %r10
	adcq	$0, %r15
	movq	%rbx, %rax
	mulq	-64(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %r8
	addq	%r9, %r8
	adcq	$0, %rcx
	addq	%r15, %r8
	adcq	$0, %rcx
	movq	%rbx, %rax
	mulq	-80(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rbx
	movq	%rax, %r14
	addq	%rsi, %r14
	adcq	$0, %rbx
	addq	%rcx, %r14
	adcq	$0, %rbx
	movq	%r13, %r11
	movq	%r13, %r12
	shrq	$32, %r12
	shlq	$32, %r11
	movq	%r13, %rax
	movabsq	$-4294967295, %rcx              ## imm = 0xFFFFFFFF00000001
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r9
	addq	%r14, %r9
	adcq	$0, %rcx
	addq	%r10, %r11
	adcq	%r8, %r12
	adcq	$0, %r9
	adcq	$0, %rcx
	movq	64(%rbp), %r13
	addb	$255, -48(%rbp)                 ## 1-byte Folded Spill
	adcq	%rbx, %rcx
	setb	%r15b
	movq	%r13, %rax
	mulq	-56(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r10
	movq	%rax, %r8
	movq	%r13, %rax
	mulq	-72(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rbx
	movq	%rax, %rsi
	addq	%r12, %rsi
	adcq	$0, %rbx
	addq	%r11, %r8
	adcq	%r10, %rsi
	adcq	$0, %rbx
	movq	%r13, %rax
	mulq	-64(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r14
	movq	%rax, %r10
	addq	%r9, %r10
	adcq	$0, %r14
	addq	%rbx, %r10
	adcq	$0, %r14
	movq	%r13, %rax
	movq	-80(%rbp), %r13                 ## 8-byte Reload
	mulq	%r13
	movq	%rdx, %rbx
	movq	%rax, %r11
	addq	%rcx, %r11
	adcq	$0, %rbx
	addq	%r14, %r11
	adcq	$0, %rbx
	movq	%r8, %r14
	movq	%r8, %r12
	shrq	$32, %r12
	shlq	$32, %r14
	movq	%r8, %rax
	movabsq	$-4294967295, %rcx              ## imm = 0xFFFFFFFF00000001
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r9
	addq	%r11, %r9
	adcq	$0, %rcx
	addq	%rsi, %r14
	adcq	%r10, %r12
	adcq	$0, %r9
	adcq	$0, %rcx
	movq	72(%rbp), %r11
	addb	$255, %r15b
	adcq	%rbx, %rcx
	setb	%r15b
	movq	%r11, %rax
	mulq	-56(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r10
	movq	%rax, %r8
	movq	%r11, %rax
	mulq	-72(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rbx
	movq	%rax, %rsi
	addq	%r12, %rsi
	adcq	$0, %rbx
	addq	%r14, %r8
	adcq	%r10, %rsi
	adcq	$0, %rbx
	movq	%r11, %rax
	mulq	-64(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r14
	movq	%rax, %r10
	addq	%r9, %r10
	adcq	$0, %r14
	addq	%rbx, %r10
	adcq	$0, %r14
	movq	%r11, %rax
	mulq	%r13
	movq	%rdx, %r9
	movq	%rax, %r11
	addq	%rcx, %r11
	adcq	$0, %r9
	addq	%r14, %r11
	adcq	$0, %r9
	movq	%r8, %rbx
	movq	%r8, %rcx
	shrq	$32, %rcx
	shlq	$32, %rbx
	movq	%r8, %rax
	movabsq	$-4294967295, %r12              ## imm = 0xFFFFFFFF00000001
	mulq	%r12
	addq	%r11, %rax
	adcq	$0, %rdx
	addq	%rsi, %rbx
	adcq	%r10, %rcx
	adcq	$0, %rax
	adcq	$0, %rdx
	addb	$255, %r15b
	adcq	%r9, %rdx
	setb	%r14b
	xorl	%esi, %esi
	movq	%rbx, %r8
	addq	$1, %r8
	adcq	$-1, %rsi
	sarq	$63, %rsi
	movq	%rsi, %r9
	addq	%rcx, %r9
	adcq	$0, %rsi
	addq	%r12, %r9
	adcq	$-1, %rsi
	sarq	$63, %rsi
	movq	%rsi, %r10
	addq	%rax, %r10
	adcq	$0, %rsi
	sarq	$63, %rsi
	movq	%rdx, %r15
	addq	%rsi, %r15
	adcq	$0, %rsi
	movl	$4294967295, %r11d              ## imm = 0xFFFFFFFF
	addq	%r15, %r11
	adcq	$-1, %rsi
	sarq	$63, %rsi
	addb	$255, %r14b
	movq	%rsi, %r14
	adcq	$0, %r14
	adcq	$0, %rsi
	sarq	$63, %rsi
	andq	%rsi, %rbx
	movq	%rsi, %r14
	notq	%r14
	andq	%r14, %r8
	orq	%rbx, %r8
	andq	%rsi, %rcx
	andq	%r14, %r9
	orq	%rcx, %r9
	andq	%rsi, %rax
	andq	%r14, %r10
	orq	%rax, %r10
	andq	%rdx, %rsi
	andq	%r11, %r14
	orq	%rsi, %r14
	movq	%r8, (%rdi)
	movq	%r9, 8(%rdi)
	movq	%r10, 16(%rdi)
	movq	%r14, 24(%rdi)
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn94
_mk_fn94:                               ## @mk_fn94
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
	movq	48(%rbp), %r8
	addq	16(%rbp), %r8
	movq	56(%rbp), %rsi
	adcq	24(%rbp), %rsi
	movq	64(%rbp), %rax
	adcq	32(%rbp), %rax
	movq	72(%rbp), %rcx
	adcq	40(%rbp), %rcx
	setb	%bl
	xorl	%r11d, %r11d
	movq	%r8, %rdx
	addq	$1, %rdx
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	%r11, %r10
	addq	%rsi, %r10
	adcq	$0, %r11
	movabsq	$-4294967295, %r9               ## imm = 0xFFFFFFFF00000001
	addq	%r10, %r9
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	%r11, %r10
	addq	%rax, %r10
	adcq	$0, %r11
	sarq	$63, %r11
	movq	%r11, %r15
	addq	%rcx, %r15
	adcq	$0, %r11
	movl	$4294967295, %r14d              ## imm = 0xFFFFFFFF
	addq	%r15, %r14
	adcq	$-1, %r11
	sarq	$63, %r11
	addb	$255, %bl
	movq	%r11, %rbx
	adcq	$0, %rbx
	adcq	$0, %r11
	movq	%r11, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r15
	notq	%r15
	testq	%r11, %r11
	cmovsq	%r8, %rdx
	andq	%rbx, %rsi
	andq	%r15, %r9
	orq	%rsi, %r9
	andq	%rbx, %rax
	andq	%r15, %r10
	orq	%rax, %r10
	andq	%rcx, %rbx
	andq	%r14, %r15
	orq	%rbx, %r15
	movq	%rdx, (%rdi)
	movq	%r9, 8(%rdi)
	movq	%r10, 16(%rdi)
	movq	%r15, 24(%rdi)
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn106
_mk_fn106:                              ## @mk_fn106
	.cfi_startproc
## %bb.0:
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register %rbp
	pushq	%rbx
	.cfi_offset %rbx, -24
	movq	%rdx, %rcx
	leaq	31(%rdx), %rax
	cmpq	$1, %rsi
	movq	%rsi, %r8
	adcq	$0, %r8
	movq	16(%rbp), %rbx
	cmpq	%rsi, %rax
	jb	LBB26_3
## %bb.1:
	cmpq	%r8, %rax
	jb	LBB26_3
## %bb.2:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_3:
	movb	%bl, (%rdi,%rax)
	leaq	30(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_6
## %bb.4:
	cmpq	%r8, %rax
	jb	LBB26_6
## %bb.5:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_6:
	movb	%bh, (%rdi,%rax)
	leaq	29(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_9
## %bb.7:
	cmpq	%r8, %rax
	jb	LBB26_9
## %bb.8:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_9:
	movl	%ebx, %edx
	shrl	$16, %edx
	movb	%dl, (%rdi,%rax)
	leaq	28(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_12
## %bb.10:
	cmpq	%r8, %rax
	jb	LBB26_12
## %bb.11:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_12:
	movl	%ebx, %edx
	shrl	$24, %edx
	movb	%dl, (%rdi,%rax)
	leaq	27(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_15
## %bb.13:
	cmpq	%r8, %rax
	jb	LBB26_15
## %bb.14:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_15:
	movq	%rbx, %rdx
	shrq	$32, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	26(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_18
## %bb.16:
	cmpq	%r8, %rax
	jb	LBB26_18
## %bb.17:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_18:
	movq	%rbx, %rdx
	shrq	$40, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	25(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_21
## %bb.19:
	cmpq	%r8, %rax
	jb	LBB26_21
## %bb.20:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_21:
	leaq	16(%rbp), %r9
	movq	%rbx, %rdx
	shrq	$48, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	24(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_24
## %bb.22:
	cmpq	%r8, %rax
	jb	LBB26_24
## %bb.23:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_24:
	shrq	$56, %rbx
	movb	%bl, (%rdi,%rax)
	movq	8(%r9), %rbx
	leaq	23(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_27
## %bb.25:
	cmpq	%r8, %rax
	jb	LBB26_27
## %bb.26:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_27:
	movb	%bl, (%rdi,%rax)
	leaq	22(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_30
## %bb.28:
	cmpq	%r8, %rax
	jb	LBB26_30
## %bb.29:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_30:
	movb	%bh, (%rdi,%rax)
	leaq	21(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_33
## %bb.31:
	cmpq	%r8, %rax
	jb	LBB26_33
## %bb.32:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_33:
	movl	%ebx, %edx
	shrl	$16, %edx
	movb	%dl, (%rdi,%rax)
	leaq	20(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_36
## %bb.34:
	cmpq	%r8, %rax
	jb	LBB26_36
## %bb.35:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_36:
	movl	%ebx, %edx
	shrl	$24, %edx
	movb	%dl, (%rdi,%rax)
	leaq	19(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_39
## %bb.37:
	cmpq	%r8, %rax
	jb	LBB26_39
## %bb.38:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_39:
	movq	%rbx, %rdx
	shrq	$32, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	18(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_42
## %bb.40:
	cmpq	%r8, %rax
	jb	LBB26_42
## %bb.41:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_42:
	movq	%rbx, %rdx
	shrq	$40, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	17(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_45
## %bb.43:
	cmpq	%r8, %rax
	jb	LBB26_45
## %bb.44:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_45:
	movq	%rbx, %rdx
	shrq	$48, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	16(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_48
## %bb.46:
	cmpq	%r8, %rax
	jb	LBB26_48
## %bb.47:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_48:
	shrq	$56, %rbx
	movb	%bl, (%rdi,%rax)
	movq	16(%r9), %rbx
	leaq	15(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_51
## %bb.49:
	cmpq	%r8, %rax
	jb	LBB26_51
## %bb.50:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_51:
	movb	%bl, (%rdi,%rax)
	leaq	14(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_54
## %bb.52:
	cmpq	%r8, %rax
	jb	LBB26_54
## %bb.53:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_54:
	movb	%bh, (%rdi,%rax)
	leaq	13(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_57
## %bb.55:
	cmpq	%r8, %rax
	jb	LBB26_57
## %bb.56:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_57:
	movl	%ebx, %edx
	shrl	$16, %edx
	movb	%dl, (%rdi,%rax)
	leaq	12(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_60
## %bb.58:
	cmpq	%r8, %rax
	jb	LBB26_60
## %bb.59:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_60:
	movl	%ebx, %edx
	shrl	$24, %edx
	movb	%dl, (%rdi,%rax)
	leaq	11(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_63
## %bb.61:
	cmpq	%r8, %rax
	jb	LBB26_63
## %bb.62:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_63:
	movq	%rbx, %rdx
	shrq	$32, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	10(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_66
## %bb.64:
	cmpq	%r8, %rax
	jb	LBB26_66
## %bb.65:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_66:
	movq	%rbx, %rdx
	shrq	$40, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	9(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_69
## %bb.67:
	cmpq	%r8, %rax
	jb	LBB26_69
## %bb.68:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_69:
	movq	%rbx, %rdx
	shrq	$48, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	8(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_72
## %bb.70:
	cmpq	%r8, %rax
	jb	LBB26_72
## %bb.71:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_72:
	shrq	$56, %rbx
	movb	%bl, (%rdi,%rax)
	movq	24(%r9), %rbx
	leaq	7(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_75
## %bb.73:
	cmpq	%r8, %rax
	jb	LBB26_75
## %bb.74:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_75:
	movb	%bl, (%rdi,%rax)
	leaq	6(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_78
## %bb.76:
	cmpq	%r8, %rax
	jb	LBB26_78
## %bb.77:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_78:
	movb	%bh, (%rdi,%rax)
	leaq	5(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_81
## %bb.79:
	cmpq	%r8, %rax
	jb	LBB26_81
## %bb.80:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_81:
	movl	%ebx, %edx
	shrl	$16, %edx
	movb	%dl, (%rdi,%rax)
	leaq	4(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_84
## %bb.82:
	cmpq	%r8, %rax
	jb	LBB26_84
## %bb.83:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_84:
	movl	%ebx, %edx
	shrl	$24, %edx
	movb	%dl, (%rdi,%rax)
	leaq	3(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_87
## %bb.85:
	cmpq	%r8, %rax
	jb	LBB26_87
## %bb.86:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_87:
	movq	%rbx, %rdx
	shrq	$32, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	2(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_90
## %bb.88:
	cmpq	%r8, %rax
	jb	LBB26_90
## %bb.89:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_90:
	movq	%rbx, %rdx
	shrq	$40, %rdx
	movb	%dl, (%rdi,%rax)
	leaq	1(%rcx), %rax
	cmpq	%rsi, %rax
	jb	LBB26_93
## %bb.91:
	cmpq	%r8, %rax
	jb	LBB26_93
## %bb.92:
                                        ## kill: def $eax killed $eax killed $rax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %eax
LBB26_93:
	movq	%rbx, %rdx
	shrq	$48, %rdx
	movb	%dl, (%rdi,%rax)
	cmpq	%rsi, %rcx
	jb	LBB26_96
## %bb.94:
	cmpq	%r8, %rcx
	jb	LBB26_96
## %bb.95:
	movl	%ecx, %eax
	xorl	%edx, %edx
	divl	%r8d
	movl	%edx, %ecx
LBB26_96:
	shrq	$56, %rbx
	movb	%bl, (%rdi,%rcx)
	popq	%rbx
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn120
_mk_fn120:                              ## @mk_fn120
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
	subq	$32, %rsp
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rax
	pmovzxbq	14(%rdi), %xmm1                 ## xmm1 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	2(%rdi), %xmm3                  ## xmm3 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	10(%rdi), %xmm4                 ## xmm4 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	(%rdi), %xmm5                   ## xmm5 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	8(%rdi), %xmm6                  ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	4(%rdi), %xmm7                  ## xmm7 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	12(%rdi), %xmm2                 ## xmm2 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	6(%rdi), %xmm0                  ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	movq	%rsi, %rbx
	paddq	%xmm1, %xmm0
	movq	16(%rdi), %xmm1                 ## xmm1 = mem[0],zero
	movd	24(%rdi), %xmm8                 ## xmm8 = mem[0],zero,zero,zero
	movzbl	30(%rdi), %ecx
	movdqa	%xmm1, %xmm9
	psrld	$16, %xmm9
	pmovzxbq	%xmm9, %xmm9                    ## xmm9 = xmm9[0],zero,zero,zero,zero,zero,zero,zero,xmm9[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm3, %xmm9
	pshuflw	$85, %xmm8, %xmm3               ## xmm3 = xmm8[1,1,1,1,4,5,6,7]
	pmovzxbq	%xmm3, %xmm3                    ## xmm3 = xmm3[0],zero,zero,zero,zero,zero,zero,zero,xmm3[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm4, %xmm3
	paddq	%xmm9, %xmm3
	pmovzxbq	%xmm1, %xmm4                    ## xmm4 = xmm1[0],zero,zero,zero,zero,zero,zero,zero,xmm1[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm5, %xmm4
	pmovzxbq	%xmm8, %xmm5                    ## xmm5 = xmm8[0],zero,zero,zero,zero,zero,zero,zero,xmm8[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm6, %xmm5
	paddq	%xmm4, %xmm5
	pshufd	$85, %xmm1, %xmm4               ## xmm4 = xmm1[1,1,1,1]
	pmovzxbq	%xmm4, %xmm4                    ## xmm4 = xmm4[0],zero,zero,zero,zero,zero,zero,zero,xmm4[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm7, %xmm4
	pmovzxbq	28(%rdi), %xmm6                 ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm2, %xmm6
	paddq	%xmm4, %xmm6
	paddq	%xmm5, %xmm6
	psrlq	$48, %xmm1
	pmovzxbq	%xmm1, %xmm1                    ## xmm1 = xmm1[0],zero,zero,zero,zero,zero,zero,zero,xmm1[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm0, %xmm1
	paddq	%xmm3, %xmm1
	paddq	%xmm6, %xmm1
	pshufd	$238, %xmm1, %xmm0              ## xmm0 = xmm1[2,3,2,3]
	paddq	%xmm1, %xmm0
	movq	%xmm0, %r15
	addq	%rcx, %r15
	movzbl	31(%rdi), %r12d
	xorl	%r14d, %r14d
	leaq	-64(%rbp), %rdi
	movl	$32, %edx
	movq	%rax, %rsi
	xorl	%ecx, %ecx
	callq	_mk_fn105
	movq	-64(%rbp), %rax
	movabsq	$-884452912994769583, %rcx      ## imm = 0xF3B9CAC2FC632551
	cmpq	%rcx, %rax
	movabsq	$-4834901526196019580, %rdx     ## imm = 0xBCE6FAADA7179E84
	adcq	$0, %rdx
	movq	-56(%rbp), %rcx
	cmpq	%rcx, %rdx
	seta	%sil
	movq	-48(%rbp), %rdx
	cmpq	$-1, %rdx
	setne	%dil
	orq	%r15, %r12
	je	LBB27_3
## %bb.1:
	orb	%dil, %sil
	movzbl	%sil, %esi
	movabsq	$-4294967296, %rdi              ## imm = 0xFFFFFFFF00000000
	orq	%rsi, %rdi
	movq	-40(%rbp), %rsi
	cmpq	%rsi, %rdi
	jbe	LBB27_3
## %bb.2:
	movq	%rax, (%rbx)
	movq	%rcx, 8(%rbx)
	movq	%rdx, 16(%rbx)
	movq	%rsi, 24(%rbx)
	movb	$1, %r14b
LBB27_3:
	movzbl	%r14b, %eax
	addq	$32, %rsp
	popq	%rbx
	popq	%r12
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn114
_mk_fn114:                              ## @mk_fn114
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
	subq	$872, %rsp                      ## imm = 0x368
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rsi, %rbx
	movq	%rdi, %r14
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -720(%rbp)
	movaps	%xmm0, -704(%rbp)
	movaps	%xmm0, -656(%rbp)
	movaps	%xmm0, -640(%rbp)
	movups	l_constinit.203(%rip), %xmm1
	movaps	%xmm1, -688(%rbp)
	movups	l_constinit.203+16(%rip), %xmm2
	movaps	%xmm2, -672(%rbp)
	movups	%xmm0, (%rdi)
	movups	%xmm0, 16(%rdi)
	movups	%xmm1, 32(%rdi)
	movups	%xmm2, 48(%rdi)
	movups	%xmm0, 64(%rdi)
	movups	%xmm0, 80(%rdi)
	movl	$252, %r15d
	movl	$63, %r12d
	leaq	-136(%rbp), %r13
	.p2align	4
LBB28_1:                                ## =>This Inner Loop Header: Depth=1
	movups	80(%r14), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	64(%r14), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	(%r14), %xmm0
	movups	16(%r14), %xmm1
	movups	32(%r14), %xmm2
	movups	48(%r14), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-616(%rbp), %rdi
	callq	_mk_fn109
	movups	-536(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-552(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-616(%rbp), %xmm0
	movups	-600(%rbp), %xmm1
	movups	-584(%rbp), %xmm2
	movups	-568(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-520(%rbp), %rdi
	callq	_mk_fn109
	movups	-440(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-456(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-520(%rbp), %xmm0
	movups	-504(%rbp), %xmm1
	movups	-488(%rbp), %xmm2
	movups	-472(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-424(%rbp), %rdi
	callq	_mk_fn109
	movups	-344(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-360(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-424(%rbp), %xmm0
	movups	-408(%rbp), %xmm1
	movups	-392(%rbp), %xmm2
	movups	-376(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-328(%rbp), %rdi
	callq	_mk_fn109
	movq	%r12, %rax
	shrq	$4, %rax
	leaq	16(%rbp), %rcx
	movq	(%rcx,%rax,8), %rdx
	movl	%r15d, %ecx
	andb	$60, %cl
	shrq	%cl, %rdx
	andl	$15, %edx
	leaq	-232(%rbp), %rdi
	movq	%rbx, %rsi
	callq	_mk_fn113
	movups	-152(%rbp), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	-168(%rbp), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	-232(%rbp), %xmm0
	movups	-216(%rbp), %xmm1
	movups	-200(%rbp), %xmm2
	movups	-184(%rbp), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	-248(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-264(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-328(%rbp), %xmm0
	movups	-312(%rbp), %xmm1
	movups	-296(%rbp), %xmm2
	movups	-280(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r13, %rdi
	callq	_mk_fn108
	movups	-56(%rbp), %xmm0
	movups	%xmm0, 80(%r14)
	movups	-72(%rbp), %xmm0
	movups	%xmm0, 64(%r14)
	movups	-136(%rbp), %xmm0
	movups	-120(%rbp), %xmm1
	movups	-104(%rbp), %xmm2
	movups	-88(%rbp), %xmm3
	movups	%xmm3, 48(%r14)
	movups	%xmm2, 32(%r14)
	movups	%xmm1, 16(%r14)
	movups	%xmm0, (%r14)
	addq	$-4, %r15
	addq	$-1, %r12
	jb	LBB28_1
## %bb.2:
	addq	$872, %rsp                      ## imm = 0x368
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn116
_mk_fn116:                              ## @mk_fn116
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
	movq	%rdi, -120(%rbp)                ## 8-byte Spill
	leaq	16(%rbp), %r12
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -80(%rbp)
	movups	l_constinit.203+16(%rip), %xmm0
	movaps	%xmm0, -64(%rbp)
	movl	$255, %r13d
	leaq	-112(%rbp), %r14
	leaq	l_constinit.86(%rip), %rbx
	leaq	-80(%rbp), %r15
	jmp	LBB29_1
	.p2align	4
LBB29_3:                                ##   in Loop: Header=BB29_1 Depth=1
	addq	$-1, %r13
	jae	LBB29_4
LBB29_1:                                ## =>This Inner Loop Header: Depth=1
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r14, %rdi
	callq	_mk_fn96
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movaps	%xmm1, -64(%rbp)
	movaps	%xmm0, -80(%rbp)
	movq	%r13, %rax
	shrq	$6, %rax
	movq	(%rbx,%rax,8), %rax
	btq	%r13, %rax
	jae	LBB29_3
## %bb.2:                               ##   in Loop: Header=BB29_1 Depth=1
	movups	64(%r12), %xmm0
	movups	80(%r12), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r15, %rdi
	callq	_mk_fn92
	jmp	LBB29_3
LBB29_4:
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	(%r12), %xmm0
	movups	16(%r12), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-112(%rbp), %rdi
	callq	_mk_fn92
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-184(%rbp), %rdi
	callq	_mk_fn92
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	32(%r12), %xmm0
	movups	48(%r12), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-112(%rbp), %rdi
	callq	_mk_fn92
	leaq	-152(%rbp), %rdi
	movups	l_constinit.18+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.18(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	callq	_mk_fn92
	movups	-184(%rbp), %xmm0
	movups	-168(%rbp), %xmm1
	movups	-152(%rbp), %xmm2
	movups	-136(%rbp), %xmm3
	movq	-120(%rbp), %rax                ## 8-byte Reload
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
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
	.p2align	4                               ## -- Begin function mk_fn109
_mk_fn109:                              ## @mk_fn109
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
	movq	%rdi, -448(%rbp)                ## 8-byte Spill
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn96
	movq	-256(%rbp), %rax
	movq	%rax, -128(%rbp)                ## 8-byte Spill
	movq	-248(%rbp), %rax
	movq	%rax, -224(%rbp)                ## 8-byte Spill
	movq	-240(%rbp), %rax
	movq	%rax, -56(%rbp)                 ## 8-byte Spill
	movq	-232(%rbp), %rax
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	movaps	48(%rbp), %xmm0
	movaps	64(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn96
	movaps	80(%rbp), %xmm0
	movaps	96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-480(%rbp), %rdi
	callq	_mk_fn96
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movaps	48(%rbp), %xmm2
	movaps	64(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-320(%rbp), %rdi
	callq	_mk_fn92
	movq	-320(%rbp), %r8
	movq	-312(%rbp), %rsi
	movq	-304(%rbp), %rcx
	movq	-296(%rbp), %r10
	movq	%r10, %rax
	shldq	$1, %rcx, %rax
	shldq	$1, %rsi, %rcx
	shldq	$1, %r8, %rsi
	shrq	$63, %r10
	movabsq	$-4294967296, %r13              ## imm = 0xFFFFFFFF00000000
	movq	%rsi, %rdx
	addq	%r13, %rdx
	movl	$0, %r11d
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	%r11, %rdi
	addq	%rcx, %rdi
	adcq	$0, %r11
	sarq	$63, %r11
	movq	%rax, %r9
	addq	%r11, %r9
	adcq	$0, %r11
	movl	$4294967295, %ebx               ## imm = 0xFFFFFFFF
	addq	%rbx, %r9
	movl	$4294967295, %r12d              ## imm = 0xFFFFFFFF
	adcq	$-1, %r11
	sarq	$63, %r11
	addq	%r11, %r10
	adcq	$0, %r11
	movq	%r11, %r10
	sarq	$63, %r10
	xorl	%ebx, %ebx
	testq	%r11, %r11
	setns	%bl
	leaq	(%rbx,%r8,2), %r8
	movq	%r10, %r11
	notq	%r11
	andq	%r10, %rsi
	andq	%r11, %rdx
	orq	%rsi, %rdx
	andq	%r10, %rcx
	andq	%r11, %rdi
	orq	%rcx, %rdi
	andq	%rax, %r10
	andq	%r9, %r11
	orq	%r10, %r11
	movq	%r8, -320(%rbp)
	movq	%rdx, -312(%rbp)
	movq	%rdi, -304(%rbp)
	movq	%r11, -296(%rbp)
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movaps	80(%rbp), %xmm2
	movaps	96(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-288(%rbp), %rdi
	callq	_mk_fn92
	movq	-288(%rbp), %rsi
	movq	-280(%rbp), %rdx
	movq	-272(%rbp), %rcx
	movq	-264(%rbp), %r8
	movq	%r8, %rax
	shldq	$1, %rcx, %rax
	shldq	$1, %rdx, %rcx
	shldq	$1, %rsi, %rdx
	shrq	$63, %r8
	movq	%rdx, %r14
	addq	%r13, %r14
	movl	$0, %r9d
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %rbx
	addq	%rcx, %rbx
	adcq	$0, %r9
	sarq	$63, %r9
	movq	%rax, %rdi
	addq	%r9, %rdi
	adcq	$0, %r9
	addq	%r12, %rdi
	adcq	$-1, %r9
	sarq	$63, %r9
	addq	%r9, %r8
	adcq	$0, %r9
	movq	%r9, %r8
	sarq	$63, %r8
	movq	%r8, %r15
	notq	%r15
	xorl	%r10d, %r10d
	testq	%r9, %r9
	setns	%r10b
	leaq	(%r10,%rsi,2), %r12
	andq	%r8, %rdx
	andq	%r15, %r14
	orq	%rdx, %r14
	andq	%r8, %rcx
	andq	%r15, %rbx
	orq	%rcx, %rbx
	andq	%rax, %r8
	andq	%rdi, %r15
	orq	%r8, %r15
	movq	%r12, -288(%rbp)
	movq	%r14, -280(%rbp)
	movq	%rbx, -272(%rbp)
	movq	%r15, -264(%rbp)
	movups	-480(%rbp), %xmm0
	movups	-464(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	l_constinit.85+16(%rip), %xmm0
	movups	%xmm0, 16(%rsp)
	movups	l_constinit.85(%rip), %xmm0
	movups	%xmm0, (%rsp)
	leaq	-216(%rbp), %rdi
	callq	_mk_fn92
	movq	-216(%rbp), %rcx
	movq	-208(%rbp), %rdi
	movq	-200(%rbp), %rdx
	movq	-192(%rbp), %rax
	subq	%r12, %rcx
	movl	$0, %esi
	sbbq	%rsi, %rsi
	subq	%r14, %rdi
	movl	$0, %r8d
	sbbq	%r8, %r8
	addq	%rsi, %rdi
	adcq	%rsi, %r8
	sarq	$63, %r8
	subq	%rbx, %rdx
	movl	$0, %esi
	sbbq	%rsi, %rsi
	addq	%r8, %rdx
	adcq	%r8, %rsi
	sarq	$63, %rsi
	subq	%r15, %rax
	movl	$0, %r8d
	sbbq	%r8, %r8
	addq	%rsi, %rax
	adcq	%rsi, %r8
	sarq	$63, %r8
	movabsq	$-4294967295, %r9               ## imm = 0xFFFFFFFF00000001
	movq	%r8, %rsi
	andq	%r9, %rsi
	addq	%r8, %rcx
	movl	%r8d, %r8d
	adcq	%rdi, %r8
	adcq	$0, %rdx
	adcq	%rax, %rsi
	movq	%r8, %r11
	shldq	$1, %rcx, %r11
	movq	%rdx, %rdi
	shldq	$1, %r8, %rdi
	movq	%rsi, %r15
	shrq	$63, %r15
	movq	%rsi, %r10
	shldq	$1, %rdx, %r10
	movq	%r11, %rax
	addq	%r13, %rax
	movl	$0, %ebx
	adcq	$-1, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r9
	addq	%rdi, %r9
	adcq	$0, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r14
	addq	%r10, %r14
	adcq	$0, %rbx
	movl	$4294967295, %r12d              ## imm = 0xFFFFFFFF
	addq	%r12, %r14
	movl	$4294967295, %r13d              ## imm = 0xFFFFFFFF
	adcq	$-1, %rbx
	sarq	$63, %rbx
	addq	%rbx, %r15
	adcq	$0, %rbx
	movq	%rbx, %r15
	sarq	$63, %r15
	xorl	%r12d, %r12d
	testq	%rbx, %rbx
	movq	%r15, %rbx
	notq	%rbx
	setns	%r12b
	andq	%r15, %r11
	andq	%rbx, %rax
	orq	%r11, %rax
	andq	%r15, %rdi
	andq	%rbx, %r9
	orq	%rdi, %r9
	andq	%r10, %r15
	andq	%r14, %rbx
	orq	%r15, %rbx
	leaq	(%rcx,%rcx,2), %r10
	addq	%r12, %r10
	xorl	%edi, %edi
	addq	%r8, %rax
	setb	%dil
	xorl	%r8d, %r8d
	addq	%rdx, %r9
	setb	%r8b
	xorl	%r14d, %r14d
	addq	%rsi, %rbx
	setb	%r14b
	movq	%r10, %rdx
	addq	$1, %rdx
	movq	%rdx, %r15
	movl	$0, %edx
	adcq	$-1, %rdx
	sarq	$63, %rdx
	cmpq	%rcx, %r10
	adcq	$0, %rax
	adcq	%r9, %rdi
	adcq	%rbx, %r8
	setb	%r11b
	movq	%rdx, %rcx
	addq	%rax, %rcx
	adcq	$0, %rdx
	movabsq	$-4294967295, %rbx              ## imm = 0xFFFFFFFF00000001
	addq	%rbx, %rcx
	adcq	$-1, %rdx
	sarq	$63, %rdx
	movq	%rdx, %rsi
	addq	%rdi, %rsi
	adcq	$0, %rdx
	sarq	$63, %rdx
	movq	%rdx, %r9
	addq	%r8, %r9
	adcq	$0, %rdx
	addq	%r13, %r9
	adcq	$-1, %rdx
	sarq	$63, %rdx
	addb	$255, %r11b
	adcq	%rdx, %r14
	adcq	$0, %rdx
	movq	%rdx, %r11
	sarq	$63, %r11
	movq	%r11, %r14
	notq	%r14
	testq	%rdx, %rdx
	movq	%r15, %rdx
	cmovsq	%r10, %rdx
	movq	%rdx, -184(%rbp)                ## 8-byte Spill
	andq	%r11, %rax
	andq	%r14, %rcx
	orq	%rax, %rcx
	andq	%r11, %rdi
	andq	%r14, %rsi
	orq	%rdi, %rsi
	andq	%r8, %r11
	andq	%r9, %r14
	orq	%r11, %r14
	movq	-256(%rbp), %r15
	movq	-248(%rbp), %r12
	movq	%rdx, %rax
	addq	%r15, %rax
	movq	%rax, %r10
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movq	%rcx, %r9
	adcq	%r12, %r9
	movq	-240(%rbp), %r13
	movq	%rsi, %rax
	adcq	%r13, %rax
	movq	%rax, %rdi
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	movq	-232(%rbp), %rdx
	movq	%r14, %rax
	adcq	%rdx, %rax
	movq	%rax, %r11
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	setb	%r8b
	movq	%r10, %rax
	addq	$1, %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movl	$0, %r10d
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	%r10, %rax
	addq	%r9, %rax
	adcq	$0, %r10
	addq	%rbx, %rax
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	%r10, %rbx
	addq	%rdi, %rbx
	adcq	$0, %r10
	sarq	$63, %r10
	movq	%r10, %rdi
	addq	%r11, %rdi
	adcq	$0, %r10
	movl	$4294967295, %r11d              ## imm = 0xFFFFFFFF
	addq	%r11, %rdi
	adcq	$-1, %r10
	sarq	$63, %r10
	addb	$255, %r8b
	movq	%r10, %r8
	adcq	$0, %r8
	adcq	$0, %r10
	subq	-184(%rbp), %r15                ## 8-byte Folded Reload
	movl	$0, %r8d
	sbbq	%r8, %r8
	subq	%rcx, %r12
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%r8, %r12
	adcq	%r8, %rcx
	sarq	$63, %rcx
	subq	%rsi, %r13
	movl	$0, %esi
	sbbq	%rsi, %rsi
	addq	%rcx, %r13
	adcq	%rcx, %rsi
	sarq	$63, %rsi
	subq	%r14, %rdx
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%rsi, %rdx
	adcq	%rsi, %rcx
	sarq	$63, %rcx
	movq	%rcx, %rsi
	movabsq	$-4294967295, %r8               ## imm = 0xFFFFFFFF00000001
	andq	%r8, %rsi
	addq	%rcx, %r15
	movl	%ecx, %ecx
	adcq	%r12, %rcx
	adcq	$0, %r13
	adcq	%rdx, %rsi
	movq	%r15, -216(%rbp)
	movq	%rcx, -208(%rbp)
	movq	%r13, -200(%rbp)
	movq	%r10, %rcx
	sarq	$63, %rcx
	testq	%r10, %r10
	movq	-80(%rbp), %r8                  ## 8-byte Reload
	cmovsq	-88(%rbp), %r8                  ## 8-byte Folded Reload
	movq	%rsi, -192(%rbp)
	movq	%rcx, %rdx
	notq	%rdx
	andq	%rcx, %r9
	andq	%rdx, %rax
	orq	%r9, %rax
	movq	-72(%rbp), %rsi                 ## 8-byte Reload
	andq	%rcx, %rsi
	andq	%rdx, %rbx
	orq	%rsi, %rbx
	andq	-48(%rbp), %rcx                 ## 8-byte Folded Reload
	andq	%rdi, %rdx
	orq	%rcx, %rdx
	movq	%r8, -544(%rbp)
	movq	%rax, -536(%rbp)
	movq	%rbx, -528(%rbp)
	movq	%rdx, -520(%rbp)
	movups	-216(%rbp), %xmm0
	movups	-200(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-544(%rbp), %xmm0
	movups	-528(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-120(%rbp), %rdi
	callq	_mk_fn92
	movq	-120(%rbp), %rax
	movq	%rax, -424(%rbp)                ## 8-byte Spill
	movq	-112(%rbp), %rax
	movq	%rax, -432(%rbp)                ## 8-byte Spill
	movq	-104(%rbp), %rax
	movq	%rax, -440(%rbp)                ## 8-byte Spill
	movq	-96(%rbp), %rax
	movq	%rax, -184(%rbp)                ## 8-byte Spill
	movups	-320(%rbp), %xmm0
	movups	-304(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-216(%rbp), %xmm0
	movups	-200(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-120(%rbp), %rdi
	callq	_mk_fn92
	movq	-480(%rbp), %rcx
	movq	-472(%rbp), %rsi
	movq	-464(%rbp), %r10
	movq	-456(%rbp), %r8
	movq	%rsi, %rbx
	shldq	$1, %rcx, %rbx
	movq	%r10, %rdx
	shldq	$1, %rsi, %rdx
	movq	%r8, %r15
	shrq	$63, %r15
	movq	%r8, %r9
	shldq	$1, %r10, %r9
	movq	%rbx, %rax
	movabsq	$-4294967296, %rdi              ## imm = 0xFFFFFFFF00000000
	addq	%rdi, %rax
	movl	$0, %r11d
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	%r11, %rdi
	addq	%rdx, %rdi
	adcq	$0, %r11
	sarq	$63, %r11
	movq	%r9, %r14
	addq	%r11, %r14
	adcq	$0, %r11
	movl	$4294967295, %r12d              ## imm = 0xFFFFFFFF
	addq	%r12, %r14
	adcq	$-1, %r11
	sarq	$63, %r11
	addq	%r11, %r15
	adcq	$0, %r11
	movq	%r11, %r15
	sarq	$63, %r15
	xorl	%r12d, %r12d
	testq	%r11, %r11
	movq	%r15, %r11
	notq	%r11
	setns	%r12b
	andq	%r15, %rbx
	andq	%r11, %rax
	orq	%rbx, %rax
	andq	%r15, %rdx
	andq	%r11, %rdi
	orq	%rdx, %rdi
	andq	%r9, %r15
	andq	%r14, %r11
	orq	%r15, %r11
	leaq	(%rcx,%rcx,2), %r9
	addq	%r12, %r9
	xorl	%edx, %edx
	addq	%rsi, %rax
	setb	%dl
	xorl	%esi, %esi
	addq	%r10, %rdi
	setb	%sil
	xorl	%r10d, %r10d
	addq	%r8, %r11
	setb	%r10b
	movq	%r9, %r8
	addq	$1, %r8
	movq	%r8, %rbx
	movl	$0, %r8d
	adcq	$-1, %r8
	sarq	$63, %r8
	cmpq	%rcx, %r9
	adcq	$0, %rax
	adcq	%rdi, %rdx
	adcq	%r11, %rsi
	setb	%dil
	movq	%r8, %r15
	addq	%rax, %r15
	adcq	$0, %r8
	movabsq	$-4294967295, %r14              ## imm = 0xFFFFFFFF00000001
	addq	%r14, %r15
	adcq	$-1, %r8
	sarq	$63, %r8
	movq	%r8, %r12
	addq	%rdx, %r12
	adcq	$0, %r8
	sarq	$63, %r8
	movq	%r8, %rcx
	addq	%rsi, %rcx
	adcq	$0, %r8
	movl	$4294967295, %r11d              ## imm = 0xFFFFFFFF
	addq	%r11, %rcx
	adcq	$-1, %r8
	sarq	$63, %r8
	addb	$255, %dil
	adcq	%r8, %r10
	adcq	$0, %r8
	movq	%r8, %rdi
	sarq	$63, %rdi
	movq	%rdi, %r10
	notq	%r10
	testq	%r8, %r8
	cmovsq	%r9, %rbx
	movq	%rbx, -376(%rbp)                ## 8-byte Spill
	andq	%rdi, %rax
	andq	%r10, %r15
	orq	%rax, %r15
	movq	%r15, -384(%rbp)                ## 8-byte Spill
	andq	%rdi, %rdx
	andq	%r10, %r12
	orq	%rdx, %r12
	movq	%r12, %rax
	movq	%r12, -392(%rbp)                ## 8-byte Spill
	andq	%rsi, %rdi
	andq	%rcx, %r10
	orq	%rdi, %r10
	movq	%r10, -400(%rbp)                ## 8-byte Spill
	addq	-128(%rbp), %rbx                ## 8-byte Folded Reload
	movq	%rbx, -48(%rbp)                 ## 8-byte Spill
	movq	%r15, %r12
	adcq	-224(%rbp), %r12                ## 8-byte Folded Reload
	adcq	-56(%rbp), %rax                 ## 8-byte Folded Reload
	movq	%rax, %rdx
	movq	%rax, -168(%rbp)                ## 8-byte Spill
	adcq	-64(%rbp), %r10                 ## 8-byte Folded Reload
	movq	%r10, -176(%rbp)                ## 8-byte Spill
	setb	%al
	movq	%rbx, %rcx
	addq	$1, %rcx
	movq	%rcx, -72(%rbp)                 ## 8-byte Spill
	movl	$0, %r15d
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%r15, %rbx
	addq	%r12, %rbx
	adcq	$0, %r15
	addq	%r14, %rbx
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%r15, %r14
	addq	%rdx, %r14
	adcq	$0, %r15
	sarq	$63, %r15
	movq	%r15, %r13
	addq	%r10, %r13
	adcq	$0, %r15
	addq	%r11, %r13
	adcq	$-1, %r15
	sarq	$63, %r15
	addb	$255, %al
	movq	%r15, %rax
	adcq	$0, %rax
	adcq	$0, %r15
	movq	-120(%rbp), %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movq	-112(%rbp), %rax
	movq	%rax, -408(%rbp)                ## 8-byte Spill
	movq	-104(%rbp), %rax
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movq	-96(%rbp), %rax
	movq	%rax, -416(%rbp)                ## 8-byte Spill
	movups	l_constinit.85(%rip), %xmm0
	movups	%xmm0, (%rsp)
	movups	l_constinit.85+16(%rip), %xmm0
	movups	%xmm0, 16(%rsp)
	movups	-288(%rbp), %xmm0
	movups	-272(%rbp), %xmm1
	movups	%xmm0, 32(%rsp)
	movups	%xmm1, 48(%rsp)
	leaq	-120(%rbp), %rdi
	callq	_mk_fn92
	movq	%r15, %rax
	sarq	$63, %rax
	testq	%r15, %r15
	movq	-72(%rbp), %rdx                 ## 8-byte Reload
	cmovsq	-48(%rbp), %rdx                 ## 8-byte Folded Reload
	movq	%rax, %rcx
	notq	%rcx
	andq	%rax, %r12
	andq	%rcx, %rbx
	orq	%r12, %rbx
	movq	-168(%rbp), %rsi                ## 8-byte Reload
	andq	%rax, %rsi
	andq	%rcx, %r14
	orq	%rsi, %r14
	andq	-176(%rbp), %rax                ## 8-byte Folded Reload
	andq	%r13, %rcx
	orq	%rax, %rcx
	movq	-120(%rbp), %rax
	subq	%rdx, %rax
	movq	%rax, %r9
	movl	$0, %eax
	sbbq	%rax, %rax
	movq	-112(%rbp), %rsi
	subq	%rbx, %rsi
	movl	$0, %edx
	sbbq	%rdx, %rdx
	addq	%rax, %rsi
	adcq	%rax, %rdx
	sarq	$63, %rdx
	movq	-104(%rbp), %rax
	subq	%r14, %rax
	movl	$0, %edi
	sbbq	%rdi, %rdi
	addq	%rdx, %rax
	adcq	%rdx, %rdi
	sarq	$63, %rdi
	movq	-96(%rbp), %r8
	subq	%rcx, %r8
	movl	$0, %edx
	sbbq	%rdx, %rdx
	addq	%rdi, %r8
	adcq	%rdi, %rdx
	sarq	$63, %rdx
	movq	%rdx, %rcx
	movabsq	$-4294967295, %rdi              ## imm = 0xFFFFFFFF00000001
	andq	%rdi, %rcx
	addq	%rdx, %r9
	movl	%edx, %edx
	adcq	%rsi, %rdx
	adcq	$0, %rax
	adcq	%r8, %rcx
	movq	%rdx, %r11
	shldq	$1, %r9, %r11
	movq	%r9, %r14
	movq	%r9, -360(%rbp)                 ## 8-byte Spill
	movq	%rax, %rdi
	shldq	$1, %rdx, %rdi
	movq	%rcx, %rbx
	shrq	$63, %rbx
	movq	%rcx, %r8
	shldq	$1, %rax, %r8
	movq	%r11, %r13
	movabsq	$-4294967296, %rsi              ## imm = 0xFFFFFFFF00000000
	addq	%rsi, %r13
	movl	$0, %r9d
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %r12
	addq	%rdi, %r12
	adcq	$0, %r9
	sarq	$63, %r9
	movq	%r9, %rsi
	addq	%r8, %rsi
	adcq	$0, %r9
	movl	$4294967295, %r10d              ## imm = 0xFFFFFFFF
	addq	%r10, %rsi
	adcq	$-1, %r9
	sarq	$63, %r9
	addq	%r9, %rbx
	adcq	$0, %r9
	movq	%r9, %rbx
	sarq	$63, %rbx
	xorl	%r15d, %r15d
	testq	%r9, %r9
	movq	%rbx, %r10
	notq	%r10
	setns	%r15b
	andq	%rbx, %r11
	andq	%r10, %r13
	orq	%r11, %r13
	andq	%rbx, %rdi
	andq	%r10, %r12
	orq	%rdi, %r12
	andq	%r8, %rbx
	andq	%rsi, %r10
	orq	%rbx, %r10
	leaq	(%r14,%r14,2), %rsi
	addq	%r15, %rsi
	movq	%rsi, -72(%rbp)                 ## 8-byte Spill
	xorl	%esi, %esi
	addq	%rdx, %r13
	setb	%sil
	movq	%rsi, -48(%rbp)                 ## 8-byte Spill
	xorl	%edx, %edx
	addq	%rax, %r12
	setb	%dl
	movq	%rdx, -168(%rbp)                ## 8-byte Spill
	xorl	%eax, %eax
	addq	%rcx, %r10
	setb	%al
	movq	%rax, -176(%rbp)                ## 8-byte Spill
	movq	-224(%rbp), %r14                ## 8-byte Reload
	movq	%r14, %r11
	movq	-128(%rbp), %r9                 ## 8-byte Reload
	shldq	$1, %r9, %r11
	movq	-56(%rbp), %rcx                 ## 8-byte Reload
	movq	%rcx, %r8
	shldq	$1, %r14, %r8
	movq	-64(%rbp), %rdi                 ## 8-byte Reload
	movq	%rdi, %rdx
	shldq	$1, %rcx, %rdx
	shrq	$63, %rdi
	movq	%r11, %rbx
	movabsq	$-4294967296, %rax              ## imm = 0xFFFFFFFF00000000
	addq	%rax, %rbx
	movl	$0, %ecx
	adcq	$-1, %rcx
	sarq	$63, %rcx
	movq	%rcx, %rax
	addq	%r8, %rax
	adcq	$0, %rcx
	sarq	$63, %rcx
	movq	%rdx, %rsi
	addq	%rcx, %rsi
	adcq	$0, %rcx
	movl	$4294967295, %r15d              ## imm = 0xFFFFFFFF
	addq	%r15, %rsi
	adcq	$-1, %rcx
	sarq	$63, %rcx
	addq	%rcx, %rdi
	adcq	$0, %rcx
	movq	%rcx, %rdi
	sarq	$63, %rdi
	xorl	%r15d, %r15d
	testq	%rcx, %rcx
	movq	%rdi, %rcx
	notq	%rcx
	setns	%r15b
	andq	%rdi, %r11
	andq	%rcx, %rbx
	orq	%r11, %rbx
	andq	%rdi, %r8
	andq	%rcx, %rax
	orq	%r8, %rax
	andq	%rdx, %rdi
	andq	%rsi, %rcx
	orq	%rdi, %rcx
	leaq	(%r9,%r9,2), %rsi
	addq	%r15, %rsi
	movq	%rsi, %r8
	movq	%rsi, -368(%rbp)                ## 8-byte Spill
	xorl	%r15d, %r15d
	addq	%r14, %rbx
	setb	%r15b
	xorl	%esi, %esi
	addq	-56(%rbp), %rax                 ## 8-byte Folded Reload
	setb	%sil
	movq	%rsi, %rdi
	xorl	%r14d, %r14d
	addq	-64(%rbp), %rcx                 ## 8-byte Folded Reload
	setb	%r14b
	movq	%r8, %rsi
	addq	$1, %rsi
	movq	%rsi, -64(%rbp)                 ## 8-byte Spill
	movl	$0, %r11d
	adcq	$-1, %r11
	sarq	$63, %r11
	cmpq	%r9, %r8
	adcq	$0, %rbx
	adcq	%rax, %r15
	adcq	%rcx, %rdi
	movq	%rdi, -56(%rbp)                 ## 8-byte Spill
	setb	%al
	movq	%r11, %r9
	addq	%rbx, %r9
	adcq	$0, %r11
	movabsq	$-4294967295, %rsi              ## imm = 0xFFFFFFFF00000001
	addq	%rsi, %r9
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	%r11, %r8
	addq	%r15, %r8
	adcq	$0, %r11
	sarq	$63, %r11
	movq	%r11, %rcx
	addq	%rdi, %rcx
	adcq	$0, %r11
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	addq	%rdx, %rcx
	movq	%rcx, -128(%rbp)                ## 8-byte Spill
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	-72(%rbp), %rcx                 ## 8-byte Reload
	cmpq	-360(%rbp), %rcx                ## 8-byte Folded Reload
	adcq	$0, %r13
	movq	-48(%rbp), %rdx                 ## 8-byte Reload
	adcq	%r12, %rdx
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	movq	-168(%rbp), %rdi                ## 8-byte Reload
	adcq	%r10, %rdi
	setb	%r10b
	addb	$255, %al
	adcq	%r11, %r14
	adcq	$0, %r11
	movq	%rcx, %r14
	addq	$1, %r14
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rcx
	addq	%r13, %rcx
	adcq	$0, %rax
	addq	%rsi, %rcx
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %r12
	addq	%rdx, %r12
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rax, %rsi
	addq	%rdi, %rsi
	adcq	$0, %rax
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	addq	%rdx, %rsi
	adcq	$-1, %rax
	sarq	$63, %rax
	addb	$255, %r10b
	adcq	%rax, -176(%rbp)                ## 8-byte Folded Spill
	adcq	$0, %rax
	movq	%rax, %r10
	sarq	$63, %r10
	testq	%rax, %rax
	cmovsq	-72(%rbp), %r14                 ## 8-byte Folded Reload
	movq	%r10, %rdx
	notq	%rdx
	andq	%r10, %r13
	andq	%rdx, %rcx
	orq	%r13, %rcx
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	andq	%r10, %rax
	andq	%rdx, %r12
	orq	%rax, %r12
	andq	%rdi, %r10
	andq	%rsi, %rdx
	orq	%r10, %rdx
	movq	%r14, -120(%rbp)
	movq	%r11, %rsi
	sarq	$63, %rsi
	testq	%r11, %r11
	movq	-64(%rbp), %rdi                 ## 8-byte Reload
	cmovsq	-368(%rbp), %rdi                ## 8-byte Folded Reload
	movq	%rcx, -112(%rbp)
	movq	%rsi, %rax
	notq	%rax
	andq	%rsi, %rbx
	andq	%rax, %r9
	orq	%rbx, %r9
	andq	%rsi, %r15
	andq	%rax, %r8
	orq	%r15, %r8
	andq	-56(%rbp), %rsi                 ## 8-byte Folded Reload
	andq	-128(%rbp), %rax                ## 8-byte Folded Reload
	orq	%rsi, %rax
	subq	-376(%rbp), %rdi                ## 8-byte Folded Reload
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	subq	-384(%rbp), %r9                 ## 8-byte Folded Reload
	movl	$0, %esi
	sbbq	%rsi, %rsi
	addq	%rcx, %r9
	adcq	%rcx, %rsi
	sarq	$63, %rsi
	subq	-392(%rbp), %r8                 ## 8-byte Folded Reload
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%rsi, %r8
	adcq	%rsi, %rcx
	sarq	$63, %rcx
	subq	-400(%rbp), %rax                ## 8-byte Folded Reload
	movl	$0, %esi
	sbbq	%rsi, %rsi
	movq	%r12, -104(%rbp)
	addq	%rcx, %rax
	adcq	%rcx, %rsi
	movq	%rdx, -96(%rbp)
	sarq	$63, %rsi
	movq	%rsi, %rcx
	movabsq	$-4294967295, %r14              ## imm = 0xFFFFFFFF00000001
	andq	%r14, %rcx
	addq	%rsi, %rdi
	movl	%esi, %edx
	adcq	%r9, %rdx
	adcq	$0, %r8
	adcq	%rax, %rcx
	movq	%rdi, -512(%rbp)
	movq	%rdx, -504(%rbp)
	movq	%r8, -496(%rbp)
	movq	%rcx, -488(%rbp)
	movups	-120(%rbp), %xmm0
	movups	-104(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-512(%rbp), %xmm0
	movups	-496(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-160(%rbp), %rdi
	callq	_mk_fn92
	movq	-424(%rbp), %r9                 ## 8-byte Reload
	addq	-160(%rbp), %r9
	movq	-432(%rbp), %r8                 ## 8-byte Reload
	adcq	-152(%rbp), %r8
	movq	-440(%rbp), %rdi                ## 8-byte Reload
	adcq	-144(%rbp), %rdi
	movq	-184(%rbp), %rsi                ## 8-byte Reload
	adcq	-136(%rbp), %rsi
	setb	%dl
	movq	%r9, %rax
	addq	$1, %rax
	movq	%rax, %r10
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %r12
	addq	%r8, %r12
	adcq	$0, %rax
	addq	%r14, %r12
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %r11
	addq	%rdi, %r11
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rax, %rcx
	addq	%rsi, %rcx
	adcq	$0, %rax
	movl	$4294967295, %ebx               ## imm = 0xFFFFFFFF
	addq	%rbx, %rcx
	adcq	$-1, %rax
	sarq	$63, %rax
	addb	$255, %dl
	movq	%rax, %rdx
	adcq	$0, %rdx
	adcq	$0, %rax
	movq	%rax, %rdx
	sarq	$63, %rdx
	movq	%rdx, %r13
	notq	%r13
	testq	%rax, %rax
	cmovsq	%r9, %r10
	movq	%r10, -64(%rbp)                 ## 8-byte Spill
	andq	%rdx, %r8
	andq	%r13, %r12
	orq	%r8, %r12
	movq	%rdi, %rax
	andq	%rdx, %rax
	andq	%r13, %r11
	orq	%rax, %r11
	movq	%r11, -56(%rbp)                 ## 8-byte Spill
	andq	%rsi, %rdx
	andq	%rcx, %r13
	orq	%rdx, %r13
	movaps	48(%rbp), %xmm0
	movaps	64(%rbp), %xmm1
	movaps	80(%rbp), %xmm2
	movaps	96(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-160(%rbp), %rdi
	callq	_mk_fn92
	movq	-160(%rbp), %r8
	movq	-152(%rbp), %rsi
	movq	-144(%rbp), %rcx
	movq	-136(%rbp), %r10
	movq	%r10, %rax
	shldq	$1, %rcx, %rax
	shldq	$1, %rsi, %rcx
	shldq	$1, %r8, %rsi
	shrq	$63, %r10
	movq	%rsi, %rdx
	movabsq	$-4294967296, %rdi              ## imm = 0xFFFFFFFF00000000
	addq	%rdi, %rdx
	movl	$0, %r11d
	adcq	$-1, %r11
	sarq	$63, %r11
	movq	%r11, %rdi
	addq	%rcx, %rdi
	adcq	$0, %r11
	sarq	$63, %r11
	movq	%rax, %r9
	addq	%r11, %r9
	adcq	$0, %r11
	addq	%rbx, %r9
	adcq	$-1, %r11
	sarq	$63, %r11
	addq	%r11, %r10
	adcq	$0, %r11
	movq	%r11, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r10
	notq	%r10
	xorl	%r15d, %r15d
	testq	%r11, %r11
	setns	%r15b
	leaq	(%r15,%r8,2), %r8
	andq	%rbx, %rsi
	andq	%r10, %rdx
	orq	%rsi, %rdx
	andq	%rbx, %rcx
	andq	%r10, %rdi
	orq	%rcx, %rdi
	andq	%rax, %rbx
	andq	%r9, %r10
	orq	%rbx, %r10
	movq	%r8, -160(%rbp)
	movq	%rdx, -152(%rbp)
	movq	%rdi, -144(%rbp)
	movq	%r10, -136(%rbp)
	movups	-160(%rbp), %xmm0
	movups	-144(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-120(%rbp), %xmm0
	movups	-104(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-352(%rbp), %rdi
	callq	_mk_fn92
	movq	-80(%rbp), %rsi                 ## 8-byte Reload
	subq	-352(%rbp), %rsi
	movl	$0, %eax
	sbbq	%rax, %rax
	movq	-408(%rbp), %rdi                ## 8-byte Reload
	subq	-344(%rbp), %rdi
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%rax, %rdi
	adcq	%rax, %rcx
	sarq	$63, %rcx
	movq	-88(%rbp), %rdx                 ## 8-byte Reload
	subq	-336(%rbp), %rdx
	movl	$0, %eax
	sbbq	%rax, %rax
	addq	%rcx, %rdx
	movq	%rdx, %r8
	adcq	%rcx, %rax
	sarq	$63, %rax
	movq	-416(%rbp), %rdx                ## 8-byte Reload
	subq	-328(%rbp), %rdx
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%rax, %rdx
	adcq	%rax, %rcx
	sarq	$63, %rcx
	movq	%r14, %rax
	andq	%rcx, %rax
	addq	%rcx, %rsi
	movq	%rsi, -80(%rbp)                 ## 8-byte Spill
	movl	%ecx, %r15d
	adcq	%rdi, %r15
	adcq	$0, %r8
	movq	%r8, -88(%rbp)                  ## 8-byte Spill
	adcq	%rdx, %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movups	-256(%rbp), %xmm0
	movups	-240(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-160(%rbp), %xmm0
	movups	-144(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-352(%rbp), %rdi
	callq	_mk_fn92
	movq	-336(%rbp), %rsi
	movq	-328(%rbp), %rcx
	movq	%rcx, %rbx
	shldq	$1, %rsi, %rbx
	movq	-344(%rbp), %r9
	shldq	$1, %r9, %rsi
	movq	-352(%rbp), %r14
	shldq	$1, %r14, %r9
	shrq	$63, %rcx
	movq	%r9, %rdx
	movabsq	$-4294967296, %rax              ## imm = 0xFFFFFFFF00000000
	addq	%rax, %rdx
	movl	$0, %r8d
	adcq	$-1, %r8
	sarq	$63, %r8
	movq	%r8, %rax
	addq	%rsi, %rax
	adcq	$0, %r8
	sarq	$63, %r8
	movq	%rbx, %r10
	addq	%r8, %r10
	adcq	$0, %r8
	movl	$4294967295, %edi               ## imm = 0xFFFFFFFF
	addq	%rdi, %r10
	adcq	$-1, %r8
	sarq	$63, %r8
	addq	%r8, %rcx
	adcq	$0, %r8
	movq	%r8, %r11
	sarq	$63, %r11
	xorl	%edi, %edi
	testq	%r8, %r8
	movq	%r11, %rcx
	notq	%rcx
	setns	%dil
	andq	%r11, %r9
	andq	%rcx, %rdx
	orq	%r9, %rdx
	andq	%r11, %rsi
	andq	%rcx, %rax
	orq	%rsi, %rax
	andq	%rbx, %r11
	andq	%r10, %rcx
	leaq	(%rdi,%r14,2), %r9
	leaq	(%r14,%r14), %rsi
	shrdq	$63, %rdx, %rsi
	orq	%r11, %rcx
	shrdq	$63, %rax, %rdx
	movq	%rcx, %r8
	shldq	$1, %rax, %rcx
	shrq	$63, %r8
	movabsq	$-4294967296, %r11              ## imm = 0xFFFFFFFF00000000
	addq	%rsi, %r11
	movl	$0, %ebx
	adcq	$-1, %rbx
	sarq	$63, %rbx
	movq	%rbx, %rax
	addq	%rdx, %rax
	adcq	$0, %rbx
	sarq	$63, %rbx
	movq	%rcx, %rdi
	addq	%rbx, %rdi
	adcq	$0, %rbx
	movl	$4294967295, %r10d              ## imm = 0xFFFFFFFF
	addq	%r10, %rdi
	adcq	$-1, %rbx
	sarq	$63, %rbx
	addq	%rbx, %r8
	adcq	$0, %rbx
	movq	%rbx, %r10
	sarq	$63, %r10
	xorl	%r8d, %r8d
	testq	%rbx, %rbx
	setns	%r8b
	leaq	(%r8,%r9,2), %r9
	movq	%r10, %r8
	notq	%r8
	andq	%r10, %rsi
	andq	%r8, %r11
	orq	%rsi, %r11
	andq	%r10, %rdx
	andq	%r8, %rax
	orq	%rdx, %rax
	andq	%rcx, %r10
	andq	%rdi, %r8
	orq	%r10, %r8
	movq	-448(%rbp), %rcx                ## 8-byte Reload
	movq	-80(%rbp), %rdx                 ## 8-byte Reload
	movq	%rdx, (%rcx)
	movq	%r15, 8(%rcx)
	movq	-88(%rbp), %rdx                 ## 8-byte Reload
	movq	%rdx, 16(%rcx)
	movq	-48(%rbp), %rdx                 ## 8-byte Reload
	movq	%rdx, 24(%rcx)
	movq	-64(%rbp), %rdx                 ## 8-byte Reload
	movq	%rdx, 32(%rcx)
	movq	%r12, 40(%rcx)
	movq	-56(%rbp), %rdx                 ## 8-byte Reload
	movq	%rdx, 48(%rcx)
	movq	%r13, 56(%rcx)
	movq	%r9, 64(%rcx)
	movq	%r11, 72(%rcx)
	movq	%rax, 80(%rcx)
	movq	%r8, 88(%rcx)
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
	.p2align	4                               ## -- Begin function mk_fn108
_mk_fn108:                              ## @mk_fn108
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
	subq	$872, %rsp                      ## imm = 0x368
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, -584(%rbp)                ## 8-byte Spill
	movaps	112(%rbp), %xmm0
	movaps	128(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-296(%rbp), %rdi
	callq	_mk_fn92
	movq	-296(%rbp), %rax
	movq	%rax, -224(%rbp)                ## 8-byte Spill
	movq	-288(%rbp), %rax
	movq	%rax, -128(%rbp)                ## 8-byte Spill
	movq	-280(%rbp), %rax
	movq	%rax, -136(%rbp)                ## 8-byte Spill
	movq	-272(%rbp), %rax
	movq	%rax, -168(%rbp)                ## 8-byte Spill
	movaps	144(%rbp), %xmm0
	movaps	160(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movaps	48(%rbp), %xmm0
	movaps	64(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-296(%rbp), %rdi
	callq	_mk_fn92
	movq	-296(%rbp), %rax
	movq	%rax, -200(%rbp)                ## 8-byte Spill
	movq	-288(%rbp), %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movq	-280(%rbp), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movq	-272(%rbp), %rax
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movaps	176(%rbp), %xmm0
	movaps	192(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movaps	80(%rbp), %xmm0
	movaps	96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-296(%rbp), %rdi
	callq	_mk_fn92
	movq	112(%rbp), %rsi
	movq	%rsi, -384(%rbp)                ## 8-byte Spill
	movq	120(%rbp), %rdx
	movq	%rdx, -392(%rbp)                ## 8-byte Spill
	movq	128(%rbp), %rcx
	movq	%rcx, -376(%rbp)                ## 8-byte Spill
	movq	136(%rbp), %rax
	movq	%rax, -368(%rbp)                ## 8-byte Spill
	movq	144(%rbp), %rdi
	movq	%rdi, -112(%rbp)                ## 8-byte Spill
	movq	152(%rbp), %r11
	movq	%r11, -192(%rbp)                ## 8-byte Spill
	addq	%rsi, %rdi
	movq	%rdi, -104(%rbp)                ## 8-byte Spill
	adcq	%rdx, %r11
	movq	%r11, -56(%rbp)                 ## 8-byte Spill
	movq	160(%rbp), %rdx
	movq	%rdx, -176(%rbp)                ## 8-byte Spill
	adcq	%rcx, %rdx
	movq	%rdx, %r8
	movq	%rdx, -88(%rbp)                 ## 8-byte Spill
	movq	168(%rbp), %rcx
	movq	%rcx, -184(%rbp)                ## 8-byte Spill
	adcq	%rax, %rcx
	movq	%rcx, %rdx
	movq	%rcx, -72(%rbp)                 ## 8-byte Spill
	setb	%al
	movq	%rdi, %rcx
	addq	$1, %rcx
	movq	%rcx, -96(%rbp)                 ## 8-byte Spill
	movl	$0, %r10d
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	%r10, %rdi
	addq	%r11, %rdi
	adcq	$0, %r10
	movabsq	$-4294967295, %rsi              ## imm = 0xFFFFFFFF00000001
	addq	%rsi, %rdi
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	%r10, %r9
	addq	%r8, %r9
	adcq	$0, %r10
	sarq	$63, %r10
	movq	%r10, %r8
	addq	%rdx, %r8
	adcq	$0, %r10
	movl	$4294967295, %ecx               ## imm = 0xFFFFFFFF
	addq	%rcx, %r8
	movq	%r8, -64(%rbp)                  ## 8-byte Spill
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	16(%rbp), %rcx
	movq	%rcx, -360(%rbp)                ## 8-byte Spill
	movq	48(%rbp), %r12
	movq	%r12, -144(%rbp)                ## 8-byte Spill
	addq	%rcx, %r12
	movq	24(%rbp), %rcx
	movq	%rcx, -352(%rbp)                ## 8-byte Spill
	movq	56(%rbp), %r15
	movq	%r15, -216(%rbp)                ## 8-byte Spill
	adcq	%rcx, %r15
	movq	32(%rbp), %rcx
	movq	%rcx, -344(%rbp)                ## 8-byte Spill
	movq	64(%rbp), %rbx
	movq	%rbx, -208(%rbp)                ## 8-byte Spill
	adcq	%rcx, %rbx
	movq	40(%rbp), %rcx
	movq	%rcx, -336(%rbp)                ## 8-byte Spill
	movq	72(%rbp), %r14
	movq	%r14, -264(%rbp)                ## 8-byte Spill
	adcq	%rcx, %r14
	setb	%r8b
	addb	$255, %al
	movq	%r10, %rax
	adcq	$0, %rax
	adcq	$0, %r10
	movq	%r12, %r13
	addq	$1, %r13
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rcx
	addq	%r15, %rcx
	adcq	$0, %rax
	addq	%rsi, %rcx
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rdx
	addq	%rbx, %rdx
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rax, %rsi
	addq	%r14, %rsi
	adcq	$0, %rax
	movl	$4294967295, %r11d              ## imm = 0xFFFFFFFF
	addq	%r11, %rsi
	adcq	$-1, %rax
	sarq	$63, %rax
	addb	$255, %r8b
	movq	%rax, %r8
	adcq	$0, %r8
	adcq	$0, %rax
	movq	%rax, %r8
	sarq	$63, %r8
	testq	%rax, %rax
	cmovsq	%r12, %r13
	movq	%r8, %rax
	notq	%rax
	andq	%r8, %r15
	andq	%rax, %rcx
	orq	%r15, %rcx
	andq	%r8, %rbx
	andq	%rax, %rdx
	orq	%rbx, %rdx
	andq	%r14, %r8
	andq	%rsi, %rax
	orq	%r8, %rax
	movq	%r13, -840(%rbp)
	movq	%rcx, -832(%rbp)
	movq	%rdx, -824(%rbp)
	movq	%r10, %rcx
	sarq	$63, %rcx
	testq	%r10, %r10
	movq	-96(%rbp), %rsi                 ## 8-byte Reload
	cmovsq	-104(%rbp), %rsi                ## 8-byte Folded Reload
	movq	%rax, -816(%rbp)
	movq	%rcx, %rax
	notq	%rax
	movq	-56(%rbp), %rdx                 ## 8-byte Reload
	andq	%rcx, %rdx
	andq	%rax, %rdi
	orq	%rdx, %rdi
	movq	-88(%rbp), %rdx                 ## 8-byte Reload
	andq	%rcx, %rdx
	andq	%rax, %r9
	orq	%rdx, %r9
	andq	-72(%rbp), %rcx                 ## 8-byte Folded Reload
	andq	-64(%rbp), %rax                 ## 8-byte Folded Reload
	orq	%rcx, %rax
	movq	%rsi, -808(%rbp)
	movq	%rdi, -800(%rbp)
	movq	%r9, -792(%rbp)
	movq	%rax, -784(%rbp)
	movups	-808(%rbp), %xmm0
	movups	-792(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-840(%rbp), %xmm0
	movups	-824(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-520(%rbp), %rdi
	callq	_mk_fn92
	movq	176(%rbp), %rsi
	movq	%rsi, -152(%rbp)                ## 8-byte Spill
	movq	184(%rbp), %rdx
	movq	%rdx, -160(%rbp)                ## 8-byte Spill
	movq	192(%rbp), %rcx
	movq	%rcx, -56(%rbp)                 ## 8-byte Spill
	movq	200(%rbp), %rax
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	movq	-112(%rbp), %rdi                ## 8-byte Reload
	addq	%rsi, %rdi
	movq	%rdi, -112(%rbp)                ## 8-byte Spill
	movq	-192(%rbp), %r8                 ## 8-byte Reload
	adcq	%rdx, %r8
	movq	%r8, -192(%rbp)                 ## 8-byte Spill
	movq	-176(%rbp), %r9                 ## 8-byte Reload
	adcq	%rcx, %r9
	movq	%r9, -176(%rbp)                 ## 8-byte Spill
	movq	-184(%rbp), %rsi                ## 8-byte Reload
	adcq	%rax, %rsi
	movq	%rsi, -184(%rbp)                ## 8-byte Spill
	setb	%cl
	addq	$1, %rdi
	movq	%rdi, -328(%rbp)                ## 8-byte Spill
	movl	$0, %edi
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rax
	addq	%r8, %rax
	adcq	$0, %rdi
	movabsq	$-4294967295, %rdx              ## imm = 0xFFFFFFFF00000001
	addq	%rdx, %rax
	movq	%rax, -312(%rbp)                ## 8-byte Spill
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rax
	addq	%r9, %rax
	movq	%rax, -320(%rbp)                ## 8-byte Spill
	adcq	$0, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rax
	addq	%rsi, %rax
	adcq	$0, %rdi
	movl	$4294967295, %r11d              ## imm = 0xFFFFFFFF
	addq	%r11, %rax
	movq	%rax, -304(%rbp)                ## 8-byte Spill
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	80(%rbp), %rax
	movq	%rax, -104(%rbp)                ## 8-byte Spill
	movq	-144(%rbp), %r9                 ## 8-byte Reload
	addq	%rax, %r9
	movq	%r9, -144(%rbp)                 ## 8-byte Spill
	movq	88(%rbp), %rax
	movq	%rax, -96(%rbp)                 ## 8-byte Spill
	movq	-216(%rbp), %r10                ## 8-byte Reload
	adcq	%rax, %r10
	movq	%r10, -216(%rbp)                ## 8-byte Spill
	movq	96(%rbp), %rax
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	movq	-208(%rbp), %r8                 ## 8-byte Reload
	adcq	%rax, %r8
	movq	%r8, -208(%rbp)                 ## 8-byte Spill
	movq	104(%rbp), %rax
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movq	-264(%rbp), %rsi                ## 8-byte Reload
	adcq	%rax, %rsi
	movq	%rsi, -264(%rbp)                ## 8-byte Spill
	setb	%al
	addb	$255, %cl
	movq	%rdi, %rcx
	adcq	$0, %rcx
	adcq	$0, %rdi
	addq	$1, %r9
	movq	%r9, -576(%rbp)                 ## 8-byte Spill
	movl	$0, %r9d
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %r15
	addq	%r10, %r15
	adcq	$0, %r9
	addq	%rdx, %r15
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %rcx
	addq	%r8, %rcx
	movq	%rcx, -560(%rbp)                ## 8-byte Spill
	adcq	$0, %r9
	sarq	$63, %r9
	movq	%r9, %rcx
	addq	%rsi, %rcx
	adcq	$0, %r9
	addq	%r11, %rcx
	movq	%rcx, -568(%rbp)                ## 8-byte Spill
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	-200(%rbp), %r10                ## 8-byte Reload
	addq	-224(%rbp), %r10                ## 8-byte Folded Reload
	movq	-80(%rbp), %r8                  ## 8-byte Reload
	adcq	-128(%rbp), %r8                 ## 8-byte Folded Reload
	movq	-48(%rbp), %r11                 ## 8-byte Reload
	adcq	-136(%rbp), %r11                ## 8-byte Folded Reload
	movq	-120(%rbp), %r14                ## 8-byte Reload
	adcq	-168(%rbp), %r14                ## 8-byte Folded Reload
	setb	%r12b
	addb	$255, %al
	movq	%r9, %rax
	adcq	$0, %rax
	adcq	$0, %r9
	movq	%r10, %rbx
	addq	$1, %rbx
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rcx
	addq	%r8, %rcx
	adcq	$0, %rax
	addq	%rdx, %rcx
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rsi
	addq	%r11, %rsi
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rax, %rdx
	addq	%r14, %rdx
	adcq	$0, %rax
	movl	$4294967295, %r13d              ## imm = 0xFFFFFFFF
	addq	%r13, %rdx
	adcq	$-1, %rax
	sarq	$63, %rax
	addb	$255, %r12b
	movq	%rax, %r12
	adcq	$0, %r12
	adcq	$0, %rax
	movq	%rax, %r12
	sarq	$63, %r12
	testq	%rax, %rax
	cmovsq	%r10, %rbx
	movq	%r12, %r10
	notq	%r10
	andq	%r12, %r8
	andq	%r10, %rcx
	orq	%r8, %rcx
	andq	%r12, %r11
	andq	%r10, %rsi
	orq	%r11, %rsi
	andq	%r14, %r12
	andq	%rdx, %r10
	orq	%r12, %r10
	movq	-520(%rbp), %rax
	subq	%rbx, %rax
	movl	$0, %r8d
	sbbq	%r8, %r8
	movq	-512(%rbp), %rdx
	subq	%rcx, %rdx
	movl	$0, %r11d
	sbbq	%r11, %r11
	addq	%r8, %rdx
	adcq	%r8, %r11
	sarq	$63, %r11
	movq	-504(%rbp), %rcx
	subq	%rsi, %rcx
	movl	$0, %esi
	sbbq	%rsi, %rsi
	addq	%r11, %rcx
	adcq	%r11, %rsi
	sarq	$63, %rsi
	movq	-496(%rbp), %r8
	subq	%r10, %r8
	movl	$0, %r10d
	sbbq	%r10, %r10
	addq	%rsi, %r8
	adcq	%rsi, %r10
	sarq	$63, %r10
	movq	%r10, %rsi
	movabsq	$-4294967295, %r13              ## imm = 0xFFFFFFFF00000001
	andq	%r13, %rsi
	addq	%r10, %rax
	movl	%r10d, %r10d
	adcq	%rdx, %r10
	adcq	$0, %rcx
	adcq	%r8, %rsi
	movq	%rax, -520(%rbp)
	movq	%r10, -512(%rbp)
	movq	%rcx, -504(%rbp)
	movq	%r9, %rcx
	sarq	$63, %rcx
	testq	%r9, %r9
	movq	-576(%rbp), %r8                 ## 8-byte Reload
	cmovsq	-144(%rbp), %r8                 ## 8-byte Folded Reload
	movq	%rsi, -496(%rbp)
	movq	%rcx, %rax
	notq	%rax
	movq	-216(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	andq	%rax, %r15
	orq	%rdx, %r15
	movq	-208(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	movq	-560(%rbp), %rsi                ## 8-byte Reload
	andq	%rax, %rsi
	orq	%rdx, %rsi
	andq	-264(%rbp), %rcx                ## 8-byte Folded Reload
	andq	-568(%rbp), %rax                ## 8-byte Folded Reload
	orq	%rcx, %rax
	movq	%r8, -776(%rbp)
	movq	%r15, -768(%rbp)
	movq	%rsi, -760(%rbp)
	movq	%rdi, %rcx
	sarq	$63, %rcx
	testq	%rdi, %rdi
	movq	-328(%rbp), %rsi                ## 8-byte Reload
	cmovsq	-112(%rbp), %rsi                ## 8-byte Folded Reload
	movq	%rax, -752(%rbp)
	movq	%rcx, %rax
	notq	%rax
	movq	-192(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	movq	-312(%rbp), %rdi                ## 8-byte Reload
	andq	%rax, %rdi
	orq	%rdx, %rdi
	movq	-176(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	movq	-320(%rbp), %r8                 ## 8-byte Reload
	andq	%rax, %r8
	orq	%rdx, %r8
	andq	-184(%rbp), %rcx                ## 8-byte Folded Reload
	andq	-304(%rbp), %rax                ## 8-byte Folded Reload
	orq	%rcx, %rax
	movq	%rsi, -744(%rbp)
	movq	%rdi, -736(%rbp)
	movq	%r8, -728(%rbp)
	movq	%rax, -720(%rbp)
	movups	-744(%rbp), %xmm0
	movups	-728(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-776(%rbp), %xmm0
	movups	-760(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-488(%rbp), %rdi
	callq	_mk_fn92
	movq	-296(%rbp), %rcx
	movq	%rcx, -112(%rbp)                ## 8-byte Spill
	addq	-224(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, %r8
	movq	%rcx, -144(%rbp)                ## 8-byte Spill
	movq	-288(%rbp), %rax
	movq	%rax, %rcx
	movq	%rax, %rbx
	movq	%rax, -192(%rbp)                ## 8-byte Spill
	adcq	-128(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, %rsi
	movq	%rcx, -208(%rbp)                ## 8-byte Spill
	movq	-280(%rbp), %r11
	movq	%r11, %rcx
	movq	%r11, -184(%rbp)                ## 8-byte Spill
	adcq	-136(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, %rdi
	movq	%rcx, -312(%rbp)                ## 8-byte Spill
	movq	-272(%rbp), %r14
	movq	%r14, %rcx
	movq	%r14, -176(%rbp)                ## 8-byte Spill
	adcq	-168(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, %rdx
	movq	%rcx, -320(%rbp)                ## 8-byte Spill
	setb	%cl
	movq	%r8, %rax
	addq	$1, %rax
	movq	%rax, -216(%rbp)                ## 8-byte Spill
	movl	$0, %r15d
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%r15, %rax
	addq	%rsi, %rax
	adcq	$0, %r15
	addq	%r13, %rax
	movq	%rax, -328(%rbp)                ## 8-byte Spill
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%r15, %rax
	addq	%rdi, %rax
	movq	%rax, -264(%rbp)                ## 8-byte Spill
	adcq	$0, %r15
	sarq	$63, %r15
	movq	%r15, %rax
	addq	%rdx, %rax
	adcq	$0, %r15
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	addq	%rdx, %rax
	movq	%rax, -304(%rbp)                ## 8-byte Spill
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	-152(%rbp), %rdi                ## 8-byte Reload
	addq	-384(%rbp), %rdi                ## 8-byte Folded Reload
	movq	%rdi, -152(%rbp)                ## 8-byte Spill
	movq	-160(%rbp), %r10                ## 8-byte Reload
	adcq	-392(%rbp), %r10                ## 8-byte Folded Reload
	movq	%r10, -160(%rbp)                ## 8-byte Spill
	movq	-56(%rbp), %r9                  ## 8-byte Reload
	adcq	-376(%rbp), %r9                 ## 8-byte Folded Reload
	movq	%r9, -56(%rbp)                  ## 8-byte Spill
	movq	-64(%rbp), %r8                  ## 8-byte Reload
	adcq	-368(%rbp), %r8                 ## 8-byte Folded Reload
	movq	%r8, -64(%rbp)                  ## 8-byte Spill
	setb	%al
	addb	$255, %cl
	movq	%r15, %rcx
	adcq	$0, %rcx
	adcq	$0, %r15
	addq	$1, %rdi
	movq	%rdi, -392(%rbp)                ## 8-byte Spill
	movl	$0, %edi
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rcx
	addq	%r10, %rcx
	adcq	$0, %rdi
	addq	%r13, %rcx
	movq	%rcx, -384(%rbp)                ## 8-byte Spill
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rcx
	addq	%r9, %rcx
	movq	%rcx, -376(%rbp)                ## 8-byte Spill
	adcq	$0, %rdi
	sarq	$63, %rdi
	movq	%rdi, %rcx
	addq	%r8, %rcx
	adcq	$0, %rdi
	addq	%rdx, %rcx
	movq	%rcx, -368(%rbp)                ## 8-byte Spill
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	-104(%rbp), %r9                 ## 8-byte Reload
	addq	-360(%rbp), %r9                 ## 8-byte Folded Reload
	movq	%r9, -104(%rbp)                 ## 8-byte Spill
	movq	-96(%rbp), %r8                  ## 8-byte Reload
	adcq	-352(%rbp), %r8                 ## 8-byte Folded Reload
	movq	%r8, -96(%rbp)                  ## 8-byte Spill
	movq	-72(%rbp), %rsi                 ## 8-byte Reload
	adcq	-344(%rbp), %rsi                ## 8-byte Folded Reload
	movq	%rsi, -72(%rbp)                 ## 8-byte Spill
	movq	-88(%rbp), %rdx                 ## 8-byte Reload
	adcq	-336(%rbp), %rdx                ## 8-byte Folded Reload
	movq	%rdx, -88(%rbp)                 ## 8-byte Spill
	setb	%cl
	addb	$255, %al
	movq	%rdi, %rax
	adcq	$0, %rax
	adcq	$0, %rdi
	addq	$1, %r9
	movq	%r9, -360(%rbp)                 ## 8-byte Spill
	movl	$0, %r9d
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %r12
	addq	%r8, %r12
	adcq	$0, %r9
	addq	%r13, %r12
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %rax
	addq	%rsi, %rax
	movq	%rax, -352(%rbp)                ## 8-byte Spill
	adcq	$0, %r9
	sarq	$63, %r9
	movq	%r9, %rax
	addq	%rdx, %rax
	adcq	$0, %r9
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	addq	%rdx, %rax
	movq	%rax, -344(%rbp)                ## 8-byte Spill
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	-112(%rbp), %r10                ## 8-byte Reload
	addq	-200(%rbp), %r10                ## 8-byte Folded Reload
	movq	%rbx, %r8
	adcq	-80(%rbp), %r8                  ## 8-byte Folded Reload
	adcq	-48(%rbp), %r11                 ## 8-byte Folded Reload
	adcq	-120(%rbp), %r14                ## 8-byte Folded Reload
	setb	-336(%rbp)                      ## 1-byte Folded Spill
	addb	$255, %cl
	movq	%r9, %rax
	adcq	$0, %rax
	adcq	$0, %r9
	movq	%r10, %rbx
	addq	$1, %rbx
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rcx
	addq	%r8, %rcx
	adcq	$0, %rax
	addq	%r13, %rcx
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rsi
	addq	%r11, %rsi
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rax, %rdx
	addq	%r14, %rdx
	adcq	$0, %rax
	movl	$4294967295, %r13d              ## imm = 0xFFFFFFFF
	addq	%r13, %rdx
	adcq	$-1, %rax
	sarq	$63, %rax
	addb	$255, -336(%rbp)                ## 1-byte Folded Spill
	movq	%rax, %r13
	adcq	$0, %r13
	adcq	$0, %rax
	movq	%rax, %r13
	sarq	$63, %r13
	testq	%rax, %rax
	cmovsq	%r10, %rbx
	movq	%r13, %r10
	notq	%r10
	andq	%r13, %r8
	andq	%r10, %rcx
	orq	%r8, %rcx
	andq	%r13, %r11
	andq	%r10, %rsi
	orq	%r11, %rsi
	andq	%r14, %r13
	andq	%rdx, %r10
	orq	%r13, %r10
	movq	-488(%rbp), %rax
	subq	%rbx, %rax
	movl	$0, %r8d
	sbbq	%r8, %r8
	movq	-480(%rbp), %rdx
	subq	%rcx, %rdx
	movl	$0, %r11d
	sbbq	%r11, %r11
	addq	%r8, %rdx
	adcq	%r8, %r11
	sarq	$63, %r11
	movq	-472(%rbp), %rcx
	subq	%rsi, %rcx
	movl	$0, %esi
	sbbq	%rsi, %rsi
	addq	%r11, %rcx
	adcq	%r11, %rsi
	sarq	$63, %rsi
	movq	-464(%rbp), %r8
	subq	%r10, %r8
	movl	$0, %r10d
	sbbq	%r10, %r10
	addq	%rsi, %r8
	adcq	%rsi, %r10
	sarq	$63, %r10
	movq	%r10, %rsi
	movabsq	$-4294967295, %r13              ## imm = 0xFFFFFFFF00000001
	andq	%r13, %rsi
	addq	%r10, %rax
	movl	%r10d, %r10d
	adcq	%rdx, %r10
	adcq	$0, %rcx
	adcq	%r8, %rsi
	movq	%rax, -488(%rbp)
	movq	%r10, -480(%rbp)
	movq	%rcx, -472(%rbp)
	movq	%r9, %rcx
	sarq	$63, %rcx
	testq	%r9, %r9
	movq	-360(%rbp), %r8                 ## 8-byte Reload
	cmovsq	-104(%rbp), %r8                 ## 8-byte Folded Reload
	movq	%rsi, -464(%rbp)
	movq	%rcx, %rax
	notq	%rax
	movq	-96(%rbp), %rdx                 ## 8-byte Reload
	andq	%rcx, %rdx
	andq	%rax, %r12
	orq	%rdx, %r12
	movq	-72(%rbp), %rdx                 ## 8-byte Reload
	andq	%rcx, %rdx
	movq	-352(%rbp), %rsi                ## 8-byte Reload
	andq	%rax, %rsi
	orq	%rdx, %rsi
	andq	-88(%rbp), %rcx                 ## 8-byte Folded Reload
	andq	-344(%rbp), %rax                ## 8-byte Folded Reload
	orq	%rcx, %rax
	movq	%r8, -712(%rbp)
	movq	%r12, -704(%rbp)
	movq	%rsi, -696(%rbp)
	movq	%rdi, %rcx
	sarq	$63, %rcx
	testq	%rdi, %rdi
	movq	-392(%rbp), %rsi                ## 8-byte Reload
	cmovsq	-152(%rbp), %rsi                ## 8-byte Folded Reload
	movq	%rax, -688(%rbp)
	movq	%rcx, %rax
	notq	%rax
	movq	-160(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	movq	-384(%rbp), %rdi                ## 8-byte Reload
	andq	%rax, %rdi
	orq	%rdx, %rdi
	movq	-56(%rbp), %rdx                 ## 8-byte Reload
	andq	%rcx, %rdx
	movq	-376(%rbp), %r8                 ## 8-byte Reload
	andq	%rax, %r8
	orq	%rdx, %r8
	andq	-64(%rbp), %rcx                 ## 8-byte Folded Reload
	andq	-368(%rbp), %rax                ## 8-byte Folded Reload
	orq	%rcx, %rax
	movq	%rsi, -680(%rbp)
	movq	%rdi, -672(%rbp)
	movq	%r8, -664(%rbp)
	movq	%rax, -656(%rbp)
	movups	-712(%rbp), %xmm0
	movups	-696(%rbp), %xmm1
	movups	%xmm0, (%rsp)
	movups	%xmm1, 16(%rsp)
	movups	-680(%rbp), %xmm0
	movups	-664(%rbp), %xmm1
	movups	%xmm0, 32(%rsp)
	movups	%xmm1, 48(%rsp)
	leaq	-552(%rbp), %rdi
	callq	_mk_fn92
	movq	%r15, %rcx
	sarq	$63, %rcx
	testq	%r15, %r15
	movq	-216(%rbp), %rsi                ## 8-byte Reload
	cmovsq	-144(%rbp), %rsi                ## 8-byte Folded Reload
	movq	%rcx, %rax
	notq	%rax
	movq	-208(%rbp), %rdi                ## 8-byte Reload
	andq	%rcx, %rdi
	movq	-328(%rbp), %rdx                ## 8-byte Reload
	andq	%rax, %rdx
	orq	%rdi, %rdx
	movq	%rdx, %r8
	movq	-312(%rbp), %rdi                ## 8-byte Reload
	andq	%rcx, %rdi
	movq	-264(%rbp), %rdx                ## 8-byte Reload
	andq	%rax, %rdx
	orq	%rdi, %rdx
	movq	%rdx, %rdi
	andq	-320(%rbp), %rcx                ## 8-byte Folded Reload
	andq	-304(%rbp), %rax                ## 8-byte Folded Reload
	movq	-552(%rbp), %r9
	orq	%rcx, %rax
	movq	-544(%rbp), %rcx
	subq	%rsi, %r9
	movl	$0, %edx
	sbbq	%rdx, %rdx
	subq	%r8, %rcx
	movl	$0, %esi
	sbbq	%rsi, %rsi
	addq	%rdx, %rcx
	adcq	%rdx, %rsi
	movq	-536(%rbp), %rbx
	sarq	$63, %rsi
	subq	%rdi, %rbx
	movl	$0, %edx
	sbbq	%rdx, %rdx
	addq	%rsi, %rbx
	adcq	%rsi, %rdx
	movq	-528(%rbp), %rsi
	sarq	$63, %rdx
	subq	%rax, %rsi
	movl	$0, %eax
	sbbq	%rax, %rax
	addq	%rdx, %rsi
	adcq	%rdx, %rax
	sarq	$63, %rax
	movq	%rax, %r14
	movq	%r13, %r15
	andq	%r13, %r14
	addq	%rax, %r9
	movl	%eax, %r12d
	adcq	%rcx, %r12
	adcq	$0, %rbx
	adcq	%rsi, %r14
	movq	%r9, -552(%rbp)
	movq	%r9, %r13
	movq	%r12, -544(%rbp)
	movq	%rbx, -536(%rbp)
	movq	%r14, -528(%rbp)
	movups	-296(%rbp), %xmm0
	movups	-280(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	l_constinit.85+16(%rip), %xmm0
	movups	%xmm0, 16(%rsp)
	movups	l_constinit.85(%rip), %xmm0
	movups	%xmm0, (%rsp)
	leaq	-456(%rbp), %rdi
	callq	_mk_fn92
	subq	-456(%rbp), %r13
	movl	$0, %eax
	sbbq	%rax, %rax
	subq	-448(%rbp), %r12
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%rax, %r12
	adcq	%rax, %rcx
	sarq	$63, %rcx
	subq	-440(%rbp), %rbx
	movl	$0, %eax
	sbbq	%rax, %rax
	addq	%rcx, %rbx
	adcq	%rcx, %rax
	sarq	$63, %rax
	subq	-432(%rbp), %r14
	movl	$0, %edx
	sbbq	%rdx, %rdx
	addq	%rax, %r14
	adcq	%rax, %rdx
	sarq	$63, %rdx
	movq	%rdx, %rcx
	andq	%r15, %rcx
	addq	%rdx, %r13
	movl	%edx, %edx
	adcq	%r12, %rdx
	adcq	$0, %rbx
	adcq	%r14, %rcx
	movq	%rdx, %r9
	shldq	$1, %r13, %r9
	movq	%r13, -56(%rbp)                 ## 8-byte Spill
	movq	%rbx, %rax
	shldq	$1, %rdx, %rax
	movq	%rcx, %r14
	shrq	$63, %r14
	movq	%rcx, %rdi
	shldq	$1, %rbx, %rdi
	movabsq	$-4294967296, %rsi              ## imm = 0xFFFFFFFF00000000
	movq	%r9, %r8
	addq	%rsi, %r8
	movl	$0, %r10d
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	%r10, %r15
	addq	%rax, %r15
	adcq	$0, %r10
	sarq	$63, %r10
	movq	%r10, %r11
	addq	%rdi, %r11
	adcq	$0, %r10
	movl	$4294967295, %esi               ## imm = 0xFFFFFFFF
	addq	%rsi, %r11
	adcq	$-1, %r10
	sarq	$63, %r10
	addq	%r10, %r14
	adcq	$0, %r10
	movq	%r10, %r14
	sarq	$63, %r14
	xorl	%r12d, %r12d
	testq	%r10, %r10
	movq	%r14, %r10
	notq	%r10
	setns	%r12b
	andq	%r14, %r9
	andq	%r10, %r8
	orq	%r9, %r8
	andq	%r14, %rax
	andq	%r10, %r15
	orq	%rax, %r15
	andq	%rdi, %r14
	andq	%r11, %r10
	orq	%r14, %r10
	leaq	(,%r13,2), %rdi
	addq	%r13, %rdi
	addq	%r12, %rdi
	xorl	%eax, %eax
	addq	%rdx, %r8
	setb	%al
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	xorl	%eax, %eax
	addq	%rbx, %r15
	setb	%al
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	xorl	%eax, %eax
	addq	%rcx, %r10
	setb	%al
	movq	%rax, -88(%rbp)                 ## 8-byte Spill
	movq	-192(%rbp), %rax                ## 8-byte Reload
	movq	%rax, %r14
	movq	-112(%rbp), %r9                 ## 8-byte Reload
	shldq	$1, %r9, %r14
	movq	-184(%rbp), %rcx                ## 8-byte Reload
	movq	%rcx, %r11
	shldq	$1, %rax, %r11
	movq	-176(%rbp), %rbx                ## 8-byte Reload
	movq	%rbx, %r13
	shrq	$63, %r13
	shldq	$1, %rcx, %rbx
	movq	%r14, %rsi
	movabsq	$-4294967296, %rax              ## imm = 0xFFFFFFFF00000000
	addq	%rax, %rsi
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %rdx
	addq	%r11, %rdx
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rbx, %r12
	addq	%rax, %r12
	adcq	$0, %rax
	movl	$4294967295, %ecx               ## imm = 0xFFFFFFFF
	addq	%rcx, %r12
	adcq	$-1, %rax
	sarq	$63, %rax
	addq	%rax, %r13
	adcq	$0, %rax
	movq	%rax, %r13
	sarq	$63, %r13
	xorl	%ecx, %ecx
	testq	%rax, %rax
	movq	%r13, %rax
	notq	%rax
	setns	%cl
	andq	%r13, %r14
	andq	%rax, %rsi
	orq	%r14, %rsi
	andq	%r13, %r11
	andq	%rax, %rdx
	orq	%r11, %rdx
	andq	%rbx, %r13
	andq	%r12, %rax
	orq	%r13, %rax
	leaq	(%r9,%r9,2), %r11
	addq	%rcx, %r11
	movq	%r11, %r12
	movq	%r11, -160(%rbp)                ## 8-byte Spill
	xorl	%ebx, %ebx
	addq	-192(%rbp), %rsi                ## 8-byte Folded Reload
	setb	%bl
	xorl	%ecx, %ecx
	addq	-184(%rbp), %rdx                ## 8-byte Folded Reload
	setb	%cl
	movq	%rcx, %r14
	xorl	%r11d, %r11d
	addq	-176(%rbp), %rax                ## 8-byte Folded Reload
	setb	%r11b
	movq	%r12, %rcx
	addq	$1, %rcx
	movq	%rcx, -96(%rbp)                 ## 8-byte Spill
	movl	$0, %r13d
	adcq	$-1, %r13
	sarq	$63, %r13
	cmpq	%r9, %r12
	adcq	$0, %rsi
	adcq	%rdx, %rbx
	adcq	%rax, %r14
	movq	%r14, -152(%rbp)                ## 8-byte Spill
	setb	%al
	movq	%r13, %r9
	addq	%rsi, %r9
	adcq	$0, %r13
	movabsq	$-4294967295, %rcx              ## imm = 0xFFFFFFFF00000001
	addq	%rcx, %r9
	adcq	$-1, %r13
	sarq	$63, %r13
	movq	%r13, %rcx
	addq	%rbx, %rcx
	movq	%rcx, -104(%rbp)                ## 8-byte Spill
	adcq	$0, %r13
	sarq	$63, %r13
	movq	%r13, %r12
	addq	%r14, %r12
	adcq	$0, %r13
	movl	$4294967295, %ecx               ## imm = 0xFFFFFFFF
	addq	%rcx, %r12
	adcq	$-1, %r13
	sarq	$63, %r13
	movq	%rdi, -144(%rbp)                ## 8-byte Spill
	cmpq	-56(%rbp), %rdi                 ## 8-byte Folded Reload
	adcq	$0, %r8
	movq	-72(%rbp), %rcx                 ## 8-byte Reload
	adcq	%r15, %rcx
	movq	%rcx, -72(%rbp)                 ## 8-byte Spill
	movq	-64(%rbp), %rdx                 ## 8-byte Reload
	adcq	%r10, %rdx
	setb	%r14b
	addb	$255, %al
	adcq	%r13, %r11
	adcq	$0, %r13
	addq	$1, %rdi
	movl	$0, %eax
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %r10
	addq	%r8, %r10
	adcq	$0, %rax
	movabsq	$-4294967295, %r11              ## imm = 0xFFFFFFFF00000001
	addq	%r11, %r10
	adcq	$-1, %rax
	sarq	$63, %rax
	movq	%rax, %r15
	addq	%rcx, %r15
	adcq	$0, %rax
	sarq	$63, %rax
	movq	%rax, %r11
	addq	%rdx, %r11
	adcq	$0, %rax
	movl	$4294967295, %ecx               ## imm = 0xFFFFFFFF
	addq	%rcx, %r11
	adcq	$-1, %rax
	sarq	$63, %rax
	addb	$255, %r14b
	adcq	%rax, -88(%rbp)                 ## 8-byte Folded Spill
	adcq	$0, %rax
	movq	%rax, %rcx
	sarq	$63, %rcx
	testq	%rax, %rax
	movq	%rdi, %r14
	cmovsq	-144(%rbp), %r14                ## 8-byte Folded Reload
	movq	%r14, -208(%rbp)                ## 8-byte Spill
	movq	%rcx, %rdi
	notq	%rdi
	andq	%rcx, %r8
	andq	%rdi, %r10
	orq	%r8, %r10
	movq	-72(%rbp), %rax                 ## 8-byte Reload
	andq	%rcx, %rax
	andq	%rdi, %r15
	orq	%rax, %r15
	andq	%rdx, %rcx
	andq	%r11, %rdi
	orq	%rcx, %rdi
	movq	%r13, %rax
	sarq	$63, %rax
	testq	%r13, %r13
	movq	-96(%rbp), %rcx                 ## 8-byte Reload
	cmovsq	-160(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, -96(%rbp)                 ## 8-byte Spill
	movq	%rax, %r8
	notq	%r8
	andq	%rax, %rsi
	andq	%r8, %r9
	orq	%rsi, %r9
	movq	%r9, -88(%rbp)                  ## 8-byte Spill
	andq	%rax, %rbx
	movq	-104(%rbp), %rsi                ## 8-byte Reload
	andq	%r8, %rsi
	orq	%rbx, %rsi
	movq	%rsi, -104(%rbp)                ## 8-byte Spill
	andq	-152(%rbp), %rax                ## 8-byte Folded Reload
	andq	%r12, %r8
	orq	%rax, %r8
	movq	%r8, -72(%rbp)                  ## 8-byte Spill
	addq	-224(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, -64(%rbp)                 ## 8-byte Spill
	adcq	-128(%rbp), %r9                 ## 8-byte Folded Reload
	movq	%r9, -160(%rbp)                 ## 8-byte Spill
	adcq	-136(%rbp), %rsi                ## 8-byte Folded Reload
	movq	%rsi, %rdx
	movq	%rsi, -184(%rbp)                ## 8-byte Spill
	adcq	-168(%rbp), %r8                 ## 8-byte Folded Reload
	movq	%r8, -192(%rbp)                 ## 8-byte Spill
	setb	%al
	addq	$1, %rcx
	movq	%rcx, -56(%rbp)                 ## 8-byte Spill
	movl	$0, %r13d
	adcq	$-1, %r13
	sarq	$63, %r13
	movq	%r13, %rcx
	addq	%r9, %rcx
	adcq	$0, %r13
	movabsq	$-4294967295, %rsi              ## imm = 0xFFFFFFFF00000001
	addq	%rsi, %rcx
	movq	%rcx, -112(%rbp)                ## 8-byte Spill
	adcq	$-1, %r13
	sarq	$63, %r13
	movq	%r13, %rcx
	addq	%rdx, %rcx
	movq	%rcx, -152(%rbp)                ## 8-byte Spill
	adcq	$0, %r13
	sarq	$63, %r13
	movq	%r13, %rcx
	addq	%r8, %rcx
	adcq	$0, %r13
	movl	$4294967295, %edx               ## imm = 0xFFFFFFFF
	addq	%rdx, %rcx
	movq	%rcx, -176(%rbp)                ## 8-byte Spill
	adcq	$-1, %r13
	sarq	$63, %r13
	movq	%r14, %r12
	addq	-200(%rbp), %r12                ## 8-byte Folded Reload
	movq	%r12, -144(%rbp)                ## 8-byte Spill
	movq	%r10, %rbx
	adcq	-80(%rbp), %rbx                 ## 8-byte Folded Reload
	movq	%r15, %r14
	adcq	-48(%rbp), %r14                 ## 8-byte Folded Reload
	movq	%rdi, %rcx
	adcq	-120(%rbp), %rcx                ## 8-byte Folded Reload
	movq	%rcx, -216(%rbp)                ## 8-byte Spill
	setb	%r8b
	addb	$255, %al
	movq	%r13, %rax
	adcq	$0, %rax
	adcq	$0, %r13
	addq	$1, %r12
	movl	$0, %r9d
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %rdx
	addq	%rbx, %rdx
	adcq	$0, %r9
	addq	%rsi, %rdx
	adcq	$-1, %r9
	sarq	$63, %r9
	movq	%r9, %rsi
	addq	%r14, %rsi
	adcq	$0, %r9
	sarq	$63, %r9
	movq	%r9, %r11
	addq	%rcx, %r11
	adcq	$0, %r9
	movl	$4294967295, %eax               ## imm = 0xFFFFFFFF
	addq	%rax, %r11
	adcq	$-1, %r9
	sarq	$63, %r9
	addb	$255, %r8b
	movq	%r9, %r8
	adcq	$0, %r8
	adcq	$0, %r9
	movq	-200(%rbp), %rcx                ## 8-byte Reload
	subq	-208(%rbp), %rcx                ## 8-byte Folded Reload
	movl	$0, %r8d
	sbbq	%r8, %r8
	movq	-80(%rbp), %rax                 ## 8-byte Reload
	subq	%r10, %rax
	movl	$0, %r10d
	sbbq	%r10, %r10
	addq	%r8, %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	adcq	%r8, %r10
	sarq	$63, %r10
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	subq	%r15, %rax
	movl	$0, %r8d
	sbbq	%r8, %r8
	addq	%r10, %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	adcq	%r10, %r8
	sarq	$63, %r8
	movq	-120(%rbp), %r10                ## 8-byte Reload
	subq	%rdi, %r10
	movl	$0, %edi
	sbbq	%rdi, %rdi
	addq	%r8, %r10
	movq	%r10, %r15
	adcq	%r8, %rdi
	sarq	$63, %rdi
	movq	%rdi, %r8
	movabsq	$-4294967295, %rax              ## imm = 0xFFFFFFFF00000001
	andq	%rax, %r8
	addq	%rdi, %rcx
	movl	%edi, %edi
	adcq	-80(%rbp), %rdi                 ## 8-byte Folded Reload
	movq	-48(%rbp), %r10                 ## 8-byte Reload
	adcq	$0, %r10
	adcq	%r15, %r8
	movq	%rcx, -456(%rbp)
	movq	%rdi, -448(%rbp)
	movq	%r10, -440(%rbp)
	movq	%r9, %rdi
	sarq	$63, %rdi
	testq	%r9, %r9
	cmovsq	-144(%rbp), %r12                ## 8-byte Folded Reload
	movq	%r8, -432(%rbp)
	movq	%rdi, %r8
	notq	%r8
	andq	%rdi, %rbx
	andq	%r8, %rdx
	orq	%rbx, %rdx
	andq	%rdi, %r14
	andq	%r8, %rsi
	orq	%r14, %rsi
	andq	-216(%rbp), %rdi                ## 8-byte Folded Reload
	andq	%r11, %r8
	orq	%rdi, %r8
	movq	%r12, -648(%rbp)
	movq	%rdx, -640(%rbp)
	movq	%rsi, -632(%rbp)
	movq	%r8, -624(%rbp)
	movups	l_constinit.85(%rip), %xmm0
	movups	%xmm0, (%rsp)
	movups	l_constinit.85+16(%rip), %xmm0
	movups	%xmm0, 16(%rsp)
	movups	-552(%rbp), %xmm0
	movups	-536(%rbp), %xmm1
	movups	%xmm0, 32(%rsp)
	movups	%xmm1, 48(%rsp)
	leaq	-424(%rbp), %rdi
	callq	_mk_fn92
	movq	%r13, %rax
	sarq	$63, %rax
	testq	%r13, %r13
	movq	-56(%rbp), %rsi                 ## 8-byte Reload
	cmovsq	-64(%rbp), %rsi                 ## 8-byte Folded Reload
	movq	%rax, %rcx
	notq	%rcx
	movq	-160(%rbp), %rdi                ## 8-byte Reload
	andq	%rax, %rdi
	movq	-112(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	orq	%rdi, %rdx
	movq	%rdx, %r8
	movq	-184(%rbp), %rdi                ## 8-byte Reload
	andq	%rax, %rdi
	movq	-152(%rbp), %rdx                ## 8-byte Reload
	andq	%rcx, %rdx
	orq	%rdi, %rdx
	movq	%rdx, %rdi
	andq	-192(%rbp), %rax                ## 8-byte Folded Reload
	andq	-176(%rbp), %rcx                ## 8-byte Folded Reload
	orq	%rax, %rcx
	movq	-424(%rbp), %rax
	subq	%rsi, %rax
	movq	%rax, %r9
	movl	$0, %eax
	sbbq	%rax, %rax
	movq	-416(%rbp), %rsi
	subq	%r8, %rsi
	movl	$0, %edx
	sbbq	%rdx, %rdx
	addq	%rax, %rsi
	adcq	%rax, %rdx
	sarq	$63, %rdx
	movq	-408(%rbp), %rax
	subq	%rdi, %rax
	movl	$0, %edi
	sbbq	%rdi, %rdi
	addq	%rdx, %rax
	adcq	%rdx, %rdi
	sarq	$63, %rdi
	movq	-400(%rbp), %r8
	subq	%rcx, %r8
	movl	$0, %ecx
	sbbq	%rcx, %rcx
	addq	%rdi, %r8
	adcq	%rdi, %rcx
	sarq	$63, %rcx
	movq	%rcx, %rdx
	movabsq	$-4294967295, %rdi              ## imm = 0xFFFFFFFF00000001
	andq	%rdi, %rdx
	addq	%rcx, %r9
	movl	%ecx, %edi
	adcq	%rsi, %rdi
	adcq	$0, %rax
	adcq	%r8, %rdx
	movq	%rdi, %r10
	shldq	$1, %r9, %r10
	movq	%r9, %r11
	movq	%r9, -64(%rbp)                  ## 8-byte Spill
	movq	%rax, %rcx
	shldq	$1, %rdi, %rcx
	movq	%rdx, %r14
	shrq	$63, %r14
	movq	%rdx, %r8
	shldq	$1, %rax, %r8
	movq	%r10, %r15
	movabsq	$-4294967296, %rsi              ## imm = 0xFFFFFFFF00000000
	addq	%rsi, %r15
	movl	$0, %ebx
	adcq	$-1, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r9
	addq	%rcx, %r9
	adcq	$0, %rbx
	sarq	$63, %rbx
	movq	%rbx, %rsi
	addq	%r8, %rsi
	adcq	$0, %rbx
	movl	$4294967295, %r12d              ## imm = 0xFFFFFFFF
	addq	%r12, %rsi
	adcq	$-1, %rbx
	sarq	$63, %rbx
	addq	%rbx, %r14
	adcq	$0, %rbx
	movq	%rbx, %r12
	sarq	$63, %r12
	xorl	%r13d, %r13d
	testq	%rbx, %rbx
	movq	%r12, %r14
	notq	%r14
	setns	%r13b
	andq	%r12, %r10
	andq	%r14, %r15
	orq	%r10, %r15
	andq	%r12, %rcx
	andq	%r14, %r9
	orq	%rcx, %r9
	andq	%r8, %r12
	andq	%rsi, %r14
	orq	%r12, %r14
	leaq	(%r11,%r11,2), %rcx
	addq	%r13, %rcx
	movq	%rcx, -56(%rbp)                 ## 8-byte Spill
	xorl	%ecx, %ecx
	addq	%rdi, %r15
	setb	%cl
	movq	%rcx, -48(%rbp)                 ## 8-byte Spill
	xorl	%ecx, %ecx
	addq	%rax, %r9
	setb	%cl
	movq	%rcx, -80(%rbp)                 ## 8-byte Spill
	xorl	%eax, %eax
	addq	%rdx, %r14
	setb	%al
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movq	-128(%rbp), %rax                ## 8-byte Reload
	movq	%rax, %r10
	movq	-224(%rbp), %r11                ## 8-byte Reload
	shldq	$1, %r11, %r10
	movq	-136(%rbp), %rdx                ## 8-byte Reload
	movq	%rdx, %rdi
	shldq	$1, %rax, %rdi
	movq	-168(%rbp), %rax                ## 8-byte Reload
	movq	%rax, %rcx
	shldq	$1, %rdx, %rcx
	movq	%rax, %r8
	movq	%rax, %r13
	shrq	$63, %r8
	movabsq	$-4294967296, %r12              ## imm = 0xFFFFFFFF00000000
	addq	%r10, %r12
	movl	$0, %edx
	adcq	$-1, %rdx
	sarq	$63, %rdx
	movq	%rdx, %rax
	addq	%rdi, %rax
	adcq	$0, %rdx
	sarq	$63, %rdx
	movq	%rcx, %rsi
	addq	%rdx, %rsi
	adcq	$0, %rdx
	movl	$4294967295, %ebx               ## imm = 0xFFFFFFFF
	addq	%rbx, %rsi
	adcq	$-1, %rdx
	sarq	$63, %rdx
	addq	%rdx, %r8
	adcq	$0, %rdx
	movq	%rdx, %r8
	sarq	$63, %r8
	xorl	%ebx, %ebx
	testq	%rdx, %rdx
	movq	%r8, %rdx
	notq	%rdx
	setns	%bl
	andq	%r8, %r10
	andq	%rdx, %r12
	orq	%r10, %r12
	movq	%r12, %r10
	andq	%r8, %rdi
	andq	%rdx, %rax
	orq	%rdi, %rax
	andq	%rcx, %r8
	andq	%rsi, %rdx
	orq	%r8, %rdx
	movq	%r11, %rsi
	leaq	(%r11,%r11,2), %rcx
	addq	%rbx, %rcx
	movq	%rcx, %r11
	movq	%rcx, -200(%rbp)                ## 8-byte Spill
	xorl	%r12d, %r12d
	movq	%r10, %rcx
	addq	-128(%rbp), %rcx                ## 8-byte Folded Reload
	setb	%r12b
	xorl	%edi, %edi
	addq	-136(%rbp), %rax                ## 8-byte Folded Reload
	setb	%dil
	xorl	%r8d, %r8d
	addq	%r13, %rdx
	setb	%r8b
	movq	%r11, %r13
	addq	$1, %r13
	movl	$0, %r10d
	adcq	$-1, %r10
	sarq	$63, %r10
	cmpq	%rsi, %r11
	adcq	$0, %rcx
	movq	%rcx, -136(%rbp)                ## 8-byte Spill
	adcq	%rax, %r12
	adcq	%rdx, %rdi
	movq	%rdi, -128(%rbp)                ## 8-byte Spill
	setb	%dl
	movq	%r10, %rsi
	addq	%rcx, %rsi
	adcq	$0, %r10
	movabsq	$-4294967295, %rax              ## imm = 0xFFFFFFFF00000001
	addq	%rax, %rsi
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	%r10, %rbx
	addq	%r12, %rbx
	adcq	$0, %r10
	sarq	$63, %r10
	movq	%r10, %rcx
	addq	%rdi, %rcx
	adcq	$0, %r10
	movl	$4294967295, %eax               ## imm = 0xFFFFFFFF
	addq	%rax, %rcx
	movq	%rcx, -168(%rbp)                ## 8-byte Spill
	adcq	$-1, %r10
	sarq	$63, %r10
	movq	-56(%rbp), %rdi                 ## 8-byte Reload
	cmpq	-64(%rbp), %rdi                 ## 8-byte Folded Reload
	adcq	$0, %r15
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	adcq	%r9, %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movq	-80(%rbp), %rcx                 ## 8-byte Reload
	adcq	%r14, %rcx
	movq	%rcx, -80(%rbp)                 ## 8-byte Spill
	setb	%r11b
	addb	$255, %dl
	adcq	%r10, %r8
	adcq	$0, %r10
	movq	%rdi, %r8
	addq	$1, %r8
	movl	$0, %edx
	adcq	$-1, %rdx
	sarq	$63, %rdx
	movq	%rdx, %r14
	addq	%r15, %r14
	adcq	$0, %rdx
	movabsq	$-4294967295, %r9               ## imm = 0xFFFFFFFF00000001
	addq	%r9, %r14
	adcq	$-1, %rdx
	sarq	$63, %rdx
	movq	%rdx, %r9
	addq	%rax, %r9
	adcq	$0, %rdx
	sarq	$63, %rdx
	movq	%rdx, %rax
	addq	%rcx, %rax
	adcq	$0, %rdx
	movl	$4294967295, %ecx               ## imm = 0xFFFFFFFF
	addq	%rcx, %rax
	adcq	$-1, %rdx
	sarq	$63, %rdx
	addb	$255, %r11b
	adcq	%rdx, -120(%rbp)                ## 8-byte Folded Spill
	adcq	$0, %rdx
	movq	%rdx, %r11
	sarq	$63, %r11
	testq	%rdx, %rdx
	cmovsq	%rdi, %r8
	movq	%r11, %rdx
	notq	%rdx
	andq	%r11, %r15
	andq	%rdx, %r14
	orq	%r15, %r14
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	andq	%r11, %rcx
	andq	%rdx, %r9
	orq	%rcx, %r9
	andq	-80(%rbp), %r11                 ## 8-byte Folded Reload
	andq	%rax, %rdx
	orq	%r11, %rdx
	movq	%r8, -424(%rbp)
	movq	%r10, %rax
	sarq	$63, %rax
	testq	%r10, %r10
	cmovsq	-200(%rbp), %r13                ## 8-byte Folded Reload
	movq	%r14, -416(%rbp)
	movq	%rax, %rcx
	notq	%rcx
	movq	-136(%rbp), %r10                ## 8-byte Reload
	andq	%rax, %r10
	andq	%rcx, %rsi
	orq	%r10, %rsi
	andq	%rax, %r12
	andq	%rcx, %rbx
	orq	%r12, %rbx
	andq	-128(%rbp), %rax                ## 8-byte Folded Reload
	andq	-168(%rbp), %rcx                ## 8-byte Folded Reload
	orq	%rax, %rcx
	subq	-96(%rbp), %r13                 ## 8-byte Folded Reload
	movl	$0, %eax
	sbbq	%rax, %rax
	subq	-88(%rbp), %rsi                 ## 8-byte Folded Reload
	movl	$0, %edi
	sbbq	%rdi, %rdi
	addq	%rax, %rsi
	adcq	%rax, %rdi
	sarq	$63, %rdi
	subq	-104(%rbp), %rbx                ## 8-byte Folded Reload
	movl	$0, %eax
	sbbq	%rax, %rax
	addq	%rdi, %rbx
	adcq	%rdi, %rax
	sarq	$63, %rax
	subq	-72(%rbp), %rcx                 ## 8-byte Folded Reload
	movl	$0, %edi
	sbbq	%rdi, %rdi
	movq	%r9, -408(%rbp)
	addq	%rax, %rcx
	adcq	%rax, %rdi
	movq	%rdx, -400(%rbp)
	sarq	$63, %rdi
	movq	%rdi, %rax
	movabsq	$-4294967295, %rdx              ## imm = 0xFFFFFFFF00000001
	andq	%rdx, %rax
	addq	%rdi, %r13
	movl	%edi, %edx
	adcq	%rsi, %rdx
	adcq	$0, %rbx
	adcq	%rcx, %rax
	movq	%r13, -616(%rbp)
	movq	%rdx, -608(%rbp)
	movq	%rbx, -600(%rbp)
	movq	%rax, -592(%rbp)
	movups	-520(%rbp), %xmm0
	movups	-504(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-648(%rbp), %xmm0
	movups	-632(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn92
	movq	-256(%rbp), %r14
	movq	-248(%rbp), %r12
	movq	-240(%rbp), %rbx
	movq	-232(%rbp), %r15
	movups	-424(%rbp), %xmm0
	movups	-408(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-488(%rbp), %xmm0
	movups	-472(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn92
	subq	-256(%rbp), %r14
	movq	%r14, -80(%rbp)                 ## 8-byte Spill
	movl	$0, %eax
	sbbq	%rax, %rax
	movq	%rax, -96(%rbp)                 ## 8-byte Spill
	subq	-248(%rbp), %r12
	movq	%r12, -72(%rbp)                 ## 8-byte Spill
	movl	$0, %r13d
	sbbq	%r13, %r13
	subq	-240(%rbp), %rbx
	movq	%rbx, -48(%rbp)                 ## 8-byte Spill
	movl	$0, %eax
	sbbq	%rax, %rax
	movq	%rax, -104(%rbp)                ## 8-byte Spill
	subq	-232(%rbp), %r15
	movq	%r15, -200(%rbp)                ## 8-byte Spill
	movl	$0, %eax
	sbbq	%rax, %rax
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movups	-456(%rbp), %xmm0
	movups	-440(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-648(%rbp), %xmm0
	movups	-632(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn92
	movq	-256(%rbp), %r12
	movq	-248(%rbp), %r15
	movq	-240(%rbp), %r14
	movq	-232(%rbp), %rbx
	movups	-424(%rbp), %xmm0
	movups	-408(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-616(%rbp), %xmm0
	movups	-600(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn92
	addq	-256(%rbp), %r12
	movq	%r12, -224(%rbp)                ## 8-byte Spill
	adcq	-248(%rbp), %r15
	movq	%r15, -168(%rbp)                ## 8-byte Spill
	adcq	-240(%rbp), %r14
	movq	%r14, -128(%rbp)                ## 8-byte Spill
	adcq	-232(%rbp), %rbx
	movq	%rbx, -136(%rbp)                ## 8-byte Spill
	setb	-112(%rbp)                      ## 1-byte Folded Spill
	movups	-488(%rbp), %xmm0
	movups	-472(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-456(%rbp), %xmm0
	movups	-440(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn92
	movq	-256(%rbp), %r12
	movq	-248(%rbp), %r15
	movq	-240(%rbp), %r14
	movq	-232(%rbp), %rbx
	movups	-616(%rbp), %xmm0
	movups	-600(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-520(%rbp), %xmm0
	movups	-504(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-256(%rbp), %rdi
	callq	_mk_fn92
	movq	%r12, %rsi
	addq	-256(%rbp), %rsi
	movq	%rsi, -88(%rbp)                 ## 8-byte Spill
	adcq	-248(%rbp), %r15
	movq	%r15, -56(%rbp)                 ## 8-byte Spill
	movq	%r14, %rcx
	adcq	-240(%rbp), %rcx
	movq	%rcx, -152(%rbp)                ## 8-byte Spill
	adcq	-232(%rbp), %rbx
	movq	%rbx, -160(%rbp)                ## 8-byte Spill
	setb	%al
	addq	$1, %rsi
	movq	%rsi, -64(%rbp)                 ## 8-byte Spill
	movl	$0, %esi
	adcq	$-1, %rsi
	sarq	$63, %rsi
	movq	%rsi, %r8
	addq	%r15, %r8
	adcq	$0, %rsi
	movabsq	$-4294967295, %rdx              ## imm = 0xFFFFFFFF00000001
	addq	%rdx, %r8
	adcq	$-1, %rsi
	sarq	$63, %rsi
	movq	%rsi, %r14
	addq	%rcx, %r14
	adcq	$0, %rsi
	sarq	$63, %rsi
	movq	%rsi, %r12
	addq	%rbx, %r12
	adcq	$0, %rsi
	movl	$4294967295, %edi               ## imm = 0xFFFFFFFF
	addq	%rdi, %r12
	adcq	$-1, %rsi
	sarq	$63, %rsi
	addb	$255, %al
	movq	%rsi, %rax
	adcq	$0, %rax
	adcq	$0, %rsi
	movq	-224(%rbp), %r15                ## 8-byte Reload
	addq	$1, %r15
	movl	$0, %ebx
	adcq	$-1, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r9
	addq	-168(%rbp), %r9                 ## 8-byte Folded Reload
	adcq	$0, %rbx
	addq	%rdx, %r9
	adcq	$-1, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r10
	addq	-128(%rbp), %r10                ## 8-byte Folded Reload
	adcq	$0, %rbx
	sarq	$63, %rbx
	movq	%rbx, %r11
	addq	-136(%rbp), %r11                ## 8-byte Folded Reload
	adcq	$0, %rbx
	addq	%rdi, %r11
	adcq	$-1, %rbx
	sarq	$63, %rbx
	addb	$255, -112(%rbp)                ## 1-byte Folded Spill
	movq	%rbx, %rax
	adcq	$0, %rax
	adcq	$0, %rbx
	movq	-72(%rbp), %rdi                 ## 8-byte Reload
	movq	-96(%rbp), %rax                 ## 8-byte Reload
	addq	%rax, %rdi
	adcq	%rax, %r13
	sarq	$63, %r13
	movq	-48(%rbp), %rcx                 ## 8-byte Reload
	addq	%r13, %rcx
	adcq	-104(%rbp), %r13                ## 8-byte Folded Reload
	sarq	$63, %r13
	movq	-200(%rbp), %rdx                ## 8-byte Reload
	addq	%r13, %rdx
	adcq	-120(%rbp), %r13                ## 8-byte Folded Reload
	sarq	$63, %r13
	movabsq	$-4294967295, %rax              ## imm = 0xFFFFFFFF00000001
	andq	%r13, %rax
	addq	%r13, -80(%rbp)                 ## 8-byte Folded Spill
	movl	%r13d, %r13d
	adcq	%rdi, %r13
	adcq	$0, %rcx
	movq	%rcx, -48(%rbp)                 ## 8-byte Spill
	adcq	%rdx, %rax
	movq	%rax, -120(%rbp)                ## 8-byte Spill
	movq	%rbx, %rax
	sarq	$63, %rax
	testq	%rbx, %rbx
	cmovsq	-224(%rbp), %r15                ## 8-byte Folded Reload
	movq	%rax, %rcx
	notq	%rcx
	movq	-168(%rbp), %rdx                ## 8-byte Reload
	andq	%rax, %rdx
	andq	%rcx, %r9
	orq	%rdx, %r9
	movq	-128(%rbp), %rdx                ## 8-byte Reload
	andq	%rax, %rdx
	andq	%rcx, %r10
	orq	%rdx, %r10
	andq	-136(%rbp), %rax                ## 8-byte Folded Reload
	andq	%r11, %rcx
	orq	%rax, %rcx
	movq	%rsi, %rax
	sarq	$63, %rax
	testq	%rsi, %rsi
	movq	-64(%rbp), %rdi                 ## 8-byte Reload
	cmovsq	-88(%rbp), %rdi                 ## 8-byte Folded Reload
	movq	%rax, %rsi
	notq	%rsi
	movq	-56(%rbp), %rdx                 ## 8-byte Reload
	andq	%rax, %rdx
	andq	%rsi, %r8
	orq	%rdx, %r8
	movq	-152(%rbp), %rdx                ## 8-byte Reload
	andq	%rax, %rdx
	andq	%rsi, %r14
	orq	%rdx, %r14
	andq	-160(%rbp), %rax                ## 8-byte Folded Reload
	andq	%r12, %rsi
	orq	%rax, %rsi
	movq	-584(%rbp), %rax                ## 8-byte Reload
	movq	-80(%rbp), %r11                 ## 8-byte Reload
	movq	%r11, (%rax)
	movq	%r13, 8(%rax)
	movq	-48(%rbp), %rdx                 ## 8-byte Reload
	movq	%rdx, 16(%rax)
	movq	-120(%rbp), %rdx                ## 8-byte Reload
	movq	%rdx, 24(%rax)
	movq	%r15, 32(%rax)
	movq	%r9, 40(%rax)
	movq	%r10, 48(%rax)
	movq	%rcx, 56(%rax)
	movq	%rdi, 64(%rax)
	movq	%r8, 72(%rax)
	movq	%r14, 80(%rax)
	movq	%rsi, 88(%rax)
	addq	$872, %rsp                      ## imm = 0x368
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn121
_mk_fn121:                              ## @mk_fn121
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
	subq	$808, %rsp                      ## imm = 0x328
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movups	(%rdi), %xmm0
	movaps	%xmm0, -496(%rbp)
	pmovzxbq	14(%rdx), %xmm1                 ## xmm1 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	2(%rdx), %xmm3                  ## xmm3 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	10(%rdx), %xmm4                 ## xmm4 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	(%rdx), %xmm5                   ## xmm5 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	8(%rdx), %xmm6                  ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	4(%rdx), %xmm7                  ## xmm7 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	12(%rdx), %xmm2                 ## xmm2 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	6(%rdx), %xmm0                  ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm1, %xmm0
	movq	16(%rdx), %xmm1                 ## xmm1 = mem[0],zero
	movd	24(%rdx), %xmm8                 ## xmm8 = mem[0],zero,zero,zero
	movzbl	30(%rdx), %eax
	movdqa	%xmm1, %xmm9
	psrld	$16, %xmm9
	pmovzxbq	%xmm9, %xmm9                    ## xmm9 = xmm9[0],zero,zero,zero,zero,zero,zero,zero,xmm9[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm3, %xmm9
	pshuflw	$85, %xmm8, %xmm3               ## xmm3 = xmm8[1,1,1,1,4,5,6,7]
	pmovzxbq	%xmm3, %xmm3                    ## xmm3 = xmm3[0],zero,zero,zero,zero,zero,zero,zero,xmm3[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm4, %xmm3
	paddq	%xmm9, %xmm3
	pmovzxbq	%xmm1, %xmm4                    ## xmm4 = xmm1[0],zero,zero,zero,zero,zero,zero,zero,xmm1[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm5, %xmm4
	pmovzxbq	%xmm8, %xmm5                    ## xmm5 = xmm8[0],zero,zero,zero,zero,zero,zero,zero,xmm8[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm6, %xmm5
	paddq	%xmm4, %xmm5
	pshufd	$85, %xmm1, %xmm4               ## xmm4 = xmm1[1,1,1,1]
	pmovzxbq	%xmm4, %xmm4                    ## xmm4 = xmm4[0],zero,zero,zero,zero,zero,zero,zero,xmm4[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm7, %xmm4
	pmovzxbq	28(%rdx), %xmm6                 ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm2, %xmm6
	paddq	%xmm4, %xmm6
	paddq	%xmm5, %xmm6
	psrlq	$48, %xmm1
	pmovzxbq	%xmm1, %xmm1                    ## xmm1 = xmm1[0],zero,zero,zero,zero,zero,zero,zero,xmm1[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm0, %xmm1
	paddq	%xmm3, %xmm1
	paddq	%xmm6, %xmm1
	pshufd	$238, %xmm1, %xmm0              ## xmm0 = xmm1[2,3,2,3]
	paddq	%xmm1, %xmm0
	movq	%xmm0, %rdi
	addq	%rax, %rdi
	movzbl	31(%rdx), %eax
	orq	%rdi, %rax
	je	LBB32_21
## %bb.1:
	pmovzxbq	14(%rcx), %xmm1                 ## xmm1 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	2(%rcx), %xmm3                  ## xmm3 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	10(%rcx), %xmm4                 ## xmm4 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	(%rcx), %xmm5                   ## xmm5 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	8(%rcx), %xmm6                  ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	4(%rcx), %xmm7                  ## xmm7 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	12(%rcx), %xmm2                 ## xmm2 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	pmovzxbq	6(%rcx), %xmm0                  ## xmm0 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm1, %xmm0
	movq	16(%rcx), %xmm1                 ## xmm1 = mem[0],zero
	movd	24(%rcx), %xmm8                 ## xmm8 = mem[0],zero,zero,zero
	movzbl	30(%rcx), %eax
	movdqa	%xmm1, %xmm9
	psrld	$16, %xmm9
	pmovzxbq	%xmm9, %xmm9                    ## xmm9 = xmm9[0],zero,zero,zero,zero,zero,zero,zero,xmm9[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm3, %xmm9
	pshuflw	$85, %xmm8, %xmm3               ## xmm3 = xmm8[1,1,1,1,4,5,6,7]
	pmovzxbq	%xmm3, %xmm3                    ## xmm3 = xmm3[0],zero,zero,zero,zero,zero,zero,zero,xmm3[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm4, %xmm3
	paddq	%xmm9, %xmm3
	pmovzxbq	%xmm1, %xmm4                    ## xmm4 = xmm1[0],zero,zero,zero,zero,zero,zero,zero,xmm1[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm5, %xmm4
	pmovzxbq	%xmm8, %xmm5                    ## xmm5 = xmm8[0],zero,zero,zero,zero,zero,zero,zero,xmm8[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm6, %xmm5
	paddq	%xmm4, %xmm5
	pshufd	$85, %xmm1, %xmm4               ## xmm4 = xmm1[1,1,1,1]
	pmovzxbq	%xmm4, %xmm4                    ## xmm4 = xmm4[0],zero,zero,zero,zero,zero,zero,zero,xmm4[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm7, %xmm4
	pmovzxbq	28(%rcx), %xmm6                 ## xmm6 = mem[0],zero,zero,zero,zero,zero,zero,zero,mem[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm2, %xmm6
	paddq	%xmm4, %xmm6
	paddq	%xmm5, %xmm6
	psrlq	$48, %xmm1
	pmovzxbq	%xmm1, %xmm1                    ## xmm1 = xmm1[0],zero,zero,zero,zero,zero,zero,zero,xmm1[1],zero,zero,zero,zero,zero,zero,zero
	paddq	%xmm0, %xmm1
	paddq	%xmm3, %xmm1
	paddq	%xmm6, %xmm1
	pshufd	$238, %xmm1, %xmm0              ## xmm0 = xmm1[2,3,2,3]
	paddq	%xmm1, %xmm0
	movq	%xmm0, %rdi
	addq	%rax, %rdi
	movzbl	31(%rcx), %eax
	orq	%rdi, %rax
	je	LBB32_21
## %bb.2:
	testb	%r8b, %r8b
	je	LBB32_7
## %bb.3:
	cmpb	$0, (%rcx)
	jns	LBB32_7
LBB32_21:
	xorl	%r12d, %r12d
LBB32_22:
	movzbl	%r12b, %eax
	addq	$808, %rsp                      ## imm = 0x328
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
LBB32_7:
	movq	%rdx, %r15
	movq	%rcx, %r14
	movl	%r8d, -56(%rbp)                 ## 4-byte Spill
	movq	%rsi, -48(%rbp)                 ## 8-byte Spill
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, -464(%rbp)
	movdqa	%xmm0, -480(%rbp)
	movdqa	%xmm0, -416(%rbp)
	movdqa	%xmm0, -400(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -448(%rbp)
	movdqu	l_constinit.203+16(%rip), %xmm0
	movdqa	%xmm0, -432(%rbp)
	leaq	-496(%rbp), %rdi
	leaq	-480(%rbp), %rsi
	callq	_mk_fn117
	xorl	%r12d, %r12d
	testb	%al, %al
	je	LBB32_22
## %bb.8:
	movabsq	$-4294967296, %rbx              ## imm = 0xFFFFFFFF00000000
	movabsq	$-4834901526196019580, %r13     ## imm = 0xBCE6FAADA7179E84
	leaq	-112(%rbp), %rdi
	movl	$32, %edx
	movq	%r15, %rsi
	xorl	%ecx, %ecx
	callq	_mk_fn105
	leaq	-280(%rbp), %rdi
	movl	$32, %edx
	movq	%r14, %rsi
	xorl	%ecx, %ecx
	callq	_mk_fn105
	movabsq	$-884452912994769583, %rdx      ## imm = 0xF3B9CAC2FC632551
	movq	-112(%rbp), %r15
	cmpq	%rdx, %r15
	movq	%r13, %rax
	adcq	$0, %rax
	movq	-104(%rbp), %r10
	cmpq	%r10, %rax
	seta	%al
	movq	-96(%rbp), %r9
	cmpq	$-1, %r9
	setne	%cl
	orb	%al, %cl
	movq	-88(%rbp), %r14
	movzbl	%cl, %eax
	orq	%rbx, %rax
	cmpq	%r14, %rax
	jbe	LBB32_22
## %bb.9:
	movabsq	$-4294967295, %rdi              ## imm = 0xFFFFFFFF00000001
	movabsq	$-4834901526196019579, %rax     ## imm = 0xBCE6FAADA7179E85
	movq	-280(%rbp), %rsi
	cmpq	%rdx, %rsi
	cmovbq	%rax, %r13
	movq	-272(%rbp), %rdx
	cmpq	%rdx, %r13
	seta	%al
	movq	-264(%rbp), %rcx
	cmpq	$-1, %rcx
	setne	%r8b
	orb	%al, %r8b
	movq	-256(%rbp), %rax
	cmovneq	%rdi, %rbx
	cmpq	%rax, %rbx
	jbe	LBB32_21
## %bb.10:
	cmpb	$0, -56(%rbp)                   ## 1-byte Folded Reload
	je	LBB32_12
## %bb.11:
	movabsq	$8781145580357391016, %rdi      ## imm = 0x79DCE5617E3192A8
	xorl	%r8d, %r8d
	cmpq	%rdi, %rsi
	seta	%r8b
	xorl	%esi, %esi
	addq	%r8, %rdx
	setb	%sil
	xorl	%r12d, %r12d
	movabsq	$-2417450763098009790, %rdi     ## imm = 0xDE737D56D38BCF42
	cmpq	%rdx, %rdi
	movl	$0, %edx
	sbbq	%rsi, %rdx
	setb	%dl
	movzbl	%dl, %edx
	xorl	%esi, %esi
	addq	%rcx, %rdx
	setb	%sil
	xorl	%ecx, %ecx
	shldq	$1, %rdx, %rsi
	setne	%cl
	xorl	%edx, %edx
	addq	%rax, %rcx
	setb	%dl
	movabsq	$9223372034707292160, %rax      ## imm = 0x7FFFFFFF80000000
	cmpq	%rcx, %rax
	movl	$0, %eax
	sbbq	%rdx, %rax
	jb	LBB32_22
LBB32_12:
	movq	%r10, -56(%rbp)                 ## 8-byte Spill
	movq	%r9, -152(%rbp)                 ## 8-byte Spill
	xorl	%r12d, %r12d
	leaq	-688(%rbp), %rdi
	movl	$32, %edx
	movq	-48(%rbp), %rsi                 ## 8-byte Reload
	xorl	%ecx, %ecx
	callq	_mk_fn105
	movups	l_constinit.95+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.95(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-688(%rbp), %xmm0
	movups	-672(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-656(%rbp), %rdi
	callq	_mk_fn90
	movups	-280(%rbp), %xmm0
	movups	-264(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-376(%rbp), %rdi
	callq	_mk_fn104
	movups	-656(%rbp), %xmm0
	movups	-640(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-376(%rbp), %xmm0
	movups	-360(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-624(%rbp), %rdi
	callq	_mk_fn93
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-376(%rbp), %xmm0
	movups	-360(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-592(%rbp), %rdi
	callq	_mk_fn93
	movaps	-400(%rbp), %xmm0
	movups	%xmm0, 144(%rsp)
	movaps	-416(%rbp), %xmm0
	movups	%xmm0, 128(%rsp)
	movaps	-480(%rbp), %xmm0
	movaps	-464(%rbp), %xmm1
	movdqa	-448(%rbp), %xmm2
	movdqa	-432(%rbp), %xmm3
	movdqu	%xmm3, 112(%rsp)
	movdqu	%xmm2, 96(%rsp)
	movups	%xmm1, 80(%rsp)
	movups	%xmm0, 64(%rsp)
	movups	-592(%rbp), %xmm0
	movups	-576(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movdqu	-624(%rbp), %xmm0
	movdqu	-608(%rbp), %xmm1
	movdqu	%xmm1, 16(%rsp)
	movdqu	%xmm0, (%rsp)
	leaq	-248(%rbp), %rdi
	callq	_mk_fn115
	movq	-184(%rbp), %r13
	movq	-176(%rbp), %rsi
	movq	-168(%rbp), %rbx
	movq	-160(%rbp), %r8
	movq	%rsi, %rax
	orq	%r13, %rax
	orq	%rbx, %rax
	orq	%r8, %rax
	je	LBB32_22
## %bb.13:
	movq	-248(%rbp), %rax
	movq	%rax, -48(%rbp)                 ## 8-byte Spill
	movq	-240(%rbp), %rax
	movq	%rax, -80(%rbp)                 ## 8-byte Spill
	movq	-232(%rbp), %rax
	movq	%rax, -72(%rbp)                 ## 8-byte Spill
	movq	-224(%rbp), %rax
	movq	%rax, -64(%rbp)                 ## 8-byte Spill
	movups	l_constinit.15+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.15(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-560(%rbp), %rdi
	movq	%r8, -144(%rbp)                 ## 8-byte Spill
	movq	%rsi, %r12
	callq	_mk_fn92
	movq	%r13, -136(%rbp)                ## 8-byte Spill
	movq	%r13, -312(%rbp)
	movq	%r12, -120(%rbp)                ## 8-byte Spill
	movq	%r12, -304(%rbp)
	movq	%rbx, -128(%rbp)                ## 8-byte Spill
	movq	%rbx, -296(%rbp)
	movq	-144(%rbp), %rbx                ## 8-byte Reload
	movq	%rbx, -288(%rbp)
	movups	-312(%rbp), %xmm0
	movups	-296(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movdqu	-560(%rbp), %xmm0
	movdqu	-544(%rbp), %xmm1
	movdqu	%xmm1, 16(%rsp)
	movdqu	%xmm0, (%rsp)
	leaq	-248(%rbp), %rdi
	callq	_mk_fn92
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	cmpq	-248(%rbp), %rax
	movq	-152(%rbp), %r13                ## 8-byte Reload
	movq	-56(%rbp), %rcx                 ## 8-byte Reload
	jne	LBB32_17
## %bb.14:
	movq	-80(%rbp), %rax                 ## 8-byte Reload
	cmpq	-240(%rbp), %rax
	jne	LBB32_17
## %bb.15:
	movq	-72(%rbp), %rax                 ## 8-byte Reload
	cmpq	-232(%rbp), %rax
	jne	LBB32_17
## %bb.16:
	movb	$1, %r12b
	movq	-64(%rbp), %rax                 ## 8-byte Reload
	cmpq	-224(%rbp), %rax
	je	LBB32_22
LBB32_17:
	xorl	%r12d, %r12d
	movabsq	$884452912994769582, %rax       ## imm = 0xC46353D039CDAAE
	cmpq	%rax, %r15
	movabsq	$4834901530490986875, %rax      ## imm = 0x4319055358E8617B
	adcq	$0, %rax
	cmpq	%rax, %rcx
	movl	$0, %eax
	sbbq	%rax, %rax
	setae	%al
	orq	%r13, %r14
	setne	%cl
	orb	%al, %cl
	jne	LBB32_22
## %bb.18:
	movups	l_constinit.95+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.95(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-248(%rbp), %rdi
	callq	_mk_fn94
	movups	l_constinit.15+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.15(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movups	-248(%rbp), %xmm0
	movups	-232(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-528(%rbp), %rdi
	callq	_mk_fn92
	movq	-136(%rbp), %rax                ## 8-byte Reload
	movq	%rax, -248(%rbp)
	movq	-120(%rbp), %rax                ## 8-byte Reload
	movq	%rax, -240(%rbp)
	movq	-128(%rbp), %rax                ## 8-byte Reload
	movq	%rax, -232(%rbp)
	movq	%rbx, -224(%rbp)
	movups	-248(%rbp), %xmm0
	movups	-232(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movdqu	-528(%rbp), %xmm0
	movdqu	-512(%rbp), %xmm1
	movdqu	%xmm1, 16(%rsp)
	movdqu	%xmm0, (%rsp)
	leaq	-344(%rbp), %rdi
	callq	_mk_fn92
	xorl	%r12d, %r12d
	movq	-48(%rbp), %rax                 ## 8-byte Reload
	cmpq	-344(%rbp), %rax
	jne	LBB32_22
## %bb.19:
	movq	-80(%rbp), %rax                 ## 8-byte Reload
	cmpq	-336(%rbp), %rax
	jne	LBB32_22
## %bb.20:
	movq	-64(%rbp), %rcx                 ## 8-byte Reload
	xorq	-320(%rbp), %rcx
	movq	-72(%rbp), %rax                 ## 8-byte Reload
	xorq	-328(%rbp), %rax
	orq	%rcx, %rax
	sete	%r12b
	jmp	LBB32_22
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn90
_mk_fn90:                               ## @mk_fn90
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
	movq	16(%rbp), %rsi
	xorl	%eax, %eax
	movq	%rsi, %rcx
	subq	48(%rbp), %rcx
	movl	$0, %r9d
	sbbq	%r9, %r9
	shrq	$63, %r9
	xorl	%r10d, %r10d
	addq	56(%rbp), %r9
	movq	24(%rbp), %r8
	setb	%r10b
	movq	%r8, %rdx
	subq	%r9, %rdx
	movl	$0, %r11d
	sbbq	%r10, %r11
	shrq	$63, %r11
	movq	32(%rbp), %r10
	xorl	%ebx, %ebx
	addq	64(%rbp), %r11
	setb	%bl
	movq	%r10, %r9
	subq	%r11, %r9
	movl	$0, %r15d
	sbbq	%rbx, %r15
	shrq	$63, %r15
	movq	40(%rbp), %r11
	xorl	%ebx, %ebx
	addq	72(%rbp), %r15
	setb	%bl
	movq	%r11, %r14
	subq	%r15, %r14
	sbbq	%rbx, %rax
	movq	%rax, %rbx
	shrq	$63, %rbx
	sarq	$63, %rax
	decq	%rbx
	andq	%rax, %rsi
	andq	%rbx, %rcx
	orq	%rsi, %rcx
	andq	%rax, %r8
	andq	%rbx, %rdx
	orq	%r8, %rdx
	andq	%rax, %r10
	andq	%rbx, %r9
	orq	%r10, %r9
	andq	%r11, %rax
	andq	%r14, %rbx
	orq	%rax, %rbx
	movq	%rcx, (%rdi)
	movq	%rdx, 8(%rdi)
	movq	%r9, 16(%rdi)
	movq	%rbx, 24(%rdi)
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn104
_mk_fn104:                              ## @mk_fn104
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
	subq	$168, %rsp
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	movups	l_constinit.98+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.98(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movaps	16(%rbp), %xmm0
	movaps	32(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-144(%rbp), %rdi
	callq	_mk_fn93
	movups	l_constinit.99(%rip), %xmm0
	movaps	%xmm0, -80(%rbp)
	movups	l_constinit.99+16(%rip), %xmm0
	movaps	%xmm0, -64(%rbp)
	movl	$255, %r12d
	leaq	-112(%rbp), %r14
	leaq	l_constinit.97(%rip), %r13
	leaq	-80(%rbp), %r15
	jmp	LBB34_1
	.p2align	4
LBB34_3:                                ##   in Loop: Header=BB34_1 Depth=1
	addq	$-1, %r12
	jae	LBB34_4
LBB34_1:                                ## =>This Inner Loop Header: Depth=1
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r14, %rdi
	callq	_mk_fn93
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movaps	%xmm1, -64(%rbp)
	movaps	%xmm0, -80(%rbp)
	movq	%r12, %rax
	shrq	$6, %rax
	movq	(%r13,%rax,8), %rax
	btq	%r12, %rax
	jae	LBB34_3
## %bb.2:                               ##   in Loop: Header=BB34_1 Depth=1
	movups	-144(%rbp), %xmm0
	movups	-128(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r15, %rdi
	callq	_mk_fn93
	jmp	LBB34_3
LBB34_4:
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	addq	$168, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn93
_mk_fn93:                               ## @mk_fn93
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
	movq	16(%rbp), %rdx
	movq	%rdx, -64(%rbp)                 ## 8-byte Spill
	movq	24(%rbp), %rsi
	movq	%rsi, -56(%rbp)                 ## 8-byte Spill
	movq	32(%rbp), %r9
	movq	%r9, -72(%rbp)                  ## 8-byte Spill
	movq	48(%rbp), %rcx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rax, %r10
	movq	%rdx, %r14
	movq	40(%rbp), %r8
	movq	%r8, -80(%rbp)                  ## 8-byte Spill
	movq	%rcx, %rax
	mulq	%rsi
	movq	%rdx, %r15
	movq	%rax, %rsi
	movq	%rcx, %rax
	mulq	%r9
	movq	%rdx, %r12
	movq	%rax, %r11
	movq	%rcx, %rax
	mulq	%r8
	movq	%rax, %r9
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	movabsq	$-3687945983376704433, %rax     ## imm = 0xCCD1C8AAEE00BC4F
	movq	%r10, %rbx
	imulq	%rax, %rbx
	movabsq	$-884452912994769583, %rcx      ## imm = 0xF3B9CAC2FC632551
	movq	%rbx, %rax
	mulq	%rcx
	movq	%rax, %r8
	movq	%rdx, %rcx
	movabsq	$-4834901526196019580, %rdx     ## imm = 0xBCE6FAADA7179E84
	movq	%rbx, %rax
	mulq	%rdx
	movq	%rdx, %r13
	addq	%r14, %rsi
	adcq	%r15, %r11
	adcq	%r12, %r9
	setb	%r12b
	addq	%rax, %rsi
	adcq	$0, %r13
	addq	%r10, %r8
	adcq	%rcx, %rsi
	adcq	$0, %r13
	movq	$-1, %rcx
	movq	%rbx, %rax
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r15
	addq	%r11, %r15
	adcq	$0, %rcx
	addq	%r13, %r15
	adcq	$0, %rcx
	movabsq	$-4294967296, %rdx              ## imm = 0xFFFFFFFF00000000
	movq	%rbx, %rax
	mulq	%rdx
	movq	%rdx, %r10
	movq	%rax, %r14
	addq	%r9, %r14
	adcq	$0, %r10
	addq	%rcx, %r14
	adcq	$0, %r10
	addb	$255, %r12b
	adcq	-48(%rbp), %r10                 ## 8-byte Folded Reload
	setb	-48(%rbp)                       ## 1-byte Folded Spill
	movq	56(%rbp), %r9
	movq	%r9, %rax
	mulq	-64(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %r8
	movq	%r9, %rax
	mulq	-56(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r12
	movq	%rax, %r11
	addq	%r15, %r11
	adcq	$0, %r12
	addq	%rsi, %r8
	adcq	%rcx, %r11
	adcq	$0, %r12
	movq	%r9, %rax
	mulq	-72(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %rbx
	addq	%r14, %rbx
	adcq	$0, %rcx
	addq	%r12, %rbx
	adcq	$0, %rcx
	movq	%r9, %rax
	mulq	-80(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rsi
	movq	%rax, %r14
	addq	%r10, %r14
	adcq	$0, %rsi
	addq	%rcx, %r14
	adcq	$0, %rsi
	movq	%r8, %r10
	movabsq	$-3687945983376704433, %rax     ## imm = 0xCCD1C8AAEE00BC4F
	imulq	%rax, %r10
	movq	%r10, %rax
	movabsq	$-884452912994769583, %rcx      ## imm = 0xF3B9CAC2FC632551
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r15
	movq	%r10, %rax
	movabsq	$-4834901526196019580, %rdx     ## imm = 0xBCE6FAADA7179E84
	mulq	%rdx
	movq	%rdx, %r13
	movq	%rax, %r9
	addq	%r11, %r9
	adcq	$0, %r13
	addq	%r8, %r15
	adcq	%rcx, %r9
	adcq	$0, %r13
	movq	%r10, %rax
	movq	$-1, %rcx
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r12
	addq	%rbx, %r12
	adcq	$0, %rcx
	addq	%r13, %r12
	adcq	$0, %rcx
	movq	%r10, %rax
	movabsq	$-4294967296, %rdx              ## imm = 0xFFFFFFFF00000000
	mulq	%rdx
	movq	%rdx, %r10
	movq	%rax, %r15
	addq	%r14, %r15
	adcq	$0, %r10
	addq	%rcx, %r15
	adcq	$0, %r10
	addb	$255, -48(%rbp)                 ## 1-byte Folded Spill
	adcq	%rsi, %r10
	setb	-48(%rbp)                       ## 1-byte Folded Spill
	movq	64(%rbp), %rsi
	movq	%rsi, %rax
	mulq	-64(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %r8
	movq	%rsi, %rax
	mulq	-56(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r14
	movq	%rax, %r11
	addq	%r12, %r11
	adcq	$0, %r14
	addq	%r9, %r8
	adcq	%rcx, %r11
	adcq	$0, %r14
	movq	%rsi, %rax
	mulq	-72(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %rbx
	addq	%r15, %rbx
	adcq	$0, %rcx
	addq	%r14, %rbx
	adcq	$0, %rcx
	movq	%rsi, %rax
	mulq	-80(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rsi
	movq	%rax, %r14
	addq	%r10, %r14
	adcq	$0, %rsi
	addq	%rcx, %r14
	adcq	$0, %rsi
	movq	%r8, %r10
	movabsq	$-3687945983376704433, %rax     ## imm = 0xCCD1C8AAEE00BC4F
	imulq	%rax, %r10
	movq	%r10, %rax
	movabsq	$-884452912994769583, %rcx      ## imm = 0xF3B9CAC2FC632551
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r15
	movq	%r10, %rax
	movabsq	$-4834901526196019580, %rdx     ## imm = 0xBCE6FAADA7179E84
	mulq	%rdx
	movq	%rdx, %r13
	movq	%rax, %r9
	addq	%r11, %r9
	adcq	$0, %r13
	addq	%r8, %r15
	adcq	%rcx, %r9
	adcq	$0, %r13
	movq	%r10, %rax
	movq	$-1, %rcx
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r12
	addq	%rbx, %r12
	adcq	$0, %rcx
	addq	%r13, %r12
	adcq	$0, %rcx
	movq	%r10, %rax
	movabsq	$-4294967296, %rdx              ## imm = 0xFFFFFFFF00000000
	mulq	%rdx
	movq	%rdx, %r10
	movq	%rax, %r15
	addq	%r14, %r15
	adcq	$0, %r10
	addq	%rcx, %r15
	adcq	$0, %r10
	addb	$255, -48(%rbp)                 ## 1-byte Folded Spill
	adcq	%rsi, %r10
	setb	%r13b
	movq	72(%rbp), %rsi
	movq	%rsi, %rax
	mulq	-64(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %r8
	movq	%rsi, %rax
	mulq	-56(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r14
	movq	%rax, %r11
	addq	%r12, %r11
	adcq	$0, %r14
	addq	%r9, %r8
	adcq	%rcx, %r11
	adcq	$0, %r14
	movq	%rsi, %rax
	mulq	-72(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %rcx
	movq	%rax, %rbx
	addq	%r15, %rbx
	adcq	$0, %rcx
	addq	%r14, %rbx
	adcq	$0, %rcx
	movq	%rsi, %rax
	mulq	-80(%rbp)                       ## 8-byte Folded Reload
	movq	%rdx, %r9
	movq	%rax, %r14
	addq	%r10, %r14
	adcq	$0, %r9
	addq	%rcx, %r14
	adcq	$0, %r9
	movabsq	$-3687945983376704433, %r12     ## imm = 0xCCD1C8AAEE00BC4F
	imulq	%r8, %r12
	movq	%r12, %rax
	movabsq	$-884452912994769583, %rcx      ## imm = 0xF3B9CAC2FC632551
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r10
	movq	%r12, %rax
	movabsq	$-4834901526196019580, %rdx     ## imm = 0xBCE6FAADA7179E84
	mulq	%rdx
	movq	%rdx, %r15
	movq	%rax, %rsi
	addq	%r11, %rsi
	adcq	$0, %r15
	addq	%r8, %r10
	adcq	%rcx, %rsi
	adcq	$0, %r15
	movq	%r12, %rax
	movq	$-1, %rcx
	mulq	%rcx
	movq	%rdx, %rcx
	movq	%rax, %r8
	addq	%rbx, %r8
	adcq	$0, %rcx
	addq	%r15, %r8
	adcq	$0, %rcx
	movq	%r12, %rax
	movabsq	$-4294967296, %rdx              ## imm = 0xFFFFFFFF00000000
	mulq	%rdx
	addq	%r14, %rax
	adcq	$0, %rdx
	addq	%rcx, %rax
	adcq	$0, %rdx
	addb	$255, %r13b
	adcq	%r9, %rdx
	setb	%bl
	xorl	%ecx, %ecx
	movabsq	$884452912994769583, %r9        ## imm = 0xC46353D039CDAAF
	addq	%rsi, %r9
	adcq	$-1, %rcx
	sarq	$63, %rcx
	movq	%rcx, %r11
	addq	%r8, %r11
	adcq	$0, %rcx
	movabsq	$4834901526196019580, %r10      ## imm = 0x4319055258E8617C
	addq	%r11, %r10
	adcq	$-1, %rcx
	sarq	$63, %rcx
	movq	%rax, %r11
	addq	%rcx, %r11
	adcq	$0, %rcx
	addq	$1, %r11
	adcq	$-1, %rcx
	sarq	$63, %rcx
	movq	%rdx, %r15
	addq	%rcx, %r15
	adcq	$0, %rcx
	movabsq	$4294967296, %r14               ## imm = 0x100000000
	addq	%r15, %r14
	adcq	$-1, %rcx
	sarq	$63, %rcx
	addb	$255, %bl
	movq	%rcx, %rbx
	adcq	$0, %rbx
	adcq	$0, %rcx
	sarq	$63, %rcx
	andq	%rcx, %rsi
	movq	%rcx, %rbx
	notq	%rbx
	andq	%rbx, %r9
	orq	%rsi, %r9
	andq	%rcx, %r8
	andq	%rbx, %r10
	orq	%r8, %r10
	andq	%rcx, %rax
	andq	%rbx, %r11
	orq	%rax, %r11
	andq	%rdx, %rcx
	andq	%r14, %rbx
	orq	%rcx, %rbx
	movq	%r9, (%rdi)
	movq	%r10, 8(%rdi)
	movq	%r11, 16(%rdi)
	movq	%rbx, 24(%rdi)
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn115
_mk_fn115:                              ## @mk_fn115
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
	pushq	%rax
	movl	$7032, %eax                     ## imm = 0x1B78
	callq	____chkstk_darwin
	subq	%rax, %rsp
	popq	%rax
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdi, %rbx
	leaq	80(%rbp), %r12
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -144(%rbp)
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	movups	l_constinit.203(%rip), %xmm1
	movaps	%xmm1, -112(%rbp)
	movups	l_constinit.203+16(%rip), %xmm2
	movaps	%xmm2, -96(%rbp)
	movaps	%xmm0, -3248(%rbp)
	movaps	%xmm0, -3264(%rbp)
	movaps	%xmm2, -3280(%rbp)
	movaps	%xmm1, -3296(%rbp)
	movaps	%xmm0, -3312(%rbp)
	movaps	%xmm0, -3328(%rbp)
	leaq	-3136(%rbp), %r13
	movaps	%xmm0, -3056(%rbp)
	movaps	%xmm0, -3072(%rbp)
	movaps	%xmm2, -3088(%rbp)
	movaps	%xmm1, -3104(%rbp)
	movaps	%xmm0, -3120(%rbp)
	movaps	%xmm0, -3136(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2960(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2976(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2992(%rbp)
	movaps	%xmm2, -3008(%rbp)
	movaps	%xmm1, -3024(%rbp)
	movaps	%xmm0, -3040(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2864(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2880(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2896(%rbp)
	movaps	%xmm2, -2912(%rbp)
	movaps	%xmm1, -2928(%rbp)
	movaps	%xmm0, -2944(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2768(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2784(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2800(%rbp)
	movaps	%xmm2, -2816(%rbp)
	movaps	%xmm1, -2832(%rbp)
	movaps	%xmm0, -2848(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2672(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2688(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2704(%rbp)
	movaps	%xmm2, -2720(%rbp)
	movaps	%xmm1, -2736(%rbp)
	movaps	%xmm0, -2752(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2576(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2592(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2608(%rbp)
	movaps	%xmm2, -2624(%rbp)
	movaps	%xmm1, -2640(%rbp)
	movaps	%xmm0, -2656(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2480(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2496(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2512(%rbp)
	movaps	%xmm2, -2528(%rbp)
	movaps	%xmm1, -2544(%rbp)
	movaps	%xmm0, -2560(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2384(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2400(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2416(%rbp)
	movaps	%xmm2, -2432(%rbp)
	movaps	%xmm1, -2448(%rbp)
	movaps	%xmm0, -2464(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2288(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2304(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2320(%rbp)
	movaps	%xmm2, -2336(%rbp)
	movaps	%xmm1, -2352(%rbp)
	movaps	%xmm0, -2368(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2192(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2208(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2224(%rbp)
	movaps	%xmm2, -2240(%rbp)
	movaps	%xmm1, -2256(%rbp)
	movaps	%xmm0, -2272(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2096(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2112(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2128(%rbp)
	movaps	%xmm2, -2144(%rbp)
	movaps	%xmm1, -2160(%rbp)
	movaps	%xmm0, -2176(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -2000(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -2016(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -2032(%rbp)
	movaps	%xmm2, -2048(%rbp)
	movaps	%xmm1, -2064(%rbp)
	movaps	%xmm0, -2080(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -1904(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -1920(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -1936(%rbp)
	movaps	%xmm2, -1952(%rbp)
	movaps	%xmm1, -1968(%rbp)
	movaps	%xmm0, -1984(%rbp)
	movaps	-64(%rbp), %xmm0
	movaps	%xmm0, -1808(%rbp)
	movaps	-80(%rbp), %xmm0
	movaps	%xmm0, -1824(%rbp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	%xmm3, -1840(%rbp)
	movaps	%xmm2, -1856(%rbp)
	movaps	%xmm1, -1872(%rbp)
	movaps	%xmm0, -1888(%rbp)
	movaps	160(%rbp), %xmm0
	movaps	%xmm0, -3152(%rbp)
	movaps	144(%rbp), %xmm0
	movaps	%xmm0, -3168(%rbp)
	movaps	80(%rbp), %xmm0
	movaps	96(%rbp), %xmm1
	movaps	112(%rbp), %xmm2
	movaps	128(%rbp), %xmm3
	movaps	%xmm3, -3184(%rbp)
	movaps	%xmm2, -3200(%rbp)
	movaps	%xmm1, -3216(%rbp)
	movaps	%xmm0, -3232(%rbp)
	movl	$2, %r14d
	jmp	LBB36_1
	.p2align	4
LBB36_3:                                ##   in Loop: Header=BB36_1 Depth=1
	leal	-1(%r14), %eax
	andl	$14, %eax
	leaq	(%rax,%rax,2), %rax
	shll	$5, %eax
	movups	80(%r12), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	64(%r12), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	(%r12), %xmm0
	movups	16(%r12), %xmm1
	movups	32(%r12), %xmm2
	movups	48(%r12), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	-3248(%rbp,%rax), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-3264(%rbp,%rax), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-3328(%rbp,%rax), %xmm0
	movups	-3312(%rbp,%rax), %xmm1
	movups	-3296(%rbp,%rax), %xmm2
	movups	-3280(%rbp,%rax), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-1792(%rbp), %r15
	movq	%r15, %rdi
	callq	_mk_fn108
LBB36_4:                                ##   in Loop: Header=BB36_1 Depth=1
	incq	%r14
	movups	80(%r15), %xmm0
	movups	%xmm0, 80(%r13)
	movups	64(%r15), %xmm0
	movups	%xmm0, 64(%r13)
	movups	(%r15), %xmm0
	movups	16(%r15), %xmm1
	movups	32(%r15), %xmm2
	movups	48(%r15), %xmm3
	movups	%xmm3, 48(%r13)
	movups	%xmm2, 32(%r13)
	movups	%xmm1, 16(%r13)
	movups	%xmm0, (%r13)
	addq	$96, %r13
	cmpq	$16, %r14
	je	LBB36_5
LBB36_1:                                ## =>This Inner Loop Header: Depth=1
	testb	$1, %r14b
	jne	LBB36_3
## %bb.2:                               ##   in Loop: Header=BB36_1 Depth=1
	movq	%r14, %rax
	shrq	%rax
	leaq	(%rax,%rax,2), %rax
	shlq	$5, %rax
	movups	-3248(%rbp,%rax), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-3264(%rbp,%rax), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-3328(%rbp,%rax), %xmm0
	movups	-3312(%rbp,%rax), %xmm1
	movups	-3296(%rbp,%rax), %xmm2
	movups	-3280(%rbp,%rax), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-6880(%rbp), %r15
	movq	%r15, %rdi
	callq	_mk_fn109
	jmp	LBB36_4
LBB36_5:
	xorps	%xmm2, %xmm2
	movaps	%xmm2, -3808(%rbp)
	movaps	%xmm2, -3792(%rbp)
	movaps	%xmm2, -3744(%rbp)
	movaps	%xmm2, -3728(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -3776(%rbp)
	movups	l_constinit.203+16(%rip), %xmm1
	movaps	%xmm1, -3760(%rbp)
	movups	%xmm2, (%rbx)
	movups	%xmm2, 16(%rbx)
	movups	%xmm0, 32(%rbx)
	movups	%xmm1, 48(%rbx)
	movups	%xmm2, 64(%rbx)
	movups	%xmm2, 80(%rbx)
	leaq	-5248(%rbp), %r12
	movl	$252, %r14d
	movl	$63, %r15d
	jmp	LBB36_6
	.p2align	4
LBB36_12:                               ##   in Loop: Header=BB36_6 Depth=1
	addq	$-4, %r14
	addq	$-1, %r15
	jae	LBB36_13
LBB36_6:                                ## =>This Inner Loop Header: Depth=1
	cmpq	$63, %r15
	je	LBB36_8
## %bb.7:                               ##   in Loop: Header=BB36_6 Depth=1
	movups	80(%rbx), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-1792(%rbp), %rdi
	callq	_mk_fn109
	movups	-1712(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-1728(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-1792(%rbp), %xmm0
	movups	-1776(%rbp), %xmm1
	movups	-1760(%rbp), %xmm2
	movups	-1744(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-144(%rbp), %rdi
	callq	_mk_fn109
	movups	-64(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-80(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-144(%rbp), %xmm0
	movups	-128(%rbp), %xmm1
	movups	-112(%rbp), %xmm2
	movups	-96(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-3712(%rbp), %rdi
	callq	_mk_fn109
	movups	-3632(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-3648(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	-3712(%rbp), %xmm0
	movups	-3696(%rbp), %xmm1
	movups	-3680(%rbp), %xmm2
	movups	-3664(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-3616(%rbp), %rdi
	callq	_mk_fn109
	movups	-3536(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-3552(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-3616(%rbp), %xmm0
	movups	-3600(%rbp), %xmm1
	movups	-3584(%rbp), %xmm2
	movups	-3568(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
LBB36_8:                                ##   in Loop: Header=BB36_6 Depth=1
	movq	%r15, %rdx
	shrq	$4, %rdx
	leaq	16(%rbp), %rax
	movq	(%rax,%rdx,8), %rax
	movl	%r14d, %r13d
	andl	$60, %r13d
	movl	%r13d, %ecx
	shrq	%cl, %rax
	andq	$15, %rax
	je	LBB36_10
## %bb.9:                               ##   in Loop: Header=BB36_6 Depth=1
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -1680(%rbp)
	movaps	%xmm0, -1696(%rbp)
	movq	%rax, -152(%rbp)                ## 8-byte Spill
	leaq	-1664(%rbp), %rax
	movups	%xmm0, 48(%rax)
	movups	%xmm0, 32(%rax)
	movups	l_constinit.203+16(%rip), %xmm5
	movups	%xmm5, 16(%rax)
	movups	l_constinit.203(%rip), %xmm4
	movups	%xmm4, (%rax)
	movaps	-1696(%rbp), %xmm0
	movaps	-1680(%rbp), %xmm1
	movaps	-1664(%rbp), %xmm2
	movaps	-1648(%rbp), %xmm3
	movaps	%xmm0, -5344(%rbp)
	movaps	%xmm1, -5328(%rbp)
	movaps	%xmm2, -5312(%rbp)
	movaps	%xmm3, -5296(%rbp)
	movaps	-1632(%rbp), %xmm0
	movaps	%xmm0, -5280(%rbp)
	movaps	-1616(%rbp), %xmm0
	movaps	%xmm0, -5264(%rbp)
	movups	l_constinit.159+16(%rip), %xmm0
	movaps	%xmm0, -1584(%rbp)
	movups	l_constinit.159(%rip), %xmm0
	movaps	%xmm0, -1600(%rbp)
	movups	l_constinit.160+16(%rip), %xmm0
	leaq	-1568(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.160(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-1520(%rbp), %xmm0
	movups	%xmm0, 80(%r12)
	movaps	-1536(%rbp), %xmm0
	movups	%xmm0, 64(%r12)
	movaps	-1600(%rbp), %xmm0
	movaps	-1584(%rbp), %xmm1
	movaps	-1568(%rbp), %xmm2
	movaps	-1552(%rbp), %xmm3
	movups	%xmm3, 48(%r12)
	movups	%xmm2, 32(%r12)
	movups	%xmm1, 16(%r12)
	movups	%xmm0, (%r12)
	movups	l_constinit.162+16(%rip), %xmm0
	movaps	%xmm0, -1488(%rbp)
	movups	l_constinit.162(%rip), %xmm0
	movaps	%xmm0, -1504(%rbp)
	movups	l_constinit.163+16(%rip), %xmm0
	leaq	-1472(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.163(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-1424(%rbp), %xmm0
	movups	%xmm0, 176(%r12)
	movaps	-1440(%rbp), %xmm0
	movups	%xmm0, 160(%r12)
	movaps	-1504(%rbp), %xmm0
	movaps	-1488(%rbp), %xmm1
	movaps	-1472(%rbp), %xmm2
	movaps	-1456(%rbp), %xmm3
	movups	%xmm3, 144(%r12)
	movups	%xmm2, 128(%r12)
	movups	%xmm1, 112(%r12)
	movups	%xmm0, 96(%r12)
	movups	l_constinit.165+16(%rip), %xmm0
	movaps	%xmm0, -1392(%rbp)
	movups	l_constinit.165(%rip), %xmm0
	movaps	%xmm0, -1408(%rbp)
	movups	l_constinit.166+16(%rip), %xmm0
	leaq	-1376(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.166(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-1328(%rbp), %xmm0
	movups	%xmm0, 272(%r12)
	movaps	-1344(%rbp), %xmm0
	movups	%xmm0, 256(%r12)
	movaps	-1408(%rbp), %xmm0
	movaps	-1392(%rbp), %xmm1
	movaps	-1376(%rbp), %xmm2
	movaps	-1360(%rbp), %xmm3
	movups	%xmm3, 240(%r12)
	movups	%xmm2, 224(%r12)
	movups	%xmm1, 208(%r12)
	movups	%xmm0, 192(%r12)
	movups	l_constinit.168+16(%rip), %xmm0
	movaps	%xmm0, -1296(%rbp)
	movups	l_constinit.168(%rip), %xmm0
	movaps	%xmm0, -1312(%rbp)
	movups	l_constinit.169+16(%rip), %xmm0
	leaq	-1280(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.169(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-1232(%rbp), %xmm0
	movups	%xmm0, 368(%r12)
	movaps	-1248(%rbp), %xmm0
	movups	%xmm0, 352(%r12)
	movaps	-1312(%rbp), %xmm0
	movaps	-1296(%rbp), %xmm1
	movaps	-1280(%rbp), %xmm2
	movaps	-1264(%rbp), %xmm3
	movups	%xmm3, 336(%r12)
	movups	%xmm2, 320(%r12)
	movups	%xmm1, 304(%r12)
	movups	%xmm0, 288(%r12)
	movups	l_constinit.171+16(%rip), %xmm0
	movaps	%xmm0, -1200(%rbp)
	movups	l_constinit.171(%rip), %xmm0
	movaps	%xmm0, -1216(%rbp)
	movups	l_constinit.172+16(%rip), %xmm0
	leaq	-1184(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.172(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-1136(%rbp), %xmm0
	movups	%xmm0, 464(%r12)
	movaps	-1152(%rbp), %xmm0
	movups	%xmm0, 448(%r12)
	movaps	-1216(%rbp), %xmm0
	movaps	-1200(%rbp), %xmm1
	movaps	-1184(%rbp), %xmm2
	movaps	-1168(%rbp), %xmm3
	movups	%xmm3, 432(%r12)
	movups	%xmm2, 416(%r12)
	movups	%xmm1, 400(%r12)
	movups	%xmm0, 384(%r12)
	movups	l_constinit.174+16(%rip), %xmm0
	movaps	%xmm0, -1104(%rbp)
	movups	l_constinit.174(%rip), %xmm0
	movaps	%xmm0, -1120(%rbp)
	movups	l_constinit.175+16(%rip), %xmm0
	leaq	-1088(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.175(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-1040(%rbp), %xmm0
	movups	%xmm0, 560(%r12)
	movaps	-1056(%rbp), %xmm0
	movups	%xmm0, 544(%r12)
	movaps	-1120(%rbp), %xmm0
	movaps	-1104(%rbp), %xmm1
	movaps	-1088(%rbp), %xmm2
	movaps	-1072(%rbp), %xmm3
	movups	%xmm3, 528(%r12)
	movups	%xmm2, 512(%r12)
	movups	%xmm1, 496(%r12)
	movups	%xmm0, 480(%r12)
	movups	l_constinit.177+16(%rip), %xmm0
	movaps	%xmm0, -1008(%rbp)
	movups	l_constinit.177(%rip), %xmm0
	movaps	%xmm0, -1024(%rbp)
	movups	l_constinit.178+16(%rip), %xmm0
	leaq	-992(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.178(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-944(%rbp), %xmm0
	movups	%xmm0, 656(%r12)
	movaps	-960(%rbp), %xmm0
	movups	%xmm0, 640(%r12)
	movaps	-1024(%rbp), %xmm0
	movaps	-1008(%rbp), %xmm1
	movaps	-992(%rbp), %xmm2
	movaps	-976(%rbp), %xmm3
	movups	%xmm3, 624(%r12)
	movups	%xmm2, 608(%r12)
	movups	%xmm1, 592(%r12)
	movups	%xmm0, 576(%r12)
	movups	l_constinit.180+16(%rip), %xmm0
	movaps	%xmm0, -912(%rbp)
	movups	l_constinit.180(%rip), %xmm0
	movaps	%xmm0, -928(%rbp)
	movups	l_constinit.181+16(%rip), %xmm0
	leaq	-896(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.181(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-848(%rbp), %xmm0
	movups	%xmm0, 752(%r12)
	movaps	-864(%rbp), %xmm0
	movups	%xmm0, 736(%r12)
	movaps	-928(%rbp), %xmm0
	movaps	-912(%rbp), %xmm1
	movaps	-896(%rbp), %xmm2
	movaps	-880(%rbp), %xmm3
	movups	%xmm3, 720(%r12)
	movups	%xmm2, 704(%r12)
	movups	%xmm1, 688(%r12)
	movups	%xmm0, 672(%r12)
	movups	l_constinit.183+16(%rip), %xmm0
	movaps	%xmm0, -816(%rbp)
	movups	l_constinit.183(%rip), %xmm0
	movaps	%xmm0, -832(%rbp)
	movups	l_constinit.184+16(%rip), %xmm0
	leaq	-800(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.184(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-752(%rbp), %xmm0
	movups	%xmm0, 848(%r12)
	movaps	-768(%rbp), %xmm0
	movups	%xmm0, 832(%r12)
	movaps	-832(%rbp), %xmm0
	movaps	-816(%rbp), %xmm1
	movaps	-800(%rbp), %xmm2
	movaps	-784(%rbp), %xmm3
	movups	%xmm3, 816(%r12)
	movups	%xmm2, 800(%r12)
	movups	%xmm1, 784(%r12)
	movups	%xmm0, 768(%r12)
	movups	l_constinit.186+16(%rip), %xmm0
	movaps	%xmm0, -720(%rbp)
	movups	l_constinit.186(%rip), %xmm0
	movaps	%xmm0, -736(%rbp)
	movups	l_constinit.187+16(%rip), %xmm0
	leaq	-704(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.187(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-656(%rbp), %xmm0
	movups	%xmm0, 944(%r12)
	movaps	-672(%rbp), %xmm0
	movups	%xmm0, 928(%r12)
	movaps	-736(%rbp), %xmm0
	movaps	-720(%rbp), %xmm1
	movaps	-704(%rbp), %xmm2
	movaps	-688(%rbp), %xmm3
	movups	%xmm3, 912(%r12)
	movups	%xmm2, 896(%r12)
	movups	%xmm1, 880(%r12)
	movups	%xmm0, 864(%r12)
	movups	l_constinit.189+16(%rip), %xmm0
	movaps	%xmm0, -624(%rbp)
	movups	l_constinit.189(%rip), %xmm0
	movaps	%xmm0, -640(%rbp)
	movups	l_constinit.190+16(%rip), %xmm0
	leaq	-608(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.190(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-560(%rbp), %xmm0
	movups	%xmm0, 1040(%r12)
	movaps	-576(%rbp), %xmm0
	movups	%xmm0, 1024(%r12)
	movaps	-640(%rbp), %xmm0
	movaps	-624(%rbp), %xmm1
	movaps	-608(%rbp), %xmm2
	movaps	-592(%rbp), %xmm3
	movups	%xmm3, 1008(%r12)
	movups	%xmm2, 992(%r12)
	movups	%xmm1, 976(%r12)
	movups	%xmm0, 960(%r12)
	movups	l_constinit.192+16(%rip), %xmm0
	movaps	%xmm0, -528(%rbp)
	movups	l_constinit.192(%rip), %xmm0
	movaps	%xmm0, -544(%rbp)
	movups	l_constinit.193+16(%rip), %xmm0
	leaq	-512(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.193(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-464(%rbp), %xmm0
	movups	%xmm0, 1136(%r12)
	movaps	-480(%rbp), %xmm0
	movups	%xmm0, 1120(%r12)
	movaps	-544(%rbp), %xmm0
	movaps	-528(%rbp), %xmm1
	movaps	-512(%rbp), %xmm2
	movaps	-496(%rbp), %xmm3
	movups	%xmm3, 1104(%r12)
	movups	%xmm2, 1088(%r12)
	movups	%xmm1, 1072(%r12)
	movups	%xmm0, 1056(%r12)
	movups	l_constinit.195+16(%rip), %xmm0
	movaps	%xmm0, -432(%rbp)
	movups	l_constinit.195(%rip), %xmm0
	movaps	%xmm0, -448(%rbp)
	movups	l_constinit.196+16(%rip), %xmm0
	leaq	-416(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.196(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-368(%rbp), %xmm0
	movups	%xmm0, 1232(%r12)
	movaps	-384(%rbp), %xmm0
	movups	%xmm0, 1216(%r12)
	movaps	-448(%rbp), %xmm0
	movaps	-432(%rbp), %xmm1
	movaps	-416(%rbp), %xmm2
	movaps	-400(%rbp), %xmm3
	movups	%xmm3, 1200(%r12)
	movups	%xmm2, 1184(%r12)
	movups	%xmm1, 1168(%r12)
	movups	%xmm0, 1152(%r12)
	movups	l_constinit.198+16(%rip), %xmm0
	movaps	%xmm0, -336(%rbp)
	movups	l_constinit.198(%rip), %xmm0
	movaps	%xmm0, -352(%rbp)
	movups	l_constinit.199+16(%rip), %xmm0
	leaq	-320(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.199(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-272(%rbp), %xmm0
	movups	%xmm0, 1328(%r12)
	movaps	-288(%rbp), %xmm0
	movups	%xmm0, 1312(%r12)
	movaps	-352(%rbp), %xmm0
	movaps	-336(%rbp), %xmm1
	movaps	-320(%rbp), %xmm2
	movaps	-304(%rbp), %xmm3
	movups	%xmm3, 1296(%r12)
	movups	%xmm2, 1280(%r12)
	movups	%xmm1, 1264(%r12)
	movups	%xmm0, 1248(%r12)
	movups	l_constinit.201+16(%rip), %xmm0
	movaps	%xmm0, -240(%rbp)
	movups	l_constinit.201(%rip), %xmm0
	movaps	%xmm0, -256(%rbp)
	movups	l_constinit.202+16(%rip), %xmm0
	leaq	-224(%rbp), %rax
	movups	%xmm0, 16(%rax)
	movups	l_constinit.202(%rip), %xmm0
	movups	%xmm0, (%rax)
	movups	%xmm5, 48(%rax)
	movups	%xmm4, 32(%rax)
	movaps	-176(%rbp), %xmm0
	movups	%xmm0, 1424(%r12)
	movaps	-192(%rbp), %xmm0
	movups	%xmm0, 1408(%r12)
	movaps	-256(%rbp), %xmm0
	movaps	-240(%rbp), %xmm1
	movaps	-224(%rbp), %xmm2
	movaps	-208(%rbp), %xmm3
	movups	%xmm3, 1392(%r12)
	movups	%xmm2, 1376(%r12)
	movups	%xmm1, 1360(%r12)
	movups	%xmm0, 1344(%r12)
	movq	%r15, -160(%rbp)                ## 8-byte Spill
	movq	%r14, %r15
	movq	%rdx, %r14
	movl	$1536, %edx                     ## imm = 0x600
	leaq	-6880(%rbp), %rdi
	leaq	-5344(%rbp), %rsi
	callq	_memcpy
	movq	-152(%rbp), %rax                ## 8-byte Reload
	leaq	(%rax,%rax,2), %rax
	shll	$5, %eax
	movups	-6800(%rbp,%rax), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	-6816(%rbp,%rax), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	-6880(%rbp,%rax), %xmm0
	movups	-6864(%rbp,%rax), %xmm1
	movups	-6848(%rbp,%rax), %xmm2
	movups	-6832(%rbp,%rax), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	movups	80(%rbx), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-3520(%rbp), %rdi
	callq	_mk_fn108
	movq	%r14, %rdx
	movq	%r15, %r14
	movq	-160(%rbp), %r15                ## 8-byte Reload
	movups	-3440(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-3456(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-3520(%rbp), %xmm0
	movups	-3504(%rbp), %xmm1
	movups	-3488(%rbp), %xmm2
	movups	-3472(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
LBB36_10:                               ##   in Loop: Header=BB36_6 Depth=1
	leaq	48(%rbp), %rax
	movq	(%rax,%rdx,8), %rax
	movl	%r13d, %ecx
	shrq	%cl, %rax
	andq	$15, %rax
	je	LBB36_12
## %bb.11:                              ##   in Loop: Header=BB36_6 Depth=1
	leaq	(%rax,%rax,2), %rax
	shll	$5, %eax
	movups	80(%rbx), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	64(%rbx), %xmm0
	movups	%xmm0, 64(%rsp)
	movups	(%rbx), %xmm0
	movups	16(%rbx), %xmm1
	movups	32(%rbx), %xmm2
	movups	48(%rbx), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movups	-3248(%rbp,%rax), %xmm0
	movups	%xmm0, 176(%rsp)
	movups	-3264(%rbp,%rax), %xmm0
	movups	%xmm0, 160(%rsp)
	movups	-3328(%rbp,%rax), %xmm0
	movups	-3312(%rbp,%rax), %xmm1
	movups	-3296(%rbp,%rax), %xmm2
	movups	-3280(%rbp,%rax), %xmm3
	movups	%xmm3, 144(%rsp)
	movups	%xmm2, 128(%rsp)
	movups	%xmm1, 112(%rsp)
	movups	%xmm0, 96(%rsp)
	leaq	-3424(%rbp), %rdi
	callq	_mk_fn108
	movups	-3344(%rbp), %xmm0
	movups	%xmm0, 80(%rbx)
	movups	-3360(%rbp), %xmm0
	movups	%xmm0, 64(%rbx)
	movups	-3424(%rbp), %xmm0
	movups	-3408(%rbp), %xmm1
	movups	-3392(%rbp), %xmm2
	movups	-3376(%rbp), %xmm3
	movups	%xmm3, 48(%rbx)
	movups	%xmm2, 32(%rbx)
	movups	%xmm1, 16(%rbx)
	movups	%xmm0, (%rbx)
	jmp	LBB36_12
LBB36_13:
	addq	$7032, %rsp                     ## imm = 0x1B78
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn124
_mk_fn124:                              ## @mk_fn124
	.cfi_startproc
## %bb.0:
	movq	%rcx, %r8
	movq	%rdx, %r11
	cmpb	$0, (%rdi,%rsi)
	je	LBB37_2
## %bb.1:
	xorl	%r10d, %r10d
	jmp	LBB37_32
LBB37_2:
	movl	$1, %r10d
	cmpb	$0, 1(%rsi,%rdi)
	jne	LBB37_32
## %bb.3:
	movl	$2, %r10d
	cmpb	$0, 2(%rsi,%rdi)
	jne	LBB37_32
## %bb.4:
	movl	$3, %r10d
	cmpb	$0, 3(%rsi,%rdi)
	jne	LBB37_32
## %bb.5:
	movl	$4, %r10d
	cmpb	$0, 4(%rsi,%rdi)
	jne	LBB37_32
## %bb.6:
	movl	$5, %r10d
	cmpb	$0, 5(%rsi,%rdi)
	jne	LBB37_32
## %bb.7:
	movl	$6, %r10d
	cmpb	$0, 6(%rsi,%rdi)
	jne	LBB37_32
## %bb.8:
	movl	$7, %r10d
	cmpb	$0, 7(%rsi,%rdi)
	jne	LBB37_32
## %bb.9:
	movl	$8, %r10d
	cmpb	$0, 8(%rsi,%rdi)
	jne	LBB37_32
## %bb.10:
	movl	$9, %r10d
	cmpb	$0, 9(%rsi,%rdi)
	jne	LBB37_32
## %bb.11:
	movl	$10, %r10d
	cmpb	$0, 10(%rsi,%rdi)
	jne	LBB37_32
## %bb.12:
	movl	$11, %r10d
	cmpb	$0, 11(%rsi,%rdi)
	jne	LBB37_32
## %bb.13:
	movl	$12, %r10d
	cmpb	$0, 12(%rsi,%rdi)
	jne	LBB37_32
## %bb.14:
	movl	$13, %r10d
	cmpb	$0, 13(%rsi,%rdi)
	jne	LBB37_32
## %bb.15:
	movl	$14, %r10d
	cmpb	$0, 14(%rsi,%rdi)
	jne	LBB37_32
## %bb.16:
	movl	$15, %r10d
	cmpb	$0, 15(%rsi,%rdi)
	jne	LBB37_32
## %bb.17:
	movl	$16, %r10d
	cmpb	$0, 16(%rsi,%rdi)
	jne	LBB37_32
## %bb.18:
	movl	$17, %r10d
	cmpb	$0, 17(%rsi,%rdi)
	jne	LBB37_32
## %bb.19:
	movl	$18, %r10d
	cmpb	$0, 18(%rsi,%rdi)
	jne	LBB37_32
## %bb.20:
	movl	$19, %r10d
	cmpb	$0, 19(%rsi,%rdi)
	jne	LBB37_32
## %bb.21:
	movl	$20, %r10d
	cmpb	$0, 20(%rsi,%rdi)
	jne	LBB37_32
## %bb.22:
	movl	$21, %r10d
	cmpb	$0, 21(%rsi,%rdi)
	jne	LBB37_32
## %bb.23:
	movl	$22, %r10d
	cmpb	$0, 22(%rsi,%rdi)
	jne	LBB37_32
## %bb.24:
	movl	$23, %r10d
	cmpb	$0, 23(%rsi,%rdi)
	jne	LBB37_32
## %bb.25:
	movl	$24, %r10d
	cmpb	$0, 24(%rsi,%rdi)
	jne	LBB37_32
## %bb.26:
	movl	$25, %r10d
	cmpb	$0, 25(%rsi,%rdi)
	jne	LBB37_32
## %bb.27:
	movl	$26, %r10d
	cmpb	$0, 26(%rsi,%rdi)
	jne	LBB37_32
## %bb.28:
	movl	$27, %r10d
	cmpb	$0, 27(%rsi,%rdi)
	jne	LBB37_32
## %bb.29:
	movl	$28, %r10d
	cmpb	$0, 28(%rsi,%rdi)
	jne	LBB37_32
## %bb.30:
	movl	$29, %r10d
	cmpb	$0, 29(%rsi,%rdi)
	jne	LBB37_32
## %bb.31:
	xorl	%r10d, %r10d
	cmpb	$1, 30(%rsi,%rdi)
	adcq	$30, %r10
LBB37_32:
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
	movl	$32, %r15d
	subq	%r10, %r15
	addq	%r10, %rsi
	movzbl	(%rdi,%rsi), %ecx
	movl	%ecx, %r14d
	shrl	$7, %r14d
	movabsq	$-2049638230412172401, %r12     ## imm = 0xE38E38E38E38E38F
	movq	%r8, %rax
	mulq	%r12
	shrq	$3, %rdx
	andq	$-8, %rdx
	leaq	(%rdx,%rdx,8), %rax
	movq	%r8, %rdx
	subq	%rax, %rdx
	movb	$2, (%r11,%rdx)
	leaq	1(%r8), %rax
	mulq	%r12
	shrq	$3, %rdx
	andq	$-8, %rdx
	leaq	(%rdx,%rdx,8), %rax
	negq	%rax
	addq	%r8, %rax
	incq	%rax
	leal	(%r15,%r14), %edx
	movb	%dl, (%r11,%rax)
	testb	%cl, %cl
	jns	LBB37_34
## %bb.33:
	leaq	2(%r8), %r9
	movq	%r9, %rax
	mulq	%r12
	shrq	$3, %rdx
	andq	$-8, %rdx
	leaq	(%rdx,%rdx,8), %rax
	subq	%rax, %r9
	movb	$0, (%r11,%r9)
LBB37_34:
	leaq	(%r8,%r14), %rdx
	addq	$2, %rdx
	movq	%r10, -72(%rbp)                 ## 8-byte Spill
	cmpq	$31, %r10
	movq	%r8, -80(%rbp)                  ## 8-byte Spill
	movq	%r11, -56(%rbp)                 ## 8-byte Spill
	movq	%r15, -64(%rbp)                 ## 8-byte Spill
	movq	%rdx, -48(%rbp)                 ## 8-byte Spill
	jne	LBB37_36
## %bb.35:
	xorl	%r13d, %r13d
	jmp	LBB37_38
LBB37_36:
                                        ## kill: def $r15d killed $r15d killed $r15 def $r15
	andl	$62, %r15d
	leaq	(%r8,%r14), %rax
	leaq	(%r8,%r14), %r10
	addq	$3, %r10
	leaq	(%r11,%rax), %r9
	addq	$3, %r9
	leaq	(%r11,%rax), %rcx
	addq	$2, %rcx
	xorl	%r13d, %r13d
	movq	%rdx, %r11
	.p2align	4
LBB37_37:                               ## =>This Inner Loop Header: Depth=1
	movq	%r10, %rax
	mulq	%r12
	shrq	$3, %rdx
	andq	$-8, %rdx
	leaq	(%rdx,%rdx,8), %r8
	movq	%r9, %rbx
	movq	%r11, %rax
	mulq	%r12
	subq	%r8, %rbx
	shrq	$3, %rdx
	andq	$-8, %rdx
	leaq	(%rdx,%rdx,8), %rax
	movq	%rcx, %rdx
	subq	%rax, %rdx
	leaq	(%rsi,%r13), %rax
	movl	%eax, %r8d
	andl	$63, %r8d
	movzbl	(%rdi,%r8), %r8d
	movb	%r8b, (%rdx,%r13)
	incl	%eax
	andl	$63, %eax
	movzbl	(%rdi,%rax), %eax
	movb	%al, (%rbx,%r13)
	addq	$2, %r13
	addq	$2, %r10
	addq	$2, %r11
	cmpq	%r13, %r15
	jne	LBB37_37
LBB37_38:
	testb	$1, -64(%rbp)                   ## 1-byte Folded Reload
	je	LBB37_40
## %bb.39:
	movq	-48(%rbp), %r8                  ## 8-byte Reload
	addq	%r13, %r8
	movq	%r8, %rax
	mulq	%r12
	shrq	$3, %rdx
	andq	$-8, %rdx
	leaq	(%rdx,%rdx,8), %rax
	subq	%rax, %r8
	addl	%esi, %r13d
	andl	$63, %r13d
	movzbl	(%rdi,%r13), %eax
	movq	-56(%rbp), %rcx                 ## 8-byte Reload
	movb	%al, (%rcx,%r8)
LBB37_40:
	movq	-80(%rbp), %rax                 ## 8-byte Reload
	subq	-72(%rbp), %rax                 ## 8-byte Folded Reload
	addq	%r14, %rax
	addq	$34, %rax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn125
_mk_fn125:                              ## @mk_fn125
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
	subq	$3592, %rsp                     ## imm = 0xE08
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rcx, %r12
	movq	%rdx, %r15
	movq	%rsi, %r14
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, -336(%rbp)
	movdqa	%xmm0, -320(%rbp)
	leaq	-336(%rbp), %rsi
	callq	_mk_fn120
	testb	%al, %al
	je	LBB38_11
## %bb.1:
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, -224(%rbp)
	movdqa	%xmm0, -240(%rbp)
	leaq	-240(%rbp), %rsi
	movq	%r15, %rdi
	callq	_mk_fn120
	testb	%al, %al
	je	LBB38_11
## %bb.2:
	movabsq	$4834901526196019580, %r13      ## imm = 0x4319055258E8617C
	movabsq	$884452912994769583, %r15       ## imm = 0xC46353D039CDAAF
	movabsq	$4294967296, %rbx               ## imm = 0x100000000
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, -1888(%rbp)
	movdqa	%xmm0, -1904(%rbp)
	movdqa	%xmm0, -1840(%rbp)
	movdqa	%xmm0, -1824(%rbp)
	movups	l_constinit.203(%rip), %xmm0
	movaps	%xmm0, -1872(%rbp)
	movups	l_constinit.203+16(%rip), %xmm1
	movaps	%xmm1, -1856(%rbp)
	movups	l_constinit.159(%rip), %xmm2
	movaps	%xmm2, -1808(%rbp)
	movups	l_constinit.159+16(%rip), %xmm2
	movaps	%xmm2, -1792(%rbp)
	movups	l_constinit.160(%rip), %xmm2
	movaps	%xmm2, -1776(%rbp)
	movups	l_constinit.160+16(%rip), %xmm2
	movaps	%xmm2, -1760(%rbp)
	movaps	%xmm1, -1728(%rbp)
	movaps	%xmm0, -1744(%rbp)
	movups	l_constinit.162+16(%rip), %xmm2
	movaps	%xmm2, -1696(%rbp)
	movups	l_constinit.162(%rip), %xmm2
	movaps	%xmm2, -1712(%rbp)
	movups	l_constinit.163(%rip), %xmm2
	movaps	%xmm2, -1680(%rbp)
	movups	l_constinit.163+16(%rip), %xmm2
	movaps	%xmm2, -1664(%rbp)
	movaps	%xmm0, -1648(%rbp)
	movaps	%xmm1, -1632(%rbp)
	movups	l_constinit.165(%rip), %xmm2
	movaps	%xmm2, -1616(%rbp)
	movups	l_constinit.165+16(%rip), %xmm2
	movaps	%xmm2, -1600(%rbp)
	movups	l_constinit.166+16(%rip), %xmm2
	movaps	%xmm2, -1568(%rbp)
	movups	l_constinit.166(%rip), %xmm2
	movaps	%xmm2, -1584(%rbp)
	movaps	%xmm1, -1536(%rbp)
	movaps	%xmm0, -1552(%rbp)
	movups	l_constinit.168+16(%rip), %xmm2
	movaps	%xmm2, -1504(%rbp)
	movups	l_constinit.168(%rip), %xmm2
	movaps	%xmm2, -1520(%rbp)
	movups	l_constinit.169+16(%rip), %xmm2
	movaps	%xmm2, -1472(%rbp)
	movups	l_constinit.169(%rip), %xmm2
	movaps	%xmm2, -1488(%rbp)
	movaps	%xmm1, -1440(%rbp)
	movaps	%xmm0, -1456(%rbp)
	movups	l_constinit.171(%rip), %xmm2
	movaps	%xmm2, -1424(%rbp)
	movups	l_constinit.171+16(%rip), %xmm2
	movaps	%xmm2, -1408(%rbp)
	movups	l_constinit.172+16(%rip), %xmm2
	movaps	%xmm2, -1376(%rbp)
	movups	l_constinit.172(%rip), %xmm2
	movaps	%xmm2, -1392(%rbp)
	movaps	%xmm1, -1344(%rbp)
	movaps	%xmm0, -1360(%rbp)
	movups	l_constinit.174+16(%rip), %xmm2
	movaps	%xmm2, -1312(%rbp)
	movups	l_constinit.174(%rip), %xmm2
	movaps	%xmm2, -1328(%rbp)
	movups	l_constinit.175+16(%rip), %xmm2
	movaps	%xmm2, -1280(%rbp)
	movups	l_constinit.175(%rip), %xmm2
	movaps	%xmm2, -1296(%rbp)
	movaps	%xmm1, -1248(%rbp)
	movaps	%xmm0, -1264(%rbp)
	movups	l_constinit.177+16(%rip), %xmm2
	movaps	%xmm2, -1216(%rbp)
	movups	l_constinit.177(%rip), %xmm2
	movaps	%xmm2, -1232(%rbp)
	movups	l_constinit.178+16(%rip), %xmm2
	movaps	%xmm2, -1184(%rbp)
	movups	l_constinit.178(%rip), %xmm2
	movaps	%xmm2, -1200(%rbp)
	movaps	%xmm1, -1152(%rbp)
	movaps	%xmm0, -1168(%rbp)
	movups	l_constinit.180+16(%rip), %xmm2
	movaps	%xmm2, -1120(%rbp)
	movups	l_constinit.180(%rip), %xmm2
	movaps	%xmm2, -1136(%rbp)
	movups	l_constinit.181+16(%rip), %xmm2
	movaps	%xmm2, -1088(%rbp)
	movups	l_constinit.181(%rip), %xmm2
	movaps	%xmm2, -1104(%rbp)
	movaps	%xmm1, -1056(%rbp)
	movaps	%xmm0, -1072(%rbp)
	movups	l_constinit.183+16(%rip), %xmm2
	movaps	%xmm2, -1024(%rbp)
	movups	l_constinit.183(%rip), %xmm2
	movaps	%xmm2, -1040(%rbp)
	movups	l_constinit.184+16(%rip), %xmm2
	movaps	%xmm2, -992(%rbp)
	movups	l_constinit.184(%rip), %xmm2
	movaps	%xmm2, -1008(%rbp)
	movaps	%xmm1, -960(%rbp)
	movaps	%xmm0, -976(%rbp)
	movups	l_constinit.186+16(%rip), %xmm2
	movaps	%xmm2, -928(%rbp)
	movups	l_constinit.186(%rip), %xmm2
	movaps	%xmm2, -944(%rbp)
	movups	l_constinit.187+16(%rip), %xmm2
	movaps	%xmm2, -896(%rbp)
	movups	l_constinit.187(%rip), %xmm2
	movaps	%xmm2, -912(%rbp)
	movaps	%xmm1, -864(%rbp)
	movaps	%xmm0, -880(%rbp)
	movups	l_constinit.189+16(%rip), %xmm2
	movaps	%xmm2, -832(%rbp)
	movups	l_constinit.189(%rip), %xmm2
	movaps	%xmm2, -848(%rbp)
	movups	l_constinit.190+16(%rip), %xmm2
	movaps	%xmm2, -800(%rbp)
	movups	l_constinit.190(%rip), %xmm2
	movaps	%xmm2, -816(%rbp)
	movaps	%xmm1, -768(%rbp)
	movaps	%xmm0, -784(%rbp)
	movups	l_constinit.192+16(%rip), %xmm2
	movaps	%xmm2, -736(%rbp)
	movups	l_constinit.192(%rip), %xmm2
	movaps	%xmm2, -752(%rbp)
	movups	l_constinit.193+16(%rip), %xmm2
	movaps	%xmm2, -704(%rbp)
	movups	l_constinit.193(%rip), %xmm2
	movaps	%xmm2, -720(%rbp)
	movaps	%xmm1, -672(%rbp)
	movaps	%xmm0, -688(%rbp)
	movups	l_constinit.195+16(%rip), %xmm2
	movaps	%xmm2, -640(%rbp)
	movups	l_constinit.195(%rip), %xmm2
	movaps	%xmm2, -656(%rbp)
	movups	l_constinit.196+16(%rip), %xmm2
	movaps	%xmm2, -608(%rbp)
	movups	l_constinit.196(%rip), %xmm2
	movaps	%xmm2, -624(%rbp)
	movaps	%xmm1, -576(%rbp)
	movaps	%xmm0, -592(%rbp)
	movups	l_constinit.198+16(%rip), %xmm2
	movaps	%xmm2, -544(%rbp)
	movups	l_constinit.198(%rip), %xmm2
	movaps	%xmm2, -560(%rbp)
	movups	l_constinit.199+16(%rip), %xmm2
	movaps	%xmm2, -512(%rbp)
	movups	l_constinit.199(%rip), %xmm2
	movaps	%xmm2, -528(%rbp)
	movaps	%xmm1, -480(%rbp)
	movaps	%xmm0, -496(%rbp)
	movups	l_constinit.201+16(%rip), %xmm2
	movaps	%xmm2, -448(%rbp)
	movups	l_constinit.201(%rip), %xmm2
	movaps	%xmm2, -464(%rbp)
	movups	l_constinit.202+16(%rip), %xmm2
	movaps	%xmm2, -416(%rbp)
	movups	l_constinit.202(%rip), %xmm2
	movaps	%xmm2, -432(%rbp)
	movaps	%xmm1, -384(%rbp)
	movaps	%xmm0, -400(%rbp)
	movaps	-1824(%rbp), %xmm0
	movaps	%xmm0, -3456(%rbp)
	movaps	-1840(%rbp), %xmm0
	movaps	%xmm0, -3472(%rbp)
	movaps	-1904(%rbp), %xmm0
	movaps	-1888(%rbp), %xmm1
	movaps	-1872(%rbp), %xmm2
	movaps	-1856(%rbp), %xmm3
	movaps	%xmm3, -3488(%rbp)
	movaps	%xmm2, -3504(%rbp)
	movaps	%xmm1, -3520(%rbp)
	movaps	%xmm0, -3536(%rbp)
	movaps	-1728(%rbp), %xmm0
	movaps	%xmm0, -3360(%rbp)
	movaps	-1744(%rbp), %xmm0
	movaps	%xmm0, -3376(%rbp)
	movaps	-1808(%rbp), %xmm0
	movaps	-1792(%rbp), %xmm1
	movaps	-1776(%rbp), %xmm2
	movaps	-1760(%rbp), %xmm3
	movaps	%xmm3, -3392(%rbp)
	movaps	%xmm2, -3408(%rbp)
	movaps	%xmm1, -3424(%rbp)
	movaps	%xmm0, -3440(%rbp)
	movaps	-1632(%rbp), %xmm0
	movaps	%xmm0, -3264(%rbp)
	movaps	-1648(%rbp), %xmm0
	movaps	%xmm0, -3280(%rbp)
	movaps	-1712(%rbp), %xmm0
	movaps	-1696(%rbp), %xmm1
	movaps	-1680(%rbp), %xmm2
	movaps	-1664(%rbp), %xmm3
	movaps	%xmm3, -3296(%rbp)
	movaps	%xmm2, -3312(%rbp)
	movaps	%xmm1, -3328(%rbp)
	movaps	%xmm0, -3344(%rbp)
	movaps	-1536(%rbp), %xmm0
	movaps	%xmm0, -3168(%rbp)
	movaps	-1552(%rbp), %xmm0
	movaps	%xmm0, -3184(%rbp)
	movaps	-1616(%rbp), %xmm0
	movaps	-1600(%rbp), %xmm1
	movaps	-1584(%rbp), %xmm2
	movaps	-1568(%rbp), %xmm3
	movaps	%xmm3, -3200(%rbp)
	movaps	%xmm2, -3216(%rbp)
	movaps	%xmm1, -3232(%rbp)
	movaps	%xmm0, -3248(%rbp)
	movaps	-1440(%rbp), %xmm0
	movaps	%xmm0, -3072(%rbp)
	movaps	-1456(%rbp), %xmm0
	movaps	%xmm0, -3088(%rbp)
	movaps	-1520(%rbp), %xmm0
	movaps	-1504(%rbp), %xmm1
	movaps	-1488(%rbp), %xmm2
	movaps	-1472(%rbp), %xmm3
	movaps	%xmm3, -3104(%rbp)
	movaps	%xmm2, -3120(%rbp)
	movaps	%xmm1, -3136(%rbp)
	movaps	%xmm0, -3152(%rbp)
	movaps	-1344(%rbp), %xmm0
	movaps	%xmm0, -2976(%rbp)
	movaps	-1360(%rbp), %xmm0
	movaps	%xmm0, -2992(%rbp)
	movaps	-1424(%rbp), %xmm0
	movaps	-1408(%rbp), %xmm1
	movaps	-1392(%rbp), %xmm2
	movaps	-1376(%rbp), %xmm3
	movaps	%xmm3, -3008(%rbp)
	movaps	%xmm2, -3024(%rbp)
	movaps	%xmm1, -3040(%rbp)
	movaps	%xmm0, -3056(%rbp)
	movaps	-1248(%rbp), %xmm0
	movaps	%xmm0, -2880(%rbp)
	movaps	-1264(%rbp), %xmm0
	movaps	%xmm0, -2896(%rbp)
	movaps	-1328(%rbp), %xmm0
	movaps	-1312(%rbp), %xmm1
	movaps	-1296(%rbp), %xmm2
	movaps	-1280(%rbp), %xmm3
	movaps	%xmm3, -2912(%rbp)
	movaps	%xmm2, -2928(%rbp)
	movaps	%xmm1, -2944(%rbp)
	movaps	%xmm0, -2960(%rbp)
	movaps	-1152(%rbp), %xmm0
	movaps	%xmm0, -2784(%rbp)
	movaps	-1168(%rbp), %xmm0
	movaps	%xmm0, -2800(%rbp)
	movaps	-1232(%rbp), %xmm0
	movaps	-1216(%rbp), %xmm1
	movaps	-1200(%rbp), %xmm2
	movaps	-1184(%rbp), %xmm3
	movaps	%xmm3, -2816(%rbp)
	movaps	%xmm2, -2832(%rbp)
	movaps	%xmm1, -2848(%rbp)
	movaps	%xmm0, -2864(%rbp)
	movaps	-1056(%rbp), %xmm0
	movaps	%xmm0, -2688(%rbp)
	movaps	-1072(%rbp), %xmm0
	movaps	%xmm0, -2704(%rbp)
	movaps	-1136(%rbp), %xmm0
	movaps	-1120(%rbp), %xmm1
	movaps	-1104(%rbp), %xmm2
	movaps	-1088(%rbp), %xmm3
	movaps	%xmm3, -2720(%rbp)
	movaps	%xmm2, -2736(%rbp)
	movaps	%xmm1, -2752(%rbp)
	movaps	%xmm0, -2768(%rbp)
	movaps	-960(%rbp), %xmm0
	movaps	%xmm0, -2592(%rbp)
	movaps	-976(%rbp), %xmm0
	movaps	%xmm0, -2608(%rbp)
	movaps	-1040(%rbp), %xmm0
	movaps	-1024(%rbp), %xmm1
	movaps	-1008(%rbp), %xmm2
	movaps	-992(%rbp), %xmm3
	movaps	%xmm3, -2624(%rbp)
	movaps	%xmm2, -2640(%rbp)
	movaps	%xmm1, -2656(%rbp)
	movaps	%xmm0, -2672(%rbp)
	movaps	-864(%rbp), %xmm0
	movaps	%xmm0, -2496(%rbp)
	movaps	-880(%rbp), %xmm0
	movaps	%xmm0, -2512(%rbp)
	movaps	-944(%rbp), %xmm0
	movaps	-928(%rbp), %xmm1
	movaps	-912(%rbp), %xmm2
	movaps	-896(%rbp), %xmm3
	movaps	%xmm3, -2528(%rbp)
	movaps	%xmm2, -2544(%rbp)
	movaps	%xmm1, -2560(%rbp)
	movaps	%xmm0, -2576(%rbp)
	movaps	-768(%rbp), %xmm0
	movaps	%xmm0, -2400(%rbp)
	movaps	-784(%rbp), %xmm0
	movaps	%xmm0, -2416(%rbp)
	movaps	-848(%rbp), %xmm0
	movaps	-832(%rbp), %xmm1
	movaps	-816(%rbp), %xmm2
	movaps	-800(%rbp), %xmm3
	movaps	%xmm3, -2432(%rbp)
	movaps	%xmm2, -2448(%rbp)
	movaps	%xmm1, -2464(%rbp)
	movaps	%xmm0, -2480(%rbp)
	movaps	-672(%rbp), %xmm0
	movaps	%xmm0, -2304(%rbp)
	movaps	-688(%rbp), %xmm0
	movaps	%xmm0, -2320(%rbp)
	movaps	-752(%rbp), %xmm0
	movaps	-736(%rbp), %xmm1
	movaps	-720(%rbp), %xmm2
	movaps	-704(%rbp), %xmm3
	movaps	%xmm3, -2336(%rbp)
	movaps	%xmm2, -2352(%rbp)
	movaps	%xmm1, -2368(%rbp)
	movaps	%xmm0, -2384(%rbp)
	movaps	-576(%rbp), %xmm0
	movaps	%xmm0, -2208(%rbp)
	movaps	-592(%rbp), %xmm0
	movaps	%xmm0, -2224(%rbp)
	movaps	-656(%rbp), %xmm0
	movaps	-640(%rbp), %xmm1
	movaps	-624(%rbp), %xmm2
	movaps	-608(%rbp), %xmm3
	movaps	%xmm3, -2240(%rbp)
	movaps	%xmm2, -2256(%rbp)
	movaps	%xmm1, -2272(%rbp)
	movaps	%xmm0, -2288(%rbp)
	movaps	-480(%rbp), %xmm0
	movaps	%xmm0, -2112(%rbp)
	movaps	-496(%rbp), %xmm0
	movaps	%xmm0, -2128(%rbp)
	movaps	-560(%rbp), %xmm0
	movaps	-544(%rbp), %xmm1
	movaps	-528(%rbp), %xmm2
	movaps	-512(%rbp), %xmm3
	movaps	%xmm3, -2144(%rbp)
	movaps	%xmm2, -2160(%rbp)
	movaps	%xmm1, -2176(%rbp)
	movaps	%xmm0, -2192(%rbp)
	movaps	-384(%rbp), %xmm0
	movaps	%xmm0, -2016(%rbp)
	movaps	-400(%rbp), %xmm0
	movaps	%xmm0, -2032(%rbp)
	movaps	-464(%rbp), %xmm0
	movaps	-448(%rbp), %xmm1
	movaps	-432(%rbp), %xmm2
	movaps	-416(%rbp), %xmm3
	movaps	%xmm3, -2048(%rbp)
	movaps	%xmm2, -2064(%rbp)
	movaps	%xmm1, -2080(%rbp)
	movaps	%xmm0, -2096(%rbp)
	movaps	-240(%rbp), %xmm0
	movaps	-224(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-2000(%rbp), %rdi
	leaq	-3536(%rbp), %rsi
	callq	_mk_fn114
	movups	-1920(%rbp), %xmm0
	movups	%xmm0, 80(%rsp)
	movups	-1936(%rbp), %xmm0
	movups	%xmm0, 64(%rsp)
	movdqu	-2000(%rbp), %xmm0
	movdqu	-1984(%rbp), %xmm1
	movups	-1968(%rbp), %xmm2
	movups	-1952(%rbp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movdqu	%xmm1, 16(%rsp)
	movdqu	%xmm0, (%rsp)
	leaq	-112(%rbp), %rdi
	callq	_mk_fn116
	movq	-112(%rbp), %r11
	movq	-104(%rbp), %r10
	movq	-96(%rbp), %r8
	movq	-88(%rbp), %rsi
	xorl	%eax, %eax
	movq	%r11, %rcx
	addq	%r15, %rcx
	movl	$0, %edi
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%r10, %rdx
	addq	%rdi, %rdx
	adcq	$0, %rdi
	addq	%r13, %rdx
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%r8, %r9
	addq	%rdi, %r9
	adcq	$0, %rdi
	addq	$1, %r9
	adcq	$-1, %rdi
	sarq	$63, %rdi
	movq	%rsi, %r15
	addq	%rdi, %r15
	adcq	$0, %rdi
	addq	%rbx, %r15
	adcq	$-1, %rdi
	movq	%rdi, %rbx
	shrq	$63, %rbx
	sarq	$63, %rdi
	decq	%rbx
	andq	%rdi, %r11
	andq	%rbx, %rcx
	orq	%r11, %rcx
	andq	%rdi, %r10
	andq	%rbx, %rdx
	orq	%r10, %rdx
	andq	%rdi, %r8
	andq	%rbx, %r9
	orq	%r8, %r9
	andq	%rsi, %rdi
	andq	%r15, %rbx
	orq	%rdi, %rbx
	movq	%rcx, -208(%rbp)
	movq	%rdx, -200(%rbp)
	orq	%rcx, %rdx
	movq	%r9, -192(%rbp)
	orq	%r9, %rdx
	orq	%rbx, %rdx
	movq	%rbx, -184(%rbp)
	je	LBB38_12
## %bb.3:
	movq	%r12, -152(%rbp)                ## 8-byte Spill
	leaq	-112(%rbp), %r15
	movl	$32, %edx
	movq	%r15, %rdi
	movq	%r14, %rsi
	xorl	%ecx, %ecx
	callq	_mk_fn105
	movq	-112(%rbp), %r13
	movq	-104(%rbp), %rax
	movq	%rax, -160(%rbp)                ## 8-byte Spill
	movq	-96(%rbp), %rax
	movq	%rax, -168(%rbp)                ## 8-byte Spill
	movq	-88(%rbp), %rax
	movq	%rax, -176(%rbp)                ## 8-byte Spill
	movups	l_constinit.98+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.98(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movaps	-240(%rbp), %xmm0
	movaps	-224(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-304(%rbp), %rdi
	callq	_mk_fn93
	movups	l_constinit.99(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	movups	l_constinit.99+16(%rip), %xmm0
	movaps	%xmm0, -128(%rbp)
	movl	$255, %ebx
	leaq	l_constinit.97(%rip), %r12
	leaq	-144(%rbp), %r14
	jmp	LBB38_5
	.p2align	4
LBB38_4:                                ##   in Loop: Header=BB38_5 Depth=1
	addq	$-1, %rbx
	jae	LBB38_8
LBB38_5:                                ## =>This Inner Loop Header: Depth=1
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r15, %rdi
	callq	_mk_fn93
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movaps	%xmm1, -128(%rbp)
	movaps	%xmm0, -144(%rbp)
	movq	%rbx, %rax
	shrq	$6, %rax
	movq	(%r12,%rax,8), %rax
	btq	%rbx, %rax
	jae	LBB38_4
## %bb.6:                               ##   in Loop: Header=BB38_5 Depth=1
	movups	-304(%rbp), %xmm0
	movups	-288(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movq	%r14, %rdi
	callq	_mk_fn93
	jmp	LBB38_4
LBB38_8:
	movq	%r13, %r9
	movq	%r13, %r14
	movabsq	$884452912994769583, %rax       ## imm = 0xC46353D039CDAAF
	addq	%rax, %r14
	movq	$-1, %rax
	adcq	$0, %rax
	sarq	$63, %rax
	movq	-160(%rbp), %r8                 ## 8-byte Reload
	movq	%r8, %r15
	movabsq	$4834901526196019580, %rcx      ## imm = 0x4319055258E8617C
	addq	%rcx, %r15
	movq	$-1, %rdx
	adcq	$0, %rdx
	addq	%rax, %r15
	adcq	%rax, %rdx
	sarq	$63, %rdx
	movq	-168(%rbp), %rdi                ## 8-byte Reload
	movq	%rdi, %rbx
	addq	%rdx, %rbx
	adcq	$0, %rdx
	addq	$1, %rbx
	adcq	$-1, %rdx
	sarq	$63, %rdx
	movq	-176(%rbp), %rsi                ## 8-byte Reload
	movq	%rsi, %rax
	movabsq	$4294967296, %r13               ## imm = 0x100000000
	addq	%r13, %rax
	movq	$-1, %rcx
	adcq	$0, %rcx
	addq	%rdx, %rax
	adcq	%rdx, %rcx
	movq	%rcx, %r12
	shrq	$63, %r12
	sarq	$63, %rcx
	decq	%r12
	andq	%rcx, %r9
	andq	%r12, %r14
	orq	%r9, %r14
	andq	%rcx, %r8
	andq	%r12, %r15
	orq	%r8, %r15
	andq	%rcx, %rdi
	andq	%r12, %rbx
	orq	%rdi, %rbx
	andq	%rsi, %rcx
	andq	%rax, %r12
	orq	%rcx, %r12
	movups	l_constinit.98+16(%rip), %xmm0
	movups	%xmm0, 48(%rsp)
	movups	l_constinit.98(%rip), %xmm0
	movups	%xmm0, 32(%rsp)
	movaps	-336(%rbp), %xmm0
	movaps	-320(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-304(%rbp), %rdi
	callq	_mk_fn93
	movups	-208(%rbp), %xmm0
	movups	-192(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movups	-304(%rbp), %xmm0
	movups	-288(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-112(%rbp), %rdi
	callq	_mk_fn93
	addq	-112(%rbp), %r14
	adcq	-104(%rbp), %r15
	adcq	-96(%rbp), %rbx
	adcq	-88(%rbp), %r12
	setb	%al
	movabsq	$884452912994769583, %r8        ## imm = 0xC46353D039CDAAF
	addq	%r14, %r8
	movq	$-1, %rcx
	adcq	$0, %rcx
	sarq	$63, %rcx
	movabsq	$4834901526196019580, %rdi      ## imm = 0x4319055258E8617C
	addq	%rcx, %rdi
	movq	$-1, %rsi
	adcq	%rsi, %rcx
	addq	%r15, %rdi
	adcq	$0, %rcx
	sarq	$63, %rcx
	movq	%rcx, %rdx
	addq	%rbx, %rdx
	adcq	$0, %rcx
	addq	$1, %rdx
	adcq	$-1, %rcx
	sarq	$63, %rcx
	addq	%rcx, %r13
	adcq	%rsi, %rcx
	addq	%r12, %r13
	adcq	$0, %rcx
	shrq	$63, %rcx
	movzbl	%al, %eax
	cmpl	%ecx, %eax
	movq	%r8, %rax
	cmovbq	%r14, %rax
	cmovbq	%r15, %rdi
	cmovbq	%rbx, %rdx
	cmovbq	%r12, %r13
	movq	%rax, -272(%rbp)
	movq	%rdi, -264(%rbp)
	movq	%rdx, -256(%rbp)
	movq	%r13, -248(%rbp)
	movups	-272(%rbp), %xmm0
	movups	-256(%rbp), %xmm1
	movups	%xmm1, 48(%rsp)
	movups	%xmm0, 32(%rsp)
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-368(%rbp), %rdi
	callq	_mk_fn93
	movdqu	-368(%rbp), %xmm0
	movdqu	-352(%rbp), %xmm1
	por	%xmm0, %xmm1
	ptest	%xmm1, %xmm1
	je	LBB38_11
## %bb.9:
	pxor	%xmm0, %xmm0
	movdqa	%xmm0, -112(%rbp)
	movdqa	%xmm0, -96(%rbp)
	movdqa	%xmm0, -80(%rbp)
	movdqa	%xmm0, -64(%rbp)
	movups	-208(%rbp), %xmm0
	movups	-192(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-112(%rbp), %r14
	movl	$64, %esi
	movq	%r14, %rdi
	xorl	%edx, %edx
	callq	_mk_fn106
	movups	-368(%rbp), %xmm0
	movups	-352(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	movl	$64, %esi
	movl	$32, %edx
	movq	%r14, %rdi
	callq	_mk_fn106
	movdqa	-112(%rbp), %xmm0
	movdqa	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movq	-152(%rbp), %rax                ## 8-byte Reload
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movdqu	%xmm1, 16(%rax)
	movdqu	%xmm0, (%rax)
	movb	$1, %al
	jmp	LBB38_12
LBB38_11:
	xorl	%eax, %eax
LBB38_12:
	movzbl	%al, %eax
	addq	$3592, %rsp                     ## imm = 0xE08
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
	.p2align	4, 0x0                          ## -- Begin function mk_fn127
LCPI39_0:
	.space	16,1
	.section	__TEXT,__text,regular,pure_instructions
	.p2align	4
_mk_fn127:                              ## @mk_fn127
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
	subq	$488, %rsp                      ## imm = 0x1E8
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%rdx, %r15
	movq	%rsi, %rbx
	movq	%rdi, %r14
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -368(%rbp)
	movaps	%xmm0, -352(%rbp)
	leaq	-368(%rbp), %rsi
	callq	_mk_fn120
	testb	%al, %al
	je	LBB39_5
## %bb.1:
	movq	%r15, -88(%rbp)                 ## 8-byte Spill
	xorl	%r15d, %r15d
	leaq	-272(%rbp), %rdi
	movl	$32, %edx
	movq	%rbx, %rsi
	xorl	%ecx, %ecx
	callq	_mk_fn105
	movq	-272(%rbp), %rdi
	movq	-264(%rbp), %rdx
	movq	-256(%rbp), %rcx
	movabsq	$884452912994769583, %rax       ## imm = 0xC46353D039CDAAF
	addq	%rdi, %rax
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%rdx, %r8
	addq	%r15, %r8
	adcq	$0, %r15
	movabsq	$4834901526196019580, %rsi      ## imm = 0x4319055258E8617C
	addq	%r8, %rsi
	adcq	$-1, %r15
	sarq	$63, %r15
	movq	%rcx, %r8
	addq	%r15, %r8
	adcq	$0, %r15
	addq	$1, %r8
	adcq	$-1, %r15
	movq	-248(%rbp), %r9
	sarq	$63, %r15
	movq	%r9, %r10
	addq	%r15, %r10
	adcq	$0, %r15
	movabsq	$4294967296, %r11               ## imm = 0x100000000
	addq	%r10, %r11
	adcq	$-1, %r15
	movq	%r15, %r10
	shrq	$63, %r10
	sarq	$63, %r15
	decq	%r10
	andq	%r15, %rdi
	andq	%r10, %rax
	orq	%rdi, %rax
	andq	%r15, %rdx
	andq	%r10, %rsi
	orq	%rdx, %rsi
	andq	%r15, %rcx
	andq	%r10, %r8
	orq	%rcx, %r8
	andq	%r9, %r15
	andq	%r11, %r10
	orq	%r15, %r10
	movq	%rax, -304(%rbp)
	movq	%rsi, -296(%rbp)
	movq	%r8, -288(%rbp)
	movq	%r10, -280(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -256(%rbp)
	movb	$0, -240(%rbp)
	movups	%xmm0, -214(%rbp)
	movups	%xmm0, -198(%rbp)
	movl	$0, -182(%rbp)
	movw	$0, -178(%rbp)
	movb	$0, -176(%rbp)
	movaps	LCPI39_0(%rip), %xmm1           ## xmm1 = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
	movaps	%xmm1, -272(%rbp)
	movups	(%r14), %xmm0
	movups	%xmm0, -239(%rbp)
	movaps	%xmm1, -256(%rbp)
	movups	16(%r14), %xmm0
	movups	%xmm0, -223(%rbp)
	movups	-304(%rbp), %xmm0
	movups	-288(%rbp), %xmm1
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	leaq	-272(%rbp), %rbx
	movl	$97, %esi
	movl	$65, %edx
	movq	%rbx, %rdi
	callq	_mk_fn106
	movaps	LCPI39_0(%rip), %xmm0           ## xmm0 = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -160(%rbp)
	movaps	%xmm0, -144(%rbp)
	movb	$0, -240(%rbp)
	leaq	-464(%rbp), %r12
	leaq	-160(%rbp), %r14
	movl	$97, %ecx
	movl	$97, %r8d
	movq	%r12, %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	callq	_mk_fn126
	movups	-464(%rbp), %xmm0
	movups	-448(%rbp), %xmm1
	movaps	%xmm1, -144(%rbp)
	movaps	%xmm0, -160(%rbp)
	leaq	-432(%rbp), %r13
	leaq	-80(%rbp), %r15
	movl	$32, %ecx
	movl	$32, %r8d
	movq	%r13, %rdi
	movq	%r12, %rsi
	movq	%r15, %rdx
	callq	_mk_fn126
	movups	-432(%rbp), %xmm0
	movups	-416(%rbp), %xmm1
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm1, -64(%rbp)
	movaps	%xmm0, -272(%rbp)
	movaps	%xmm1, -256(%rbp)
	movb	$1, -240(%rbp)
	movl	$97, %ecx
	movl	$97, %r8d
	movq	%r14, %rdi
	movq	%r12, %rsi
	movq	%rbx, %rdx
	callq	_mk_fn126
	movl	$32, %ecx
	movl	$32, %r8d
	movq	%r15, %rdi
	movq	%r14, %rsi
	movq	%r13, %rdx
	callq	_mk_fn126
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -128(%rbp)
	movq	$0, -112(%rbp)
	movl	$0, -104(%rbp)
	movb	$0, -100(%rbp)
	movl	$64, %r13d
	leaq	-336(%rbp), %r12
	leaq	-400(%rbp), %rbx
	.p2align	4
LBB39_2:                                ## =>This Inner Loop Header: Depth=1
	movl	$32, %ecx
	movl	$32, %r8d
	movq	%r12, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	callq	_mk_fn126
	movups	-336(%rbp), %xmm0
	movups	-320(%rbp), %xmm1
	movaps	%xmm1, -64(%rbp)
	movaps	%xmm0, -80(%rbp)
	movq	%r12, %rdi
	leaq	-496(%rbp), %rsi
	callq	_mk_fn120
	testb	%al, %al
	jne	LBB39_6
## %bb.3:                               ##   in Loop: Header=BB39_2 Depth=1
	movaps	-80(%rbp), %xmm0
	movaps	-64(%rbp), %xmm1
	movaps	%xmm0, -128(%rbp)
	movaps	%xmm1, -112(%rbp)
	movb	$0, -96(%rbp)
	movl	$33, %ecx
	movl	$33, %r8d
	movq	%rbx, %rdi
	movq	%r14, %rsi
	leaq	-128(%rbp), %rdx
	callq	_mk_fn126
	movups	-400(%rbp), %xmm0
	movups	-384(%rbp), %xmm1
	movaps	%xmm1, -144(%rbp)
	movaps	%xmm0, -160(%rbp)
	movl	$32, %ecx
	movl	$32, %r8d
	movq	%r15, %rdi
	movq	%rbx, %rsi
	movq	%r12, %rdx
	callq	_mk_fn126
	decq	%r13
	jne	LBB39_2
LBB39_5:
	xorl	%eax, %eax
	jmp	LBB39_7
LBB39_6:
	movups	-336(%rbp), %xmm0
	movups	-320(%rbp), %xmm1
	movq	-88(%rbp), %rax                 ## 8-byte Reload
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	movb	$1, %al
LBB39_7:
	movzbl	%al, %eax
	addq	$488, %rsp                      ## imm = 0x1E8
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
	.cfi_endproc
                                        ## -- End function
	.p2align	4                               ## -- Begin function mk_fn126
_mk_fn126:                              ## @mk_fn126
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
	subq	$536, %rsp                      ## imm = 0x218
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movq	%r8, %r14
	movq	%rcx, -264(%rbp)                ## 8-byte Spill
	movq	%rdx, %r15
	movq	%rdi, -272(%rbp)                ## 8-byte Spill
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm0, -240(%rbp)
	movaps	%xmm0, -224(%rbp)
	movaps	%xmm0, -208(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	xorl	%eax, %eax
	jmp	LBB40_1
	.p2align	4
LBB40_6:                                ##   in Loop: Header=BB40_1 Depth=1
	movzbl	1(%rsi,%rax), %ecx
LBB40_7:                                ##   in Loop: Header=BB40_1 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -255(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -111(%rbp,%rax)
	addq	$2, %rax
	cmpq	$64, %rax
	je	LBB40_8
LBB40_1:                                ## =>This Inner Loop Header: Depth=1
	cmpq	$31, %rax
	ja	LBB40_2
## %bb.3:                               ##   in Loop: Header=BB40_1 Depth=1
	movzbl	(%rsi,%rax), %ecx
	jmp	LBB40_4
	.p2align	4
LBB40_2:                                ##   in Loop: Header=BB40_1 Depth=1
	xorl	%ecx, %ecx
LBB40_4:                                ##   in Loop: Header=BB40_1 Depth=1
	movl	%ecx, %edx
	xorb	$54, %dl
	movb	%dl, -256(%rbp,%rax)
	xorb	$92, %cl
	movb	%cl, -112(%rbp,%rax)
	cmpq	$31, %rax
	jbe	LBB40_6
## %bb.5:                               ##   in Loop: Header=BB40_1 Depth=1
	xorl	%ecx, %ecx
	jmp	LBB40_7
LBB40_8:
	movups	l_constinit.214+16(%rip), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	l_constinit.214(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -544(%rbp)
	movaps	%xmm0, -528(%rbp)
	movaps	%xmm0, -512(%rbp)
	movaps	%xmm0, -496(%rbp)
	xorl	%eax, %eax
	leaq	-144(%rbp), %r13
	leaq	-544(%rbp), %rbx
	xorl	%r12d, %r12d
	jmp	LBB40_9
	.p2align	4
LBB40_11:                               ##   in Loop: Header=BB40_9 Depth=1
	incq	%r12
	cmpq	$64, %r12
	je	LBB40_12
LBB40_9:                                ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	-256(%rbp,%r12), %edx
	movb	%dl, -544(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB40_11
## %bb.10:                              ##   in Loop: Header=BB40_9 Depth=1
	movq	%r13, %rdi
	movq	%rbx, %rsi
	callq	_mk_fn42
	xorl	%eax, %eax
	jmp	LBB40_11
LBB40_12:
	movq	-264(%rbp), %rax                ## 8-byte Reload
	cmpq	%rax, %r14
	cmovaeq	%rax, %r14
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	%xmm1, -352(%rbp)
	movaps	%xmm0, -368(%rbp)
	movaps	-544(%rbp), %xmm0
	movaps	-528(%rbp), %xmm1
	movaps	-512(%rbp), %xmm2
	movaps	-496(%rbp), %xmm3
	movaps	%xmm0, -336(%rbp)
	movaps	%xmm1, -320(%rbp)
	movaps	%xmm2, -304(%rbp)
	movaps	%xmm3, -288(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm0, -440(%rbp)
	movups	%xmm1, -424(%rbp)
	movups	%xmm2, -408(%rbp)
	movups	%xmm3, -392(%rbp)
	movaps	-368(%rbp), %xmm0
	movaps	-352(%rbp), %xmm1
	movaps	%xmm1, -96(%rbp)
	movaps	%xmm0, -112(%rbp)
	movaps	-336(%rbp), %xmm0
	movaps	-320(%rbp), %xmm1
	movaps	-304(%rbp), %xmm2
	movaps	-288(%rbp), %xmm3
	movaps	%xmm0, -256(%rbp)
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm2, -224(%rbp)
	movaps	%xmm3, -208(%rbp)
	testq	%rax, %rax
	je	LBB40_17
## %bb.13:
	xorl	%eax, %eax
	leaq	-112(%rbp), %r12
	leaq	-256(%rbp), %rbx
	xorl	%r13d, %r13d
	jmp	LBB40_14
	.p2align	4
LBB40_16:                               ##   in Loop: Header=BB40_14 Depth=1
	incq	%r13
	cmpq	%r13, %r14
	je	LBB40_17
LBB40_14:                               ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	(%r15,%r13), %edx
	movb	%dl, -256(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB40_16
## %bb.15:                              ##   in Loop: Header=BB40_14 Depth=1
	movq	%r12, %rdi
	movq	%rbx, %rsi
	callq	_mk_fn42
	xorl	%eax, %eax
	jmp	LBB40_16
LBB40_17:
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	%xmm1, -528(%rbp)
	movaps	%xmm0, -544(%rbp)
	movaps	-256(%rbp), %xmm0
	movaps	-240(%rbp), %xmm1
	movaps	-224(%rbp), %xmm2
	movaps	-208(%rbp), %xmm3
	leaq	-512(%rbp), %rax
	movups	%xmm3, 48(%rax)
	movups	%xmm2, 32(%rax)
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	addq	$64, %r14
	movq	%r14, -448(%rbp)
	leaq	-576(%rbp), %rdi
	leaq	-544(%rbp), %rsi
	callq	_mk_fn44
	movq	$0, -160(%rbp)
	movups	l_constinit.214+16(%rip), %xmm0
	movaps	%xmm0, -128(%rbp)
	movups	l_constinit.214(%rip), %xmm0
	movaps	%xmm0, -144(%rbp)
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movaps	%xmm0, -64(%rbp)
	movl	$104, %r15d
	xorl	%eax, %eax
	leaq	-144(%rbp), %r14
	leaq	-112(%rbp), %rbx
	jmp	LBB40_18
	.p2align	4
LBB40_20:                               ##   in Loop: Header=BB40_18 Depth=1
	incq	%r15
	cmpq	$168, %r15
	je	LBB40_21
LBB40_18:                               ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	-544(%rbp,%r15), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB40_20
## %bb.19:                              ##   in Loop: Header=BB40_18 Depth=1
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_mk_fn42
	xorl	%eax, %eax
	jmp	LBB40_20
LBB40_21:
	leaq	-224(%rbp), %r15
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	-112(%rbp), %xmm2
	movaps	-96(%rbp), %xmm3
	movaps	-80(%rbp), %xmm4
	movaps	-64(%rbp), %xmm5
	movaps	%xmm2, -224(%rbp)
	movaps	%xmm3, -208(%rbp)
	movaps	%xmm4, -192(%rbp)
	movaps	%xmm5, -176(%rbp)
	movaps	%xmm1, -128(%rbp)
	movaps	%xmm0, -144(%rbp)
	movaps	-224(%rbp), %xmm0
	movaps	-208(%rbp), %xmm1
	movaps	-192(%rbp), %xmm2
	movaps	-176(%rbp), %xmm3
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm1, -96(%rbp)
	movaps	%xmm2, -80(%rbp)
	movaps	%xmm3, -64(%rbp)
	xorl	%eax, %eax
	leaq	-144(%rbp), %r14
	leaq	-112(%rbp), %rbx
	xorl	%r12d, %r12d
	jmp	LBB40_22
	.p2align	4
LBB40_24:                               ##   in Loop: Header=BB40_22 Depth=1
	incq	%r12
	cmpq	$32, %r12
	je	LBB40_25
LBB40_22:                               ## =>This Inner Loop Header: Depth=1
	movl	%eax, %ecx
	andl	$63, %ecx
	movzbl	-576(%rbp,%r12), %edx
	movb	%dl, -112(%rbp,%rcx)
	incq	%rax
	cmpq	$64, %rax
	jne	LBB40_24
## %bb.23:                              ##   in Loop: Header=BB40_22 Depth=1
	movq	%r14, %rdi
	movq	%rbx, %rsi
	callq	_mk_fn42
	xorl	%eax, %eax
	jmp	LBB40_24
LBB40_25:
	movaps	-144(%rbp), %xmm0
	movaps	-128(%rbp), %xmm1
	movaps	%xmm1, -240(%rbp)
	movaps	%xmm0, -256(%rbp)
	movaps	-112(%rbp), %xmm0
	movaps	-96(%rbp), %xmm1
	movaps	-80(%rbp), %xmm2
	movaps	-64(%rbp), %xmm3
	movups	%xmm3, 48(%r15)
	movups	%xmm2, 32(%r15)
	movups	%xmm1, 16(%r15)
	movups	%xmm0, (%r15)
	movq	$96, -160(%rbp)
	leaq	-112(%rbp), %rdi
	leaq	-256(%rbp), %rsi
	callq	_mk_fn44
	movups	-112(%rbp), %xmm0
	movups	-96(%rbp), %xmm1
	movq	-272(%rbp), %rax                ## 8-byte Reload
	movups	%xmm1, 16(%rax)
	movups	%xmm0, (%rax)
	addq	$536, %rsp                      ## imm = 0x218
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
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
	pushq	%r14
	pushq	%rbx
	subq	$96, %rsp
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	movq	%rdi, %rbx
	movups	(%rsi), %xmm0
	movups	16(%rsi), %xmm1
	movaps	%xmm1, -32(%rbp)
	movaps	%xmm0, -48(%rbp)
	movups	32(%rsi), %xmm0
	movups	48(%rsi), %xmm1
	movups	64(%rsi), %xmm2
	movups	80(%rsi), %xmm3
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm1, -96(%rbp)
	movaps	%xmm2, -80(%rbp)
	movaps	%xmm3, -64(%rbp)
	movq	96(%rsi), %r14
	movl	%r14d, %eax
	andl	$63, %eax
	movb	$-128, -112(%rbp,%rax)
	cmpq	$63, %rax
	je	LBB41_15
## %bb.1:
	leaq	1(%rax), %rcx
	movq	%rax, %rdx
	xorq	$63, %rdx
	cmpq	$4, %rdx
	jb	LBB41_13
## %bb.2:
	cmpl	$16, %edx
	jae	LBB41_7
## %bb.3:
	xorl	%esi, %esi
	jmp	LBB41_4
LBB41_7:
	movl	%edx, %esi
	andl	$-16, %esi
	xorps	%xmm0, %xmm0
	movups	%xmm0, -112(%rbp,%rcx)
	cmpq	$16, %rsi
	je	LBB41_10
## %bb.8:
	leaq	-112(%rbp), %rdi
	movups	%xmm0, 17(%rax,%rdi)
	cmpl	$32, %esi
	je	LBB41_10
## %bb.9:
	movups	%xmm0, 33(%rax,%rdi)
LBB41_10:
	cmpl	%esi, %edx
	je	LBB41_14
## %bb.11:
	testb	$12, %dl
	je	LBB41_12
LBB41_4:
	movl	%edx, %edi
	andl	$-4, %edi
	leaq	(%rcx,%rbp), %r8
	addq	$-112, %r8
	addq	%rdi, %rcx
	.p2align	4
LBB41_5:                                ## =>This Inner Loop Header: Depth=1
	movl	$0, (%r8,%rsi)
	addq	$4, %rsi
	cmpq	%rsi, %rdi
	jne	LBB41_5
## %bb.6:
	cmpl	%edi, %edx
	jne	LBB41_13
	jmp	LBB41_14
LBB41_12:
	addq	%rsi, %rcx
	.p2align	4
LBB41_13:                               ## =>This Inner Loop Header: Depth=1
	movb	$0, -112(%rbp,%rcx)
	incq	%rcx
	cmpq	$64, %rcx
	jne	LBB41_13
LBB41_14:
	cmpl	$56, %eax
	jb	LBB41_16
LBB41_15:
	leaq	-48(%rbp), %rdi
	leaq	-112(%rbp), %rsi
	callq	_mk_fn42
	xorps	%xmm0, %xmm0
	movaps	%xmm0, -112(%rbp)
	movaps	%xmm0, -96(%rbp)
	movaps	%xmm0, -80(%rbp)
	movq	$0, -64(%rbp)
LBB41_16:
	shlq	$3, %r14
	bswapq	%r14
	movq	%r14, -56(%rbp)
	leaq	-48(%rbp), %rdi
	leaq	-112(%rbp), %rsi
	callq	_mk_fn42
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
	movl	-28(%rbp), %eax
	bswapl	%eax
	movl	%eax, 20(%rbx)
	movl	-24(%rbp), %eax
	bswapl	%eax
	movl	%eax, 24(%rbx)
	movl	-20(%rbp), %eax
	bswapl	%eax
	movl	%eax, 28(%rbx)
	addq	$96, %rsp
	popq	%rbx
	popq	%r14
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
LBB42_1:                                ## =>This Inner Loop Header: Depth=1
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
	jne	LBB42_1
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
	leaq	l_constinit.213(%rip), %r11
	.p2align	4
LBB42_3:                                ## =>This Inner Loop Header: Depth=1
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
	jne	LBB42_3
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
	.section	__TEXT,__const
	.p2align	3, 0x0                          ## @constinit.11
l_constinit.11:
	.quad	0                               ## 0x0
	.quad	1073741824                      ## 0x40000000
	.quad	4611686018427387904             ## 0x4000000000000000
	.quad	4611686017353646080             ## 0x3fffffffc0000000

	.p2align	3, 0x0                          ## @constinit.15
l_constinit.15:
	.quad	3                               ## 0x3
	.quad	-17179869185                    ## 0xfffffffbffffffff
	.quad	-2                              ## 0xfffffffffffffffe
	.quad	21474836477                     ## 0x4fffffffd

	.p2align	3, 0x0                          ## @constinit.18
l_constinit.18:
	.quad	1                               ## 0x1
	.quad	0                               ## 0x0
	.quad	0                               ## 0x0
	.quad	0                               ## 0x0

	.p2align	3, 0x0                          ## @constinit.85
l_constinit.85:
	.quad	-2838148052449706529            ## 0xd89cdf6229c4bddf
	.quad	-5985277524727025520            ## 0xacf005cd78843090
	.quad	-1899920169839284522            ## 0xe5a220abf7212ed6
	.quad	-2580555864783501260            ## 0xdc30061d04874834

	.p2align	3, 0x0                          ## @constinit.86
l_constinit.86:
	.quad	-3                              ## 0xfffffffffffffffd
	.quad	4294967295                      ## 0xffffffff
	.quad	0                               ## 0x0
	.quad	-4294967295                     ## 0xffffffff00000001

	.p2align	3, 0x0                          ## @constinit.95
l_constinit.95:
	.quad	-884452912994769583             ## 0xf3b9cac2fc632551
	.quad	-4834901526196019580            ## 0xbce6faada7179e84
	.quad	-1                              ## 0xffffffffffffffff
	.quad	-4294967296                     ## 0xffffffff00000000

	.p2align	3, 0x0                          ## @constinit.97
l_constinit.97:
	.quad	-884452912994769585             ## 0xf3b9cac2fc63254f
	.quad	-4834901526196019580            ## 0xbce6faada7179e84
	.quad	-1                              ## 0xffffffffffffffff
	.quad	-4294967296                     ## 0xffffffff00000000

	.p2align	3, 0x0                          ## @constinit.98
l_constinit.98:
	.quad	-8996981949549908318            ## 0x83244c95be79eea2
	.quad	5087230966250696614             ## 0x4699799c49bd6fa6
	.quad	2901921493521525849             ## 0x2845b2392b6bec59
	.quad	7413256579398063648             ## 0x66e12d94f3d95620

	.p2align	3, 0x0                          ## @constinit.99
l_constinit.99:
	.quad	884452912994769583              ## 0xc46353d039cdaaf
	.quad	4834901526196019579             ## 0x4319055258e8617b
	.quad	0                               ## 0x0
	.quad	4294967295                      ## 0xffffffff

	.p2align	3, 0x0                          ## @constinit.159
l_constinit.159:
	.quad	8784043285714375740             ## 0x79e730d418a9143c
	.quad	8483257759279461889             ## 0x75ba95fc5fedb601
	.quad	8789745728267363600             ## 0x79fb732b77622510
	.quad	1770019616739251654             ## 0x18905f76a53755c6

	.p2align	3, 0x0                          ## @constinit.160
l_constinit.160:
	.quad	-2453807210370345462            ## 0xddf25357ce95560a
	.quad	-8409706061646666660            ## 0x8b4ab8e4ba19e45c
	.quad	-3249199208764148955            ## 0xd2e88688dd21f325
	.quad	-8830996915122840187            ## 0x8571ff1825885d85

	.p2align	3, 0x0                          ## @constinit.162
l_constinit.162:
	.quad	-8863006190035151283            ## 0x850046d410ddd64d
	.quad	-6166866318907440515            ## 0xaa6ae3c1a433827d
	.quad	8296198976379850969             ## 0x732205038d1490d9
	.quad	-667884163863463365             ## 0xf6bb32e43dcf3a3b

	.p2align	3, 0x0                          ## @constinit.163
l_constinit.163:
	.quad	3401986641240187301             ## 0x2f3648d361bee1a5
	.quad	1525831644595056632             ## 0x152cd7cbeb236ff8
	.quad	1849003687033449918             ## 0x19a8fb0e92042dbe
	.quad	8702493044913179195             ## 0x78c577510a5b8a3b

	.p2align	3, 0x0                          ## @constinit.165
l_constinit.165:
	.quad	-23574009011781337              ## 0xffac3f904eebc127
	.quad	-5753357002088807941            ## 0xb027f84a087d81fb
	.quad	7398701556189346968             ## 0x66ad77dd87cbbc98
	.quad	2779682216903406718             ## 0x26936a3fb6ff747e

	.p2align	3, 0x0                          ## @constinit.166
l_constinit.166:
	.quad	-5743114133209634837            ## 0xb04c5c1fc983a7eb
	.quad	6358598532389273114             ## 0x583e47ad0861fe1a
	.quad	8683512038509439374             ## 0x788208311a2ee98e
	.quad	-3030805821043258361            ## 0xd5f06a29e587cc07

	.p2align	3, 0x0                          ## @constinit.168
l_constinit.168:
	.quad	8408419572923862476             ## 0x74b0b50d46918dcc
	.quad	5066733120953500019             ## 0x4650a6edc623c173
	.quad	926242532005776114              ## 0xcdaacace8100af2
	.quad	6301489109130024811             ## 0x577362f541b0176b

	.p2align	3, 0x0                          ## @constinit.169
l_constinit.169:
	.quad	3285079390283344806             ## 0x2d96f24ce4cbaba6
	.quad	1685054835664548935             ## 0x17628471fad6f447
	.quad	7740622190510199342             ## 0x6b6c36dee5ddd22e
	.quad	-8885236780847417245            ## 0x84b14c394c5ab863

	.p2align	3, 0x0                          ## @constinit.171
l_constinit.171:
	.quad	-4748048898908724747            ## 0xbe1b8aaec45c61f5
	.quad	-8003911822661299331            ## 0x90ec649a94b9537d
	.quad	-7774139111501807092            ## 0x941cb5aad076c20c
	.quad	-3961032396731243576            ## 0xc9079605890523c8

	.p2align	3, 0x0                          ## @constinit.172
l_constinit.172:
	.quad	-1499527929896743152            ## 0xeb309b4ae7ba4f10
	.quad	8342189264337602603             ## 0x73c568efe5eb882b
	.quad	3837253281927274344             ## 0x3540a9877e7a1f68
	.quad	8331789856935110934             ## 0x73a076bb2dd1e916

	.p2align	3, 0x0                          ## @constinit.174
l_constinit.174:
	.quad	4627808394696681034             ## 0x403947373e77664a
	.quad	6174000022702321214             ## 0x55ae744f346cee3e
	.quad	-3095496753922202707            ## 0xd50a961a5b17a3ad
	.quad	1371147458593240691             ## 0x13074b5954213673

	.p2align	3, 0x0                          ## @constinit.175
l_constinit.175:
	.quad	-7794778636921871285            ## 0x93d36220d377e44b
	.quad	2998319090323362997             ## 0x299c2b53adff14b5
	.quad	-854324602394665199             ## 0xf424d44cef639f11
	.quad	-6572562282591029409            ## 0xa4c9916d4a07f75f

	.p2align	3, 0x0                          ## @constinit.177
l_constinit.177:
	.quad	524165018444839759              ## 0x746354ea0173b4f
	.quad	3157588572894920951             ## 0x2bd20213d23c00f7
	.quad	-847051985329603832             ## 0xf43eaab50c23bb08
	.quad	1421537803477597699             ## 0x13ba5119c3123e03

	.p2align	3, 0x0                          ## @constinit.178
l_constinit.178:
	.quad	2902517390503550285             ## 0x2847d0303f5b9d4d
	.quad	7440776657136679901             ## 0x6742f2f25da67bdd
	.quad	-1183536458979786347            ## 0xef933bdc77c94195
	.quad	-1518318813288593305            ## 0xeaedd9156e240867

	.p2align	3, 0x0                          ## @constinit.180
l_constinit.180:
	.quad	2878166099891431311             ## 0x27f14cd19499a78f
	.quad	5056053391262430293             ## 0x462ab5c56f9b3455
	.quad	-8101711662430749589            ## 0x8f90f02af02cfc6b
	.quad	-5232187577139387635            ## 0xb763891eb265230d

	.p2align	3, 0x0                          ## @constinit.181
l_constinit.181:
	.quad	-748262015433356937             ## 0xf59da3a9532d4977
	.quad	2441850938900527637             ## 0x21e3327dcf9eba15
	.quad	1314061001345252336             ## 0x123c7b84be60bbf0
	.quad	6263402014353842038             ## 0x56ec12f27706df76

	.p2align	3, 0x0                          ## @constinit.183
l_constinit.183:
	.quad	8487436533858443496             ## 0x75c96e8f264e20e8
	.quad	-6059945222448109503            ## 0xabe6bfed59a7a841
	.quad	3224748875345095424             ## 0x2cc09c0444c8eb00
	.quad	-2280175455979642517            ## 0xe05b3080f0c4e16b

	.p2align	3, 0x0                          ## @constinit.184
l_constinit.184:
	.quad	2213369110503306004             ## 0x1eb7777aa45f3314
	.quad	6246347469485852131             ## 0x56af7bedce5d45e3
	.quad	3129440554298978074             ## 0x2b6e019a88b12f1a
	.quad	605269941184323483              ## 0x86659cdfd835f9b

	.p2align	3, 0x0                          ## @constinit.186
l_constinit.186:
	.quad	3177531230451277512             ## 0x2c18dbd19dc21ec8
	.quad	-7423754583214685895            ## 0x98f9868a0fcf8139
	.quad	8321856985295555401             ## 0x737d2cd648250b49
	.quad	-3719470509835730289            ## 0xcc61c94724b3428f

	.p2align	3, 0x0                          ## @constinit.187
l_constinit.187:
	.quad	876865438755954294              ## 0xc2b407880dd9e76
	.quad	-4306978836819493368            ## 0xc43a8991383fbe08
	.quad	6880705719513638354             ## 0x5f7d2d65779be5d2
	.quad	8678887646434118325             ## 0x78719a54eb3b4ab5

	.p2align	3, 0x0                          ## @constinit.189
l_constinit.189:
	.quad	-1550040870705306620            ## 0xea7d260a6245e404
	.quad	-7069517176679440416            ## 0x9de407956e7fdfe0
	.quad	2302364246994590389             ## 0x1ff3a4158dac1ab5
	.quad	4499255394192625779             ## 0x3e7090f1649c9073

	.p2align	3, 0x0                          ## @constinit.190
l_constinit.190:
	.quad	1906858144627445384             ## 0x1a7685612b944e88
	.quad	2670515414718439880             ## 0x250f939ee57f61c8
	.quad	868537809054295101              ## 0xc0daa891ead643d
	.quad	7535366755622172814             ## 0x68930023e125b88e

	.p2align	3, 0x0                          ## @constinit.192
l_constinit.192:
	.quad	339769604981749608              ## 0x4b71aa7d2697768
	.quad	-6062162901153326541            ## 0xabdedef5ca345a33
	.quad	2596838235904096350             ## 0x2409d29dee37385e
	.quad	5684069910326796630             ## 0x4ee1df77cb83e156

	.p2align	3, 0x0                          ## @constinit.193
l_constinit.193:
	.quad	913125548148611907              ## 0xcac12d91cbb5b43
	.quad	1661497269948077623             ## 0x170ed2f6ca895637
	.quad	2892028918424825190             ## 0x28228cfa8ade6d66
	.quad	9220412792897768138             ## 0x7ff57c9553238aca

	.p2align	3, 0x0                          ## @constinit.195
l_constinit.195:
	.quad	-3691784686143613175            ## 0xccc425634b2ed709
	.quad	1023838193204581133             ## 0xe356769856fd30d
	.quad	-4846765730473011183            ## 0xbcbcd43f559e9811
	.quad	8323909593307920217             ## 0x738477ac5395b759

	.p2align	3, 0x0                          ## @constinit.196
l_constinit.196:
	.quad	3852032956982813055             ## 0x35752b90c00ee17f
	.quad	7526785533690696419             ## 0x68748390742ed2e3
	.quad	8993798556223495105             ## 0x7cd06422bd1f5bc1
	.quad	-306095886232471657             ## 0xfbc08769c9e7b797

	.p2align	3, 0x0                          ## @constinit.198
l_constinit.198:
	.quad	-6754656876898589110            ## 0xa242a35bb0cf664a
	.quad	1328079167955601379             ## 0x126e48f77f9707e3
	.quad	1664008958165329504             ## 0x1717bf54c6832660
	.quad	-383242255448488146             ## 0xfaae7332fd12c72e

	.p2align	3, 0x0                          ## @constinit.199
l_constinit.199:
	.quad	2861243404839114859             ## 0x27b52db7995d586b
	.quad	-4744165493653227582            ## 0xbe29569e832237c2
	.quad	-1665178207430252581            ## 0xe8e4193e2a65e7db
	.quad	1524194541633674171             ## 0x152706dc2eaa1bbb

	.p2align	3, 0x0                          ## @constinit.201
l_constinit.201:
	.quad	8267721299596412251             ## 0x72bcd8b7bc60055b
	.quad	273633183929630283              ## 0x3cc23ee56e27e4b
	.quad	-1282553767069117584            ## 0xee337424e4819370
	.quad	-2113861393989772791            ## 0xe2aa0e430ad3da09

	.p2align	3, 0x0                          ## @constinit.202
l_constinit.202:
	.quad	4663567915067622493             ## 0x40b8524f6383c45d
	.quad	-2925592271918982363            ## 0xd766355442a41b25
	.quad	7273215397645141911             ## 0x64efa6de778a4797
	.quad	2324445691280731636             ## 0x2042170a7079adf4

	.p2align	3, 0x0                          ## @constinit.203
l_constinit.203:
	.quad	1                               ## 0x1
	.quad	-4294967296                     ## 0xffffffff00000000
	.quad	-1                              ## 0xffffffffffffffff
	.quad	4294967294                      ## 0xfffffffe

	.p2align	2, 0x0                          ## @constinit.213
l_constinit.213:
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

	.p2align	2, 0x0                          ## @constinit.214
l_constinit.214:
	.long	1779033703                      ## 0x6a09e667
	.long	3144134277                      ## 0xbb67ae85
	.long	1013904242                      ## 0x3c6ef372
	.long	2773480762                      ## 0xa54ff53a
	.long	1359893119                      ## 0x510e527f
	.long	2600822924                      ## 0x9b05688c
	.long	528734635                       ## 0x1f83d9ab
	.long	1541459225                      ## 0x5be0cd19

	.no_dead_strip	_mk_fn110
	.no_dead_strip	_mk_fn113
.subsections_via_symbols
