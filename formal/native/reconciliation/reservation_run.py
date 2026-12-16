"""Run the bounded reservation prefix over intervals of unsigned lengths.

Words are affine functions represented by their two endpoint values.
All memory addresses and branch choices must be constant on each
interval. Reject changes of carry, unknown data in tests, ambiguous
comparisons, non-affine products and value-dependent addresses. A
single successful path thus covers the whole interval in this model.

Use a fixed stack, distinct aligned synthetic allocation addresses and
a resolved external-call contract. No retained executable is launched.
"""
from dataclasses import dataclass
from operator import add, mul, sub

if __package__:
    from .arm import require
    from .reservation_words import decode
else:
    from arm import require
    from reservation_words import decode

MOD = 1 << 64
MAX = MOD - 1
LIMIT = 65535
WIDTH = (1, 8, 8, 8, 8, 8, 8, 1)
TOP = 0x1_ffff_f000
OUTER = TOP - 768
LOCAL = OUTER - 288
RESULT = OUTER + 416


@dataclass(frozen=True)
class Word:
    left: int
    right: int

    def __post_init__(self):
        require(0 <= self.left < MOD and 0 <= self.right < MOD, "out of range word")

    def fixed(self):
        require(self.left == self.right, "nonconstant operand")
        return self.left


def const(n):
    return Word(n, n)


def known(value):
    require(isinstance(value, Word), "read clobbered register")
    return value


def arithmetic(fn, x, y):
    """A constant quotient ensures no interior wrap or high-word change."""
    known(x)
    known(y)
    if fn is mul:
        require(x.left == x.right or y.left == y.right, "nonlinear product")
    q, a = divmod(fn(x.left, y.left), MOD)
    r, b = divmod(fn(x.right, y.right), MOD)
    require(q == r, "nonuniform wrap")
    return Word(a, b), q


def condition(flags, code):
    # CCs EQ/NE require a definite zero or a strictly one-sided
    # difference. Unsigned inequalities are half-space tests.
    require(flags is not None, "unavailable flags")
    a, b = flags
    lo, hi = sorted((a, b))
    if code in (0, 1):
        require(lo == hi == 0 or hi < 0 or lo > 0, "ambiguous equality")
        return (lo == 0) == (code == 0)
    require(code in (2, 3, 8, 9), "unsupported condition")
    cutoff = 0 if code in (2, 3) else 1
    require(hi < cutoff or lo >= cutoff, "nonuniform comparison")
    return (lo >= cutoff) == (code in (2, 8))


def pointer(i):
    # Disjoint one-MiB slots even for the largest 8-byte column.
    return 0x1_1000_0000 + (5*i % 8)*0x100000


class Run:
    def __init__(self, image, lo, hi, fail):
        require(0 <= lo <= hi <= MAX, "length bounds")
        require(not (lo == 0 < hi or lo < LIMIT <= hi), "split length at capacity boundaries")
        require(fail is None or (lo > 0 and 0 <= fail < 8), "failure lane")
        self.cap = Word(min(lo, LIMIT), min(hi, LIMIT))
        self.fail = fail
        self.image = image
        self.ops = {}
        for name, (base, words) in image.items():
            if name.startswith("_"):
                continue
            for i, w in enumerate(words[:25] if name == "bounded" else words):
                self.ops[base + 4*i] = name, i, w
        self.x = [const((0x9e3779b97f4a7c15 * (i+1)) & MAX) for i in range(31)] + [const(TOP)]
        self.x[1] = Word(lo, hi)
        self.initial = self.x.copy()
        self.saved = None
        self.q = [None]*32
        self.mem = {}
        self.flags = None
        self.pc = image["bounded"][0]
        self.peak = 0
        self.calls = []
        self.released = []
        self.visits = []
        self.cut = False

    def sp(self):
        return known(self.x[31]).fixed()

    def check_stack(self, old):
        sp = self.sp()
        require(TOP - 1200 <= sp <= TOP and sp % 16 == 0, "invalid stack depth")
        self.peak = max(self.peak, TOP-sp)
        # Dead frame slots cannot supply future loads, even on reuse.
        if sp > old:
            for a in range(old, sp, 8):
                self.mem.pop(a, None)

    def read(self, addr):
        require(addr in self.mem and self.sp() <= addr < TOP, "uninitialized stack load")
        return self.mem[addr]

    def transfer(self, load, t, addr, size):
        require(addr % 8 == 0 and self.sp() <= addr and addr + size <= TOP, "stack access")
        if size == 16:
            if load:
                self.q[t] = self.read(addr), self.read(addr+8)
            else:
                require(self.q[t] is not None, "clobbered vector store")
                self.mem[addr], self.mem[addr+8] = self.q[t]
        elif load:
            v = self.read(addr)
            require(t != 31 and size in (4, 8), "unsupported load")
            self.x[t] = v if size == 8 else const(v.fixed() & 0xffff_ffff)
        else:
            require(size == 8, "unsupported store")
            self.mem[addr] = self.reg(t)

    def reg(self, i):
        return const(0) if i == 31 else known(self.x[i])

    def external(self, malloc):
        """Clobber volatile state. Preserve stack, SP and callee-saved X registers."""
        self.pc = self.reg(30).fixed()
        arg = self.reg(0)
        self.x[:19] = [None]*19
        self.x[30] = self.flags = None
        self.q = [None]*32
        if malloc:
            i = len(self.calls)
            require(i < 8 and (self.fail is None or i <= self.fail), "extra allocation")
            require(self.cap.left > 0 and arg == Word(self.cap.left*WIDTH[i], self.cap.right*WIDTH[i]),
                    "allocation size")
            require(self.sp() == LOCAL - 80 - (64 if i == 4 else 0), "allocator stack")
            self.calls.append(arg)
            self.x[0] = const(0 if self.fail == i else pointer(i))
        else:
            i = len(self.released)
            require(self.cut and i < self.fail and arg == const(pointer(i)), "wrong release")
            require(self.sp() == LOCAL - 32, "release stack")
            self.released.append(arg)

    def headers(self, addr, count):
        for i, size in enumerate(WIDTH):
            expected = (self.cap, const(pointer(i))) if i < count else (const(0), const(size))
            require(tuple(self.read(addr + 24*i + k) for k in (0, 8, 16)) ==
                    (*expected, const(0)), "column header " + str(i))

    def failure(self):
        """Check the partial header, error and save assumptions before word 149."""
        k = self.fail
        require(self.saved is not None and k is not None and not self.cut and self.sp() == LOCAL, "unexpected failure")
        self.cut = True
        self.ledger()
        self.headers(LOCAL + 8, k)
        require(len(self.calls) == k+1 and self.reg(0) == const(RESULT), "failure address")
        require(self.q[0] == (const(WIDTH[k]), self.calls[k]), "failure Q0")
        for j, i in enumerate((28, 27, 22, 21, 20, 19, 29, 30)):
            require(self.read(LOCAL + 224 + 8*j) == self.saved[i], "scratch save")

    def enter(self):
        require(self.sp() == OUTER and self.reg(0) == const(RESULT) and self.reg(1) == self.cap,
                "reservation arguments")
        require(self.saved is None, "multiple reservations")
        self.saved = self.initial.copy()
        self.saved[19:22] = const(OUTER+224), self.initial[8], self.initial[0]
        self.saved[25] = self.initial[1]
        self.saved[29:] = const(TOP-16), const(self.image["bounded"][0]+84), const(OUTER)
        require(self.saved[19:] == self.x[19:], "caller bank")
        self.opening = self.mem.copy()
        self.ledger()

    def ledger(self):
        for i, reg in enumerate((28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 29, 30)):
            require(self.read(OUTER + 128 + 8*i) == const(0), "opening ledger")
            require(self.read(OUTER + 672 + 8*i) == self.initial[reg],
                    "bounded save")

    def result(self, edge):
        require(self.saved is not None, "missing reservation")
        require(self.sp() == OUTER and self.saved[19:] == self.x[19:], "restored bank")
        self.ledger()
        k = self.fail
        require(self.cut == (k is not None) and edge == (25 if k is None else 270), "caller edge")
        count = 0 if self.cap.left == 0 else 8
        require(len(self.calls) == (count if k is None else k+1), "allocation count")
        require(len(self.released) == (0 if k is None else k), "release count")
        if k is None:
            self.headers(RESULT, count)
            require(self.reg(8) == self.cap and self.q[0] == (self.read(RESULT+8), const(0)),
                    "success reload")
        else:
            require(self.read(RESULT) == self.reg(8) == const(MAX) and
                    self.q[0] == (self.read(RESULT+8), self.read(RESULT+16)) ==
                    (const(WIDTH[k]), self.calls[k]), "reloaded error")
        end = RESULT + (192 if k is None else 24)
        require({a: v for a, v in self.mem.items() if not RESULT <= a < end} == self.opening,
                "changed caller memory")
        live = self.calls if k is None else self.calls[:-1]
        return {"edge": edge, "instructions": len(self.visits), "peak": self.peak,
                "bytes": [sum(x.left for x in live), sum(x.right for x in live)],
                "requests": len(self.calls), "releases": len(self.released), "trace": self.visits}

    def step(self, instr):
        pc = self.pc
        self.pc += 4
        x = self.x
        match instr:
            case ("bl" | "b" as op, target):
                if op == "bl":
                    x[30] = const(self.pc)
                self.pc = target
            case ("ret", src):
                self.pc = self.reg(src).fixed()
            case ("cond", code, target):
                if condition(self.flags, code):
                    self.pc = target
            case ("cbz" | "cbnz" as op, t, bits, target):
                v = self.reg(t)
                if bits == 32:
                    v = const(v.fixed() & 0xffff_ffff)
                if condition((v.left, v.right), int(op == "cbnz")):
                    self.pc = target
            case ("tbnz", t, bit, target):
                if self.reg(t).fixed() & (1 << bit):
                    self.pc = target
            case ("stp" | "ldp" as op, a, b, n, off, size, mode):
                base = known(x[n]).fixed()
                addr = base if mode == "post" else base + off
                if mode == "pre":
                    x[n] = const(base + off)
                self.transfer(op == "ldp", a, addr, size)
                self.transfer(op == "ldp", b, addr+size, size)
                if mode == "post":
                    x[n] = const(base + off)
            case ("ldr" | "str" as op, t, n, off, size):
                self.transfer(op == "ldr", t, known(x[n]).fixed()+off, size)
            case ("strx", t, n, m):
                self.transfer(False, t, known(x[n]).fixed()+self.reg(m).fixed(), 8)
            case ("mov", d, m) if d != 31:
                # The fifth success can copy a dead X1. Carry poison
                # until overwritten, never allowing it to decide a branch.
                x[d] = const(0) if m == 31 else x[m]
            case ("imm", d, value) if d != 31:
                x[d] = const(value)
            case ("addi" | "subi" as op, d, n, k):
                x[d], _ = arithmetic(add if op == "addi" else sub, x[n], const(k))
            case ("cmp" | "cmpi" | "cmni" as op, n, m):
                a = self.reg(n) if op == "cmp" else known(x[n])
                b = self.reg(m) if op == "cmp" else const(m)
                if op == "cmni":
                    # Only CMN #1, equivalent here to CMP against UINT64_MAX.
                    require(m == 1, "unsupported CMN")
                    b = const(MAX)
                self.flags = a.left-b.left, a.right-b.right
            case ("csel", d, n, m, cc) if d != 31:
                x[d] = self.reg(n if condition(self.flags, cc) else m)
            case ("sub" | "adds" | "mul" | "umulh" as op, d, n, m) if d != 31:
                a, b = self.reg(n), self.reg(m)
                fn = {"sub": sub, "adds": add, "mul": mul, "umulh": mul}[op]
                low, high = arithmetic(fn, a, b)
                x[d] = const(high) if op == "umulh" else low
                if op == "adds":
                    # A positive sum sets Z only when it equals MOD.
                    require(min(a.left+b.left, a.right+b.right) > 0, "unsupported zero sum")
                    self.flags = a.left+b.left-MOD, a.right+b.right-MOD
            case ("zero", d):
                self.q[d] = const(0), const(0)
            case ("fmov", d, n):
                self.q[d] = self.reg(n), const(0)
            case ("ins", d, n):
                require(self.q[d] is not None, "missing low limb")
                self.q[d] = self.q[d][0], self.reg(n)
            case _:
                raise ValueError(f"unsupported operation at {pc:#x}: {instr}")

    def run(self):
        first = self.image["bounded"][0]
        malloc, free = self.image["_malloc"][0], self.image["_free"][0]
        for _ in range(1024):
            if self.pc in (first + 4*25, first + 4*270):
                return self.result((self.pc-first)//4)
            if self.pc in (malloc, free):
                self.external(self.pc == malloc)
                continue
            require(self.pc in self.ops, f"unexpected reservation PC {self.pc:#x}")
            name, index, word = self.ops[self.pc]
            self.visits.append((name, index))
            if name == "scratch":
                if index == 0:
                    self.enter()
                elif index == 149:
                    self.failure()
            sp = self.sp()
            self.step(decode(self.pc, word))
            if self.sp() != sp:
                self.check_stack(sp)
        raise ValueError("reservation instruction bound")


def simulate(image, lo, hi, fail):
    return Run(image, lo, hi, fail).run()
