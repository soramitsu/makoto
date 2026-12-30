#!/usr/bin/env python3.12
"""Machine-code check of libraries/p256's secret paths (constant time and stack wiping).

What it does, for one build shape:

1. `makotoc emit-c --release` (or the checked build's C with --checked) of a root package
   (the p256 library itself with --library, or a small binary root that calls a few public
   functions) and `makotoc emit-core --pretty`, whose `fn #N` numbers name the C functions
   `mk_fnN`.
2. Compiles the C with the recipe's compiler arguments (crates/makoto-cgen/src/recipe.rs
   CC_ARGS at d5d61bd: target arm64-apple-macos14.0, -O3 -fwrapv -fno-strict-aliasing
   -fno-builtin -fno-stack-protector -g0 ...) plus -fstack-check, which the recipe adds for
   0.2 programs on the runtime's task stacks (--no-probes leaves it out), with the Apple
   clang the recipe pins, and disassembles the object with relocations. --binary compares
   the result with a linked build of the same root, function by function.
3. Entry shape. Every public function that handles a secret calls a recursive
   `*_entry(.., depth = 1)`. The check requires that each entry the program calls exists
   out of line (so it was not inlined into its caller), that on its depth != 0 path it
   executes only its prologue, a call to itself, a call to `scrub_stack(levels)` and its
   epilogue, with stack-relative loads and stores only; and that the library's exported
   public functions pass the secret pointer to the entry only and never load through it.
   It also checks the frame and the volatile wipe loop of `scrub_stack`.
4. Taint analysis (an abstract interpreter over the arm64 instructions) of every function
   reachable from the entries. Secret: every byte read through a pointer argument (the
   caller's secret, digest, nonce and output buffers alike), every caller-saved register
   after a call, and everything computed from them. Public: constants, the stack and
   constant-data addresses, loop counters, lengths passed in registers. Reported:
   conditional branches on secret flags or registers, loads and stores whose address
   depends on a secret, divisions with a secret operand, indirect branches on a secret and
   stores below the stack pointer. Declassified by design (DECLASSIFIED_RETURNS): the
   results of `secret_valid` (whether a scalar is in [1, n): the public answer) and
   `sig_half_is_zero` (whether r or s, a half of the published signature, is zero).
   (`to_affine`'s outputs were declassified until 2026-12-19; no shape needs that any
   more, so they are now secret like everything else computed from k or d.) No
   branch is allowed by function name: the r == 0 and s == 0 tests branch on the result
   of `sig_half_is_zero`, which is out of line by construction, so they test a public
   value in whichever function clang inlines `sign_core` into. The report names the
   declassification that makes each such branch public (it re-runs the analysis without
   them, and with each one alone). check_declassifiers (report section 3b) requires
   `sig_half_is_zero` to be out of line, recursive and called in the emitted C only from
   `sign_core` (OUT_OF_LINE_DECLASSIFIERS), and in sign_core's C each call's argument to
   be a variable assigned once and stored by `store_be` at offset 0 (r) or 32 (s) of the
   buffer copied to the output (DECLASSIFIER_ARGUMENT_PUBLISHED_BY), so its result can
   only be r == 0 or s == 0 whatever clang later inlines.
5. Stack depth: the deepest stack pointer the depth-0 work of each entry reaches (frames
   from the prologues, along the call graph; 4096 bytes for an unknown external callee)
   against the bytes `scrub_stack` overwrites below the entry ((levels + 1) frames).
6. --self-test writes faults into copies of the C (MUTATIONS) and requires each to be
   caught with the expected kind of finding; one mutation (sign_core forced inline) must
   instead pass, with its r/s tests made public by `sig_half_is_zero` in the functions it
   was inlined into. In a program root, mutations of functions that the C call graph does
   not reach from the analysed entries are skipped; --only a,b runs the mutations whose
   label or target contains a or b.

The interpreter is conservative where it loses track: memory reached through a pointer
it cannot follow reads as secret, and a callee may write secrets into any stack region it
received. So a reported item can be a false positive; there is no allowlist, and each
declassification in DECLASSIFIED_RETURNS carries its reason;
silence is meaningful only within the model described in NOTES.md ("Constant time").
Nothing here uses the network; work files go to <p256>/target/ct/<shape>.

Usage (from libraries/p256):
    python3.12 conformance/ct_check.py [--self-test]          # library shape
    python3.12 conformance/ct_check.py --root conformance/ct-roots/sign_only
    python3.12 conformance/ct_check.py --root conformance --binary conformance/target/release/p256_conformance
    python3.12 conformance/ct_check.py --checked [--root ...]
    python3.12 conformance/ct_check.py --root <service package> --work <dir> [--self-test --only sign_core]
Exit status 0 when every check passes.
"""

import argparse
import collections
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
MAKOTOC = os.environ.get("MAKOTOC", "/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/makotoc")
TARGET = "arm64-apple-macos14.0"

# Public function -> the recursive entry that must carry all of its secret work.
PUBLIC = {
    "p256::secret_key_valid": "p256::secret_valid_entry",
    "p256::public_key_from_secret": "p256::public_key_entry",
    "p256::sign_prehashed": "p256::sign_entry",
    "p256::rfc6979_nonce": "p256::nonce_entry",
    "p256::sign_prehashed_rfc6979": "p256::sign_rfc6979_entry",
    "p256::sign_sha256": "p256::sign_rfc6979_entry",
}
ENTRIES = sorted(set(PUBLIC.values()))
SCRUB = "p256::scrub_stack"
SCRUB_AREA = 2048
DECLASSIFIED_RETURNS = {
    "p256::secret_valid": "the answer 1 <= x < n is the function's public result",
    "p256::sig_half_is_zero": "whether r or s, a half of the published signature, is zero; "
                              "a zero only fails the signing, which the caller sees",
}
# Declassifiers that must stay out of line whatever clang inlines (so that the declassified
# value is the function's result in every program), with the only source functions allowed
# to call them in the emitted C. A declassifier that is inlined, no longer recursive, or
# called from anywhere else fails the check.
OUT_OF_LINE_DECLASSIFIERS = {
    "p256::sig_half_is_zero": {"p256::sign_core"},
}
# The data rule for each declassifier, checked in the emitted C of every allowed caller
# (before clang inlines anything): the first argument of every call must be a variable
# assigned once in that function and written to the signature buffer by this function,
# and that buffer must be copied to the caller's output. So the value whose zero test is
# declassified is a half of the signature the function returns: r at offset 0, s at 32.
DECLASSIFIER_ARGUMENT_PUBLISHED_BY = {
    "p256::sig_half_is_zero": ("p256::store_be", {"0": "r", "32": "s"}),
}

X_ARGS = ["x%d" % i for i in range(8)]
CALLER_SAVED = ["x%d" % i for i in range(19)] + ["x30"] + ["v%d" % i for i in list(range(8)) + list(range(16, 32))]
CALLEE_SAVED = ["x%d" % i for i in range(19, 30)] + ["v%d" % i for i in range(8, 16)]
WINDOW = 4096


# --------------------------------------------------------------------------------------
# Abstract values
#   ("S",)          secret
#   ("P", c)        public number (c an int when known)
#   ("K",)          address of constant data (public contents)
#   ("T", off)      address in this function's frame, off relative to the entry SP
#   ("PS",)         public address that may point anywhere in this frame
#   ("A", i, d)     pointer argument i (register at entry) plus d (None when unknown)
#   ("X",)          public address of unknown external memory
#   ("U",)          never written (uninitialised stack)

S = ("S",)
PN = ("P", None)
K = ("K",)
PS = ("PS",)
XP = ("X",)
U = ("U",)


def is_ptr(v):
    return v[0] in ("K", "T", "PS", "A", "X")


def join(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a == b:
        return a
    if a[0] == "S" or b[0] == "S":
        return S
    if a[0] == "U":
        return b
    if b[0] == "U":
        return a
    ka, kb = a[0], b[0]
    if ka == "P" and kb == "P":
        return PN
    if ka == "A" and kb == "A" and a[1] == b[1]:
        return ("A", a[1], None)
    if "T" in (ka, kb) or "PS" in (ka, kb):
        return PS
    if ka == "K" and kb == "K":
        return K
    if is_ptr(a) or is_ptr(b):
        return XP
    return PN


def taint(*vals):
    """The kind of a value computed from vals by an operation that is not address math."""
    if any(v is not None and v[0] == "S" for v in vals):
        return S
    if any(v is not None and v[0] in ("T", "PS") for v in vals):
        return PS
    return PN


def add_off(v, imm):
    k = v[0]
    if k == "T":
        return ("T", v[1] + imm)
    if k == "A":
        return ("A", v[1], None if v[2] is None else v[2] + imm)
    if k == "P":
        return ("P", None if v[1] is None else v[1] + imm)
    return v


def add_vals(a, b):
    if a[0] == "S" or b[0] == "S":
        return S
    if a[0] == "P" and b[0] == "P":
        if a[1] is not None and b[1] is not None:
            return ("P", a[1] + b[1])
        return PN
    p, q = (a, b) if is_ptr(a) else (b, a)
    if is_ptr(p) and q[0] in ("P", "U"):
        if q[0] == "P" and q[1] is not None:
            return add_off(p, q[1])
        if p[0] == "T":
            return PS
        if p[0] == "A":
            return ("A", p[1], None)
        return p
    return join(PS if "T" in (a[0], b[0]) else XP, PN)


# --------------------------------------------------------------------------------------
# Disassembly parsing

def canon(r):
    r = r.strip().lower()
    if r in ("sp", "wsp"):
        return "sp"
    if r in ("xzr", "wzr"):
        return "zr"
    if r == "fp":
        return "x29"
    if r == "lr":
        return "x30"
    if r == "nzcv":
        return "flags"
    m = re.fullmatch(r"[xw](\d+)", r)
    if m:
        return "x" + m.group(1)
    m = re.fullmatch(r"[qdshbv](\d+)(\.\w+)?(\[\d+\])?", r)
    if m:
        return "v" + m.group(1)
    return None


def reg_size(r):
    r = r.strip().lower()
    return {"x": 8, "w": 4, "q": 16, "d": 8, "s": 4, "h": 2, "b": 1}.get(r[0], 8) if r not in ("sp", "xzr", "wzr") else (4 if r == "wzr" else 8)


def split_ops(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "[{":
            depth += 1
        elif ch in "]}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def parse_imm(s):
    s = s.strip()
    if s.startswith("#"):
        s = s[1:]
    try:
        return int(s, 0)
    except ValueError:
        return None


class Insn:
    __slots__ = ("addr", "op", "ops", "text", "reloc")

    def __init__(self, addr, op, ops, text):
        self.addr, self.op, self.ops, self.text, self.reloc = addr, op, ops, text, None


def parse_objdump(path):
    funcs = collections.OrderedDict()
    cur = None
    last = None
    for line in open(path):
        m = re.match(r"^([0-9a-f]+) <(.+)>:$", line)
        if m:
            cur = m.group(2)
            funcs[cur] = []
            FUNC_AT[int(m.group(1), 16)] = cur
            continue
        m = re.match(r"^\s+([0-9a-f]+):\s+(ARM64_RELOC_\w+)\s+(\S+)", line)
        if m:
            if last is not None and last.addr == int(m.group(1), 16):
                last.reloc = (m.group(2), m.group(3))
            continue
        m = re.match(r"^\s+([0-9a-f]+):\s+(\S+)\s*(.*?)\s*$", line)
        if m and cur is not None:
            ops_text = re.sub(r"\s*;.*$", "", m.group(3))
            ins = Insn(int(m.group(1), 16), m.group(2), split_ops(ops_text), line.strip())
            funcs[cur].append(ins)
            last = ins
    # calls through the GOT: `ldr xN, [xN]` (GOT_LOAD_PAGEOFF12 sym) then `blr xN`
    for insns in funcs.values():
        for prev, ins in zip(insns, insns[1:]):
            if (ins.op == "blr" and prev.op == "ldr" and prev.reloc and
                    prev.reloc[0] == "ARM64_RELOC_GOT_LOAD_PAGEOFF12" and
                    canon(prev.ops[0]) == canon(ins.ops[0])):
                GOT_CALL[ins.addr] = prev.reloc[1]
    return funcs


def branch_target(ins):
    for o in ins.ops:
        m = re.match(r"0x([0-9a-f]+)", o)
        if m:
            return int(m.group(1), 16)
    return None


FUNC_AT = {}   # start address -> symbol (calls inside one symbol carry no relocation)
GOT_CALL = {}  # address of a blr through the GOT -> external symbol


def call_target(ins):
    if ins.reloc and ins.reloc[0] == "ARM64_RELOC_BRANCH26":
        return ins.reloc[1]
    if ins.op == "bl":
        return FUNC_AT.get(branch_target(ins))
    if ins.op == "blr":
        return GOT_CALL.get(ins.addr)
    return None


COND_BRANCH = re.compile(r"^(b\.\w+|cbn?z|tbn?z)$")
FLAG_READERS = {"adc", "adcs", "sbc", "sbcs", "ngc", "ngcs", "csel", "csinc", "csinv", "csneg", "cset",
                "csetm", "cinc", "cinv", "cneg", "ccmp", "ccmn", "fcsel"}
FLAG_WRITERS = {"adds", "subs", "adcs", "sbcs", "ands", "bics", "negs", "ngcs", "cmp", "cmn", "tst",
                "ccmp", "ccmn", "fcmp"}
NO_DEST = {"cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp"}
DEST_ALSO_SRC = {"movk", "bfi", "bfxil", "bfm", "bit.16b", "bif.16b", "bsl.16b", "ins", "mla", "mls"}


# --------------------------------------------------------------------------------------
# The interpreter

class Summary:
    def __init__(self):
        self.args = {}        # register -> joined value passed by callers
        self.pin = {}         # arg register -> {offset: value} (caller memory seen through it)
        self.pin_all = {}     # arg register -> value for unknown offsets (join)
        self.pout = {}        # arg register -> {offset: value} written through it
        self.pout_all = {}    # arg register -> value written at unknown offsets
        self.ret = {}         # x0, x1, v0 -> value at return
        self.depth = 0        # deepest SP offset reached (positive bytes)
        self.calls = []       # (callee, sp offset at the call)

    def key(self):
        return (sorted(self.args.items()), sorted((k, sorted(v.items())) for k, v in self.pin.items()),
                sorted(self.pin_all.items()), sorted((k, sorted(v.items())) for k, v in self.pout.items()),
                sorted(self.pout_all.items()), sorted(self.ret.items()))


class State:
    __slots__ = ("r", "m", "esc")

    def __init__(self, r=None, m=None, esc=None):
        self.r = r if r is not None else {}
        self.m = m if m is not None else {}
        self.esc = esc            # lowest stack offset whose address was stored in memory

    def copy(self):
        return State(dict(self.r), dict(self.m), self.esc)

    def join_from(self, o):
        changed = False
        for k in set(self.r) | set(o.r):
            v = join(self.r.get(k), o.r.get(k))
            if v != self.r.get(k):
                self.r[k] = v
                changed = True
        for k in set(self.m) | set(o.m):
            a, b = self.m.get(k, U), o.m.get(k, U)
            v = join(a, b)
            if v != self.m.get(k, U):
                self.m[k] = v
                changed = True
        if o.esc is not None and (self.esc is None or o.esc < self.esc):
            self.esc = o.esc
            changed = True
        return changed


class Analyzer:
    def __init__(self, funcs, names, declass=None):
        self.funcs = funcs
        self.names = names            # symbol -> source name
        self.declass = set(DECLASSIFIED_RETURNS) if declass is None else set(declass)
        self.sym = {v: k for k, v in names.items()}
        self.sums = collections.defaultdict(Summary)
        self.findings = collections.defaultdict(list)
        self.collect = False

    # ---- helpers ------------------------------------------------------------------
    def get(self, st, r):
        c = canon(r)
        if c == "zr":
            return ("P", 0)
        if c is None:
            return PN
        return st.r.get(c, S)

    def setr(self, st, r, v):
        c = canon(r)
        if c in (None, "zr"):
            return
        st.r[c] = v

    def operand_val(self, st, o):
        o = o.strip()
        if o.startswith("#"):
            v = parse_imm(o)
            return ("P", v)
        parts = o.split()
        base = parts[0]
        c = canon(base)
        if c is not None:
            v = self.get(st, base)
            if len(parts) > 1:           # shifted or extended register operand
                if v[0] == "P" and v[1] is not None and parts[1] in ("lsl", "lsl#") and len(parts) > 2:
                    sh = parse_imm(parts[2])
                    return ("P", v[1] << sh) if sh is not None else PN
                return taint(v)
            return v
        if re.match(r"0x[0-9a-f]+", o):
            return ("P", int(o.split()[0], 16))
        return PN

    def note(self, fn, kind, ins, why=""):
        if self.collect and (kind, ins.addr) not in {(k, a) for k, a, _, _ in self.findings[fn]}:
            self.findings[fn].append((kind, ins.addr, ins.text, why))

    def mem_read(self, st, fn, addr, size):
        if addr[0] == "T":
            vals = [st.m.get(addr[1] + i, U) for i in range(size)]
            first = vals[0]
            if all(v == first for v in vals) and first[0] != "U":
                if is_ptr(first) and size < 8:
                    return PN
                return first
            out = None
            for v in vals:
                out = join(out, PN if v[0] == "U" else (v if not is_ptr(v) else PN))
            return out
        if addr[0] == "K":
            return PN
        if addr[0] == "A":
            summ = self.sums[fn]
            i, d = addr[1], addr[2]
            if d is None:
                return S
            pin = summ.pin.get(i)
            if pin is None:
                return S
            out = None
            po = summ.pout.get(i, {})
            for k in range(size):
                v = pin.get(d + k, summ.pin_all.get(i, S) or S)
                # what this function or its callees wrote through the same pointer
                v = join(v, po.get(d + k))
                v = join(v, summ.pout_all.get(i))
                out = join(out, v)
            if out is not None and is_ptr(out) and size == 8:
                return XP          # a pointer stored in caller memory: external to this frame
            return out if out is not None else S
        return S

    def mem_write(self, st, fn, addr, size, val, weak=False):
        if val[0] == "A":
            summ = self.sums[fn]
            summ.pout_all[val[1]] = join(summ.pout_all.get(val[1]), S)
        if is_ptr(val) and val[0] in ("T", "PS"):
            off = val[1] if val[0] == "T" else -10 ** 9
            if st.esc is None or off < st.esc:
                st.esc = off
        if addr[0] == "T":
            for i in range(size):
                k = addr[1] + i
                st.m[k] = join(st.m.get(k, U), val) if weak else val
        elif addr[0] == "PS":
            for k in list(st.m.keys()):
                st.m[k] = join(st.m[k], val)
            st.m["__all"] = join(st.m.get("__all", U), val)
        elif addr[0] == "A":
            summ = self.sums[fn]
            i, d = addr[1], addr[2]
            if d is None:
                summ.pout_all[i] = join(summ.pout_all.get(i), val)
            else:
                po = summ.pout.setdefault(i, {})
                for k in range(size):
                    po[d + k] = join(po.get(d + k), val)

    def address(self, st, fn, ins, mem_ops):
        """(address value, writeback register, new base value) for a memory operand."""
        first = mem_ops[0]
        m = re.match(r"^\[([^\]]+)\](!?)$", first)
        if not m:
            return PN, None, None
        inner = split_ops(m.group(1))
        pre_wb = m.group(2) == "!"
        base_r = inner[0]
        base = self.get(st, base_r)
        addr = base
        idx_val = None
        if len(inner) > 1:
            if inner[1].startswith("#"):
                addr = add_off(base, parse_imm(inner[1]))
            else:
                ir = inner[1].split()[0]
                iv = self.get(st, ir)
                idx_val = iv
                shift = 0
                if len(inner) > 2:
                    mm = re.search(r"#(\d+)", inner[2])
                    if mm:
                        shift = int(mm.group(1))
                    if "sxtw" in inner[2] or "uxtw" in inner[2]:
                        iv = taint(iv) if iv[0] != "P" or iv[1] is None else ("P", iv[1] & 0xffffffff)
                if iv[0] == "P" and iv[1] is not None:
                    addr = add_off(base, iv[1] << shift)
                else:
                    addr = add_vals(base, taint(iv) if iv[0] == "S" else PN)
        if base[0] == "S" or (idx_val is not None and idx_val[0] == "S"):
            self.note(fn, "secret-address", ins)
            addr = S
        wb_reg, wb_val = None, None
        if pre_wb:
            wb_reg, wb_val = base_r, addr
        elif len(mem_ops) > 1 and mem_ops[1].startswith("#"):
            wb_reg, wb_val = base_r, add_off(base, parse_imm(mem_ops[1]))
        return addr, wb_reg, wb_val

    # ---- one instruction -------------------------------------------------------------
    def step(self, st, fn, ins, summ):
        op, ops = ins.op, ins.ops
        base_op = op.split(".")[0] if not op.startswith("b.") else op

        if op in ("nop", "brk", "udf", "hint"):
            return
        if op == "ret":
            for r in ("x0", "x1", "v0"):
                summ.ret[r] = join(summ.ret.get(r), st.r.get(r, S))
            return
        if COND_BRANCH.match(op):
            if op.startswith("b."):
                v = st.r.get("flags", S)
            else:
                v = self.get(st, ops[0])
            if v[0] == "S":
                self.note(fn, "secret-branch", ins)
            return
        if op in ("b", "bl", "blr", "br"):
            tgt = call_target(ins)
            if op in ("blr", "br"):
                if self.get(st, ops[0])[0] == "S":
                    self.note(fn, "secret-indirect-branch", ins)
            if op == "b" and tgt is None:
                return
            self.call(st, fn, ins, tgt, summ)
            if op == "b":
                for r in ("x0", "x1", "v0"):
                    summ.ret[r] = join(summ.ret.get(r), st.r.get(r, S))
            return

        # memory
        if base_op in ("ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw", "ldur", "ldurb", "ldurh",
                       "ldursb", "ldursh", "ldursw", "ldp", "ldpsw", "str", "strb", "strh", "stur",
                       "sturb", "sturh", "stp"):
            is_pair = base_op in ("ldp", "ldpsw", "stp")
            nregs = 2 if is_pair else 1
            regs = ops[:nregs]
            mem_ops = ops[nregs:]
            if ins.reloc and ins.reloc[0].startswith("ARM64_RELOC_PAGEOFF12"):
                # literal load from a constant symbol
                for r in regs:
                    self.setr(st, r, PN)
                return
            if ins.reloc and ins.reloc[0].startswith("ARM64_RELOC_GOT"):
                for r in regs:
                    self.setr(st, r, PN)
                return
            addr, wb_reg, wb_val = self.address(st, fn, ins, mem_ops)
            if base_op.endswith("b") or base_op in ("ldrsb", "ldursb"):
                size = 1
            elif base_op.endswith("h") or base_op in ("ldrsh", "ldursh"):
                size = 2
            elif base_op in ("ldrsw", "ldursw", "ldpsw"):
                size = 4
            else:
                size = reg_size(regs[0])
            if base_op.startswith("ld"):
                for j, r in enumerate(regs):
                    self.setr(st, r, self.mem_read(st, fn, add_off(addr, j * size) if addr[0] != "S" else S, size))
            else:
                sp = st.r.get("sp")
                if addr[0] == "T" and sp and sp[0] == "T" and addr[1] < sp[1] and not (wb_reg and canon(wb_reg) == "sp"):
                    self.note(fn, "store-below-sp", ins)
                for j, r in enumerate(regs):
                    a = add_off(addr, j * size) if addr[0] != "S" else S
                    if a[0] != "S":
                        self.mem_write(st, fn, a, size, self.get(st, r))
            if wb_reg is not None:
                self.setr(st, wb_reg, wb_val)
            return

        if re.match(r"^(ld|st|ca|sw|prfm)", base_op):
            raise SystemExit("unhandled memory instruction in %s: %s" % (fn, ins.text))
        if op in ("udiv", "sdiv"):
            if any(self.operand_val(st, o)[0] == "S" for o in ops[1:]):
                self.note(fn, "secret-division", ins)
            self.setr(st, ops[0], taint(*[self.operand_val(st, o) for o in ops[1:]]))
            return
        if op == "mrs":
            self.setr(st, ops[0], st.r.get("flags", S) if canon(ops[1]) == "flags" else PN)
            return
        if op == "msr":
            if canon(ops[0]) == "flags":
                st.r["flags"] = taint(self.get(st, ops[1]))
            return
        if op == "adrp":
            if ins.reloc and re.match(r"^(l_constinit|lCPI|l_|___const|_\.str)", ins.reloc[1]) or \
               (ins.reloc and not ins.reloc[1].startswith("_mk_fn") and "GOT" not in ins.reloc[0]):
                self.setr(st, ops[0], K)
            else:
                self.setr(st, ops[0], PN)
            return
        if op == "adr":
            self.setr(st, ops[0], K)
            return

        # data processing
        reads_flags = base_op in FLAG_READERS
        writes_flags = base_op in FLAG_WRITERS
        if base_op in NO_DEST:
            srcs = [self.operand_val(st, o) for o in ops if not re.match(r"^(eq|ne|hs|lo|hi|ls|ge|lt|gt|le|mi|pl|vs|vc|cs|cc|al)$", o)]
            if reads_flags:
                srcs.append(st.r.get("flags", S))
            st.r["flags"] = taint(*srcs)
            return
        if not ops:
            return
        dst = ops[0]
        src_ops = ops[1:]
        if op in ("mov", "movz", "movn") and len(src_ops) == 1:
            v = self.operand_val(st, src_ops[0])
            if op == "movn" and v[0] == "P" and v[1] is not None:
                v = ("P", ~v[1])
            self.setr(st, dst, v)
            return
        if (base_op in ("add", "sub") and not op.endswith("s") and "." not in op and
                (len(src_ops) == 2 or (len(src_ops) == 3 and src_ops[1].startswith("#") and src_ops[2] == "lsl #12"))):
            if len(src_ops) == 3:
                src_ops = [src_ops[0], src_ops[1] + ", lsl #12"]
            a = self.operand_val(st, src_ops[0])
            b_text = src_ops[1]
            if ins.reloc and ins.reloc[0].startswith("ARM64_RELOC_PAGEOFF12"):
                self.setr(st, dst, a)
                return
            imm = parse_imm(b_text.split(",")[0]) if b_text.startswith("#") else None
            if imm is None and b_text.startswith("#"):
                raise SystemExit("cannot parse immediate in %s: %s" % (fn, ins.text))
            if imm is not None:
                if "lsl #12" in b_text or b_text.endswith(", lsl #12"):
                    imm <<= 12
                self.setr(st, dst, add_off(a, imm if base_op == "add" else -imm))
                return
            b = self.operand_val(st, b_text)
            if base_op == "add":
                self.setr(st, dst, add_vals(a, b))
            else:
                if b[0] == "P" and b[1] is not None:
                    self.setr(st, dst, add_off(a, -b[1]))
                elif a[0] == "T" and b[0] == "T":
                    self.setr(st, dst, ("P", a[1] - b[1]))
                else:
                    self.setr(st, dst, taint(a, b) if not is_ptr(a) else add_vals(a, b))
            return
        # generic: destination from all sources
        srcs = []
        for o in src_ops:
            if re.match(r"^(eq|ne|hs|lo|hi|ls|ge|lt|gt|le|mi|pl|vs|vc|cs|cc|al)$", o):
                continue
            srcs.append(self.operand_val(st, o))
        if reads_flags:
            srcs.append(st.r.get("flags", S))
        if base_op in DEST_ALSO_SRC or op in DEST_ALSO_SRC or re.search(r"\[\d+\]$", dst):
            srcs.append(self.get(st, dst))
        v = taint(*srcs) if srcs else PN
        if writes_flags:
            st.r["flags"] = v
        self.setr(st, dst, v)

    def call(self, st, fn, ins, tgt, summ):
        sp = st.r.get("sp")
        sp_off = sp[1] if sp and sp[0] == "T" else 0
        summ.calls.append((tgt, sp_off))
        if tgt == STACK_PROBE:
            # libsystem_pthread ___chkstk_darwin: stores x10, x11 at [sp - 16, sp), probes the
            # pages of the frame size in x9 (branches on sp and x9 only), restores x10, x11
            # and returns; every other register is preserved apart from the flags and the
            # linker's x16, x17.
            if self.get(st, "x9")[0] not in ("P", "K"):
                self.note(fn, "secret-probe-size", ins)
            st.r["x16"] = PN
            st.r["x17"] = PN
            st.r["flags"] = PN
            return
        callee = tgt if tgt in self.funcs and tgt in self.analyzed else None
        args = {r: st.r.get(r, S) for r in X_ARGS + ["x8"] + ["v%d" % i for i in range(8)]}
        if callee is not None:
            cs = self.sums[callee]
            for r, v in args.items():
                if v[0] == "U":
                    continue
                pv = v
                cs.args[r] = join(cs.args.get(r), pv)
                if v[0] == "T":
                    pin = cs.pin.setdefault(r, {})
                    for k in range(0, min(WINDOW, max(0, -v[1]))):
                        a = v[1] + k
                        mv = st.m.get(a, st.m.get("__all", U))
                        if mv[0] == "U":
                            continue
                        pin[k] = join(pin.get(k), mv)
                elif v[0] == "A":
                    src_pin = summ.pin.get(v[1], {})
                    pin = cs.pin.setdefault(r, {})
                    if v[2] is None:
                        cs.pin_all[r] = join(cs.pin_all.get(r), S)
                    else:
                        for k, mv in src_pin.items():
                            if k - v[2] >= 0:
                                pin[k - v[2]] = join(pin.get(k - v[2]), mv)
                        if summ.pin_all.get(v[1]) is not None:
                            cs.pin_all[r] = join(cs.pin_all.get(r), summ.pin_all[v[1]])
                elif v[0] in ("PS", "X", "P"):
                    cs.pin_all[r] = join(cs.pin_all.get(r), S)
        # effects on this frame and on our own pointer arguments
        for r, v in args.items():
            if callee is not None:
                cs = self.sums[callee]
                written = cs.pout.get(r, {})
                wall = cs.pout_all.get(r)
                declass = self.names.get(callee) in self.declass
                if declass:
                    # everything a declassified function outputs is public, and its result
                    # region is written in full (a returned struct): a strong update
                    written = {k: (PN if w[0] == "S" else w) for k, w in written.items()}
                    wall = None
            else:
                written, wall, declass = {}, S, False
            if v[0] == "T":
                for k, wv in written.items():
                    a = v[1] + k
                    st.m[a] = wv if declass else join(st.m.get(a, U), wv)
                if wall is not None:
                    for a in [k for k in st.m if isinstance(k, int) and k >= v[1]]:
                        st.m[a] = join(st.m[a], wall)
                    for a in range(v[1], min(0, v[1] + WINDOW)):
                        if a not in st.m:
                            st.m[a] = wall
            elif v[0] == "PS":
                if wall is not None or written:
                    w = wall if wall is not None else S
                    for a in list(st.m.keys()):
                        st.m[a] = join(st.m[a], w)
            elif v[0] == "A":
                for k, wv in written.items():
                    if v[2] is None:
                        summ.pout_all[v[1]] = join(summ.pout_all.get(v[1]), wv)
                    else:
                        po = summ.pout.setdefault(v[1], {})
                        po[v[2] + k] = join(po.get(v[2] + k), wv)
                if wall is not None:
                    summ.pout_all[v[1]] = join(summ.pout_all.get(v[1]), wall)
        if st.esc is not None:
            for a in [k for k in st.m if isinstance(k, int) and k >= st.esc]:
                st.m[a] = S
            st.m["__all"] = S
        for r in CALLER_SAVED:
            st.r[r] = S
        st.r["flags"] = S
        if callee is not None:
            name = self.names.get(callee, callee)
            for r in ("x0", "x1", "v0"):
                v = self.sums[callee].ret.get(r, S)
                if v[0] == "A":
                    # a pointer the callee received: translate to this caller's view
                    base = args.get(v[1], S)
                    v = add_off(base, v[2]) if v[2] is not None and base[0] != "S" else (
                        S if base[0] == "S" else add_vals(base, PN))
                elif is_ptr(v) and v[0] != "K":
                    v = XP
                if name in self.declass and v[0] == "S":
                    v = PN
                st.r[r] = v

    # ---- one function --------------------------------------------------------------
    def analyze(self, fn):
        insns = self.funcs[fn]
        summ = self.sums[fn]
        summ.calls = []
        index = {ins.addr: i for i, ins in enumerate(insns)}
        leaders = {0}
        for i, ins in enumerate(insns):
            if COND_BRANCH.match(ins.op) or ins.op in ("b", "ret", "br", "brk"):
                if i + 1 < len(insns):
                    leaders.add(i + 1)
                t = branch_target(ins)
                if t in index and call_target(ins) is None:
                    leaders.add(index[t])
        order = sorted(leaders)
        blocks = {}
        for j, s in enumerate(order):
            e = order[j + 1] if j + 1 < len(order) else len(insns)
            blocks[s] = (s, e)
        init = State()
        for r in ["x%d" % i for i in range(31)] + ["v%d" % i for i in range(32)]:
            init.r[r] = PN if r in CALLEE_SAVED or r == "x30" or r == "x29" else S
        for r in X_ARGS + ["x8"] + ["v%d" % i for i in range(8)]:
            v = summ.args.get(r)
            if v is None:
                init.r[r] = ("A", r, 0) if r in X_ARGS or r == "x8" else S
            elif is_ptr(v):
                init.r[r] = ("A", r, 0)
            else:
                init.r[r] = v
        init.r["sp"] = ("T", 0)
        init.r["flags"] = PN
        states = {0: init}
        work = [0]
        min_sp = 0
        visits = collections.Counter()
        while work:
            b = work.pop()
            s, e = blocks[b]
            st = states[b].copy()
            for i in range(s, e):
                ins = insns[i]
                self.step(st, fn, ins, summ)
                sp = st.r.get("sp")
                if sp and sp[0] == "T":
                    min_sp = min(min_sp, sp[1])
            last = insns[e - 1]
            succ = []
            if last.op == "ret" or last.op in ("br", "brk", "udf") or (last.op == "b" and call_target(last)):
                succ = []
            elif last.op == "b":
                t = branch_target(last)
                succ = [index[t]] if t in index else []
            elif COND_BRANCH.match(last.op):
                t = branch_target(last)
                succ = ([index[t]] if t in index else []) + ([e] if e < len(insns) else [])
            else:
                succ = [e] if e < len(insns) else []
            for nb in succ:
                if nb not in states:
                    states[nb] = st.copy()
                    work.append(nb)
                elif states[nb].join_from(st):
                    visits[nb] += 1
                    if visits[nb] > 200:
                        raise SystemExit("no fixpoint in %s" % fn)
                    work.append(nb)
        summ.depth = -min_sp
        return states

    def run(self, roots, root_args):
        # reachable set
        seen, stack = [], list(roots)
        while stack:
            f = stack.pop()
            if f in seen or f not in self.funcs:
                continue
            seen.append(f)
            for ins in self.funcs[f]:
                t = call_target(ins)
                if t and t not in seen:
                    stack.append(t)
        self.analyzed = set(seen)
        for f in roots:
            for r, v in root_args.get(f, {}).items():
                self.sums[f].args[r] = v
        for it in range(60):
            before = {f: self.sums[f].key() for f in seen}
            for f in seen:
                self.analyze(f)
            if all(self.sums[f].key() == before[f] for f in seen):
                break
        else:
            raise SystemExit("interprocedural fixpoint not reached")
        self.collect = True
        self.findings.clear()
        for f in seen:
            self.analyze(f)
        return seen


# --------------------------------------------------------------------------------------
# Build

def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit("command failed: %s" % " ".join(cmd))
    return r.stdout


PROBES = True   # 0.2 programs on the runtime's task stacks add -fstack-check (makoto-cgen recipe.rs)


def cc_args(target):
    sdk = run(["xcrun", "--show-sdk-path"]).strip()
    res = run(["clang", "-print-resource-dir"]).strip()
    return ["clang", "--no-default-config", "-target", target, "-std=c11", "-O3", "-fwrapv",
            "-fno-strict-aliasing", "-Wall", "-Wextra", "-Wdate-time", "-Wno-infinite-recursion",
            "-fno-stack-check", "-fno-stack-protector", "-fno-builtin", "-fno-modules", "-fno-autolink",
            "-D_FORTIFY_SOURCE=0", "-g0", "-integrated-as", "-isysroot", sdk, "-nostdinc",
            "-isystem", res + "/include", "-isystem", sdk + "/usr/include"] + (["-fstack-check"] if PROBES else [])


def emit(root, library, work, checked=False):
    os.makedirs(work, exist_ok=True)
    env = dict(os.environ)
    env.setdefault("XDG_CACHE_HOME", os.path.join(PKG, "target", "xdg-cache"))
    c_path = os.path.join(work, "release.c")
    core_path = os.path.join(work, "core.txt")
    with open(c_path, "w") as f:
        f.write(run([MAKOTOC, "emit-c"] + ([] if checked else ["--release"]) +
                    (["--library"] if library else []) + [root], env=env))
    with open(core_path, "w") as f:
        f.write(run([MAKOTOC, "emit-core", "--pretty", root], env=env))
    version = run(["clang", "--version"]).splitlines()[0]
    return c_path, core_path, version


def core_names(core_path):
    names = {}
    for line in open(core_path):
        m = re.match(r"fn #(\d+) (?:pub )?([\w@:]+)\(", line)
        if m:
            names["_mk_fn" + m.group(1)] = m.group(2)
    return names


# --------------------------------------------------------------------------------------
# Checks

def outer_path(insns, depth_reg):
    """Instructions an entry executes when depth != 0, or None if the shape is unexpected."""
    index = {ins.addr: i for i, ins in enumerate(insns)}
    i, path, guard = 0, [], 0
    while i < len(insns) and guard < 400:
        guard += 1
        ins = insns[i]
        path.append(ins)
        if ins.op in ("cbz", "cbnz") and canon(ins.ops[0]) == depth_reg:
            t = index.get(branch_target(ins))
            i = (i + 1) if ins.op == "cbz" else t
            continue
        if COND_BRANCH.match(ins.op):
            return None
        if ins.op == "ret":
            return path
        if ins.op == "b":
            if call_target(ins):
                return path
            i = index.get(branch_target(ins))
            continue
        i += 1
    return None


def check_entries(funcs, names, out):
    sym = {v: k for k, v in names.items()}
    ok = True
    scrub_sym = sym.get(SCRUB)
    levels_seen = {}
    for e in ENTRIES:
        s = sym.get(e)
        if s is None:
            out.append("  %-28s not in this program (not called)" % e)
            continue
        if s not in funcs:
            if s in C_REACHABLE:
                out.append("  FAIL %s: inlined (no out-of-line symbol %s)" % (e, s))
                ok = False
            else:
                out.append("  --   %-28s not called by this program" % e)
            continue
        insns = funcs[s]
        nparams = None
        # the depth parameter is the last register argument
        for line in CORE_LINES:
            m = re.match(r"fn #%s .*\((.*)\) ->" % s[len("_mk_fn"):], line)
            if m:
                nparams = len([p for p in m.group(1).split(",") if p.strip()])
        depth_reg = "x%d" % (nparams - 1)
        path = outer_path(insns, depth_reg)
        if path is None:
            out.append("  FAIL %s: unexpected control flow on the depth != 0 path" % e)
            ok = False
            continue
        calls = [call_target(i) for i in path if i.op in ("bl", "b") and call_target(i)]
        loads = [i for i in path if i.op.startswith("ld")]
        bad_loads = [i for i in loads if not re.search(r"\[sp", " ".join(i.ops))]
        stores = [i for i in path if i.op.startswith("st")]
        bad_stores = [i for i in stores if not re.search(r"\[sp", " ".join(i.ops))]
        levels = None
        for j, ins in enumerate(path):
            if ins.op == "bl" and call_target(ins) == scrub_sym:
                for back in reversed(path[:j]):
                    if back.op == "mov" and canon(back.ops[0]) == "x0":
                        levels = parse_imm(back.ops[1])
                        break
        good = calls == [s, scrub_sym] and not bad_loads and not bad_stores and levels is not None
        levels_seen[e] = levels
        out.append("  %s %-28s %s: outer path %d instructions, calls %s, scrub levels %s%s" % (
            "ok  " if good else "FAIL", e, s, len(path),
            " then ".join(names.get(c, c) for c in calls), levels,
            "" if not (bad_loads or bad_stores) else ", non-stack memory access: " +
            "; ".join(i.text for i in bad_loads + bad_stores)))
        ok = ok and good
    return ok, levels_seen


def check_exports(funcs, names, out):
    """Library shape: an exported public function (and any out-of-line copy of it) never
    loads through the secret pointer it receives in x0, and hands that pointer only to its
    entry."""
    sym = {v: k for k, v in names.items()}
    ok = True
    for pub, entry in PUBLIC.items():
        export = "_makoto_4p256_4p256_" + pub.split("::")[1]
        if export not in funcs:
            continue
        ps = sym.get(pub)
        bodies = [export] + ([ps] if ps in funcs else [])
        msgs = []
        reached = False
        for b in bodies:
            holders = {"x0"}
            for ins in funcs[b]:
                ops = ins.ops
                if ins.op == "mov" and len(ops) == 2 and canon(ops[1]) in holders:
                    holders.add(canon(ops[0]))
                    continue
                if ins.op.startswith("ld") or ins.op.startswith("st"):
                    m = re.search(r"\[(\w+)", " ".join(ops))
                    if m and canon(m.group(1)) in holders:
                        msgs.append("memory access through the secret pointer: " + ins.text)
                    if ins.op.startswith("st") and any(canon(o) in holders for o in ops[:2]):
                        msgs.append("stores the secret pointer: " + ins.text)
                    if ins.op.startswith("ld"):
                        for o in ops[:2]:
                            holders.discard(canon(o))
                    continue
                if ins.op in ("bl", "b") and call_target(ins):
                    t = call_target(ins)
                    tname = names.get(t, t)
                    passed = [r for r in X_ARGS if r in holders]
                    if tname == entry or t == ps:
                        reached = True
                    elif passed:
                        msgs.append("passes the secret pointer (%s) to %s" % (",".join(passed), tname))
                    holders = {h for h in holders if h in CALLEE_SAVED}
                    continue
                if ops and canon(ops[0]) in holders and not COND_BRANCH.match(ins.op) and ins.op not in NO_DEST:
                    holders.discard(canon(ops[0]))
        if not reached:
            msgs.append("never calls %s" % entry)
        good = not msgs
        out.append("  %s %-28s -> %s%s" % ("ok  " if good else "FAIL", pub, entry, "" if good else ": " + "; ".join(msgs)))
        ok = ok and good
    return ok


def scrub_frame(funcs, names, out):
    sym = {v: k for k, v in names.items()}
    s = sym.get(SCRUB)
    if s is None or s not in funcs:
        out.append("  FAIL scrub_stack not out of line")
        return None
    insns = funcs[s]
    frame = 0
    for ins in insns:
        if ins.op == "stp" and len(ins.ops) == 3 and re.match(r"\[sp, #-(0x[0-9a-f]+|\d+)\]!", ins.ops[2]):
            frame += parse_imm(re.search(r"#-(0x[0-9a-f]+|\d+)", ins.ops[2]).group(1))
        elif ins.op == "sub" and canon(ins.ops[0]) == "sp" and canon(ins.ops[1]) == "sp":
            imm = parse_imm(ins.ops[2])
            if len(ins.ops) > 3 and "lsl #12" in ins.ops[3]:
                imm <<= 12
            frame += imm
        elif ins.op == "bl" or ins.op.startswith("cb"):
            break
    saved = sum(16 for ins in insns if ins.op == "stp" and "[sp" in ins.ops[2] and ins.ops[0].startswith("x"))
    # the volatile wipe: strb wzr, [xA, xB] in a loop up to the area size, xA = sp
    text = "\n".join(i.text for i in insns)
    loop = re.search(r"mov\s+(x\d+), sp.*?strb\s+wzr, \[\1, (x\d+)\].*?add\s+\2, \2, #0x1.*?cmp\s+\2, #0x800", text, re.S)
    full = frame == SCRUB_AREA + saved and loop is not None
    out.append("  %s scrub_stack %s: frame %d bytes = %d area + %d saved registers; volatile byte loop over the area %s" % (
        "ok  " if full else "FAIL", s, frame, SCRUB_AREA, saved, "found" if loop else "NOT found"))
    return frame if full else None


def depth_of(an, f, seen, exclude):
    if f in seen:
        return 0
    seen = seen | {f}
    s = an.sums[f]
    d = s.depth
    for callee, sp_off in s.calls:
        if callee is None or callee in exclude:
            continue
        if callee == f:
            continue
        if callee == STACK_PROBE:
            d = max(d, -sp_off + STACK_PROBE_DEPTH)
            continue
        cd = depth_of(an, callee, seen, exclude) if callee in an.analyzed else 4096
        d = max(d, -sp_off + cd)
    return d


CORE_LINES = []
C_REACHABLE = set()
STACK_PROBE = "___chkstk_darwin"
STACK_PROBE_DEPTH = 16


C_ATTRIBUTE_WORDS = {"__attribute__", "visibility", "noinline", "always_inline"}


def c_function_spans(c_text):
    """Function definitions of the emitted C: [(name, is a root, body start, body end)].
    A definition is a line at column 0 that starts with `static`, `int main` or
    `__attribute__` and ends in `) {`; its name is the last identifier before a `(` that is
    not an attribute word. Roots are main and the exported (non-static) functions."""
    out = []
    for m in re.finditer(r"^(static\b|int main\b|__attribute__)[^\n;]*\) \{$", c_text, re.M):
        idents = [w for w in re.findall(r"\b(\w+)\(", m.group(0)) if w not in C_ATTRIBUTE_WORDS]
        if not idents:
            continue
        end = c_text.index("\n}\n", m.end())
        out.append((idents[-1], not m.group(1).startswith("static"), m.end(), end))
    return out


def c_functions(c_text):
    """name -> (set of names it calls, is a root)."""
    return {name: (set(re.findall(r"\b(\w+)\(", c_text[a:b])), root)
            for name, root, a, b in c_function_spans(c_text)}


def c_reach(fns, roots):
    seen, stack = set(), list(roots)
    while stack:
        f = stack.pop()
        if f in seen or f not in fns:
            continue
        seen.add(f)
        stack.extend(fns[f][0])
    return seen


def c_reachable(c_text):
    """Functions reachable in the emitted C from main and from exported functions."""
    fns = c_functions(c_text)
    seen = c_reach(fns, [f for f, (_, root) in fns.items() if root])
    return {"_" + f for f in seen if f.startswith("mk_fn")}


def check_declassifiers(funcs, names, c_text, out):
    """Each out-of-line declassifier the program reaches must be an out-of-line symbol whose
    depth != 0 path calls itself (recursive, so clang cannot inline it), and in the C it may
    be called only by itself and by the functions OUT_OF_LINE_DECLASSIFIERS allows."""
    sym = {v: k for k, v in names.items()}
    fns = c_functions(c_text)
    spans = c_function_spans(c_text)
    ok = True
    for d, allowed in OUT_OF_LINE_DECLASSIFIERS.items():
        s = sym.get(d)
        cname = s[1:] if s else None
        if s is None or cname not in fns:
            out.append("  --   %-28s not in this program" % d)
            continue
        callers = sorted(f for f, (calls, _) in fns.items() if cname in calls and f != cname)
        caller_names = [names.get("_" + f, f) for f in callers]
        bad_callers = [n for n in caller_names if n not in allowed]
        msgs = []
        # every textual use outside a prototype must lie inside a recognised definition
        for m in re.finditer(r"\b%s\(" % cname, c_text):
            line = c_text[c_text.rfind("\n", 0, m.start()) + 1:c_text.find("\n", m.start())]
            if line.rstrip().endswith(";") and re.match(r"^static\b", line):
                continue                       # a prototype
            if line.rstrip().endswith("{") and re.match(r"^(static\b|__attribute__)", line):
                continue                       # its own definition
            if not any(a <= m.start() < b for _, _, a, b in spans):
                msgs.append("used outside any recognised function: %s" % line.strip()[:80])
        published = []
        rule = DECLASSIFIER_ARGUMENT_PUBLISHED_BY.get(d)
        for caller in callers:
            if names.get("_" + caller) not in allowed or rule is None:
                continue
            store = sym.get(rule[0], "_?")[1:]
            body = next(c_text[a:b] for n, _, a, b in spans if n == caller)
            for m in re.finditer(r"\b%s\(" % cname, body):
                am = re.match(r"\s*(v\d+)\s*,", body[m.end():])
                if not am:
                    msgs.append("%s passes %r, not a variable" % (
                        names.get("_" + caller), body[m.end():m.end() + 60].split(";")[0]))
                    continue
                arg = am.group(1)
                assigned = len(re.findall(r"^\s*%s = " % arg, body, re.M))
                stores = re.findall(r"\b%s\(%s, &\(mk_slice_uint8_t\)\{ \.data = (v\d+)\.data, [^}]*\}, "
                                    r"UINT64_C\((\d+)\)\)" % (store, arg), body)
                halves = [(buf, rule[1].get(off)) for buf, off in stores
                          if rule[1].get(off) and re.search(r"^\s*\(\*v\d+\) = %s;" % buf, body, re.M)]
                if assigned != 1 or not halves:
                    msgs.append("%s tests %s, which is not a half of the signature it returns (assigned %d times;"
                                " %s calls with it: %d)" % (names.get("_" + caller), arg, assigned, rule[0],
                                                             len(stores)))
                else:
                    published.append("%s = %s" % (arg, "/".join(h for _, h in halves)))
        if bad_callers:
            msgs.append("called in the C from %s, which is not allowed to declassify" % ", ".join(bad_callers))
        if s not in funcs:
            if s in C_REACHABLE:
                msgs.append("inlined (no out-of-line symbol %s)" % s)
            else:
                out.append("  --   %-28s not called by this program" % d)
                continue
        else:
            nparams = None
            for line in CORE_LINES:
                m = re.match(r"fn #%s .*\((.*)\) ->" % s[len("_mk_fn"):], line)
                if m:
                    nparams = len([p for p in m.group(1).split(",") if p.strip()])
            path = outer_path(funcs[s], "x%d" % (nparams - 1)) if nparams else None
            calls = [call_target(i) for i in path if i.op in ("bl", "b") and call_target(i)] if path else []
            if path is None or s not in calls:
                msgs.append("its depth != 0 path does not call itself (not recursive in the machine code)")
        good = not msgs
        where = "called in the C from %s%s" % (
            ", ".join(caller_names) or "nothing",
            " on %s, the halves it stores with %s and copies to its output" % (", ".join(published), rule[0])
            if published else "")
        out.append("  %s %-28s %s: %s" % ("ok  " if good else "FAIL", d, s if s in funcs else "-",
                                         ("out of line and recursive; " + where) if good else
                                         "; ".join(msgs) + "; " + where))
        ok = ok and good
    return ok


def attribute(funcs, names, roots, root_args, base):
    """Which declassification makes each finding of the analysis without declassifications
    go away: {fn: [(kind, addr, text, [declassifiers that alone suffice])]}."""
    def findings(declass):
        an = Analyzer(funcs, names, declass)
        an.run(roots, root_args)
        return {f: {(k, a): t for k, a, t, _ in v} for f, v in an.findings.items()}
    none = findings(())
    alone = {d: findings((d,)) for d in DECLASSIFIED_RETURNS}
    out = {}
    for f, items in none.items():
        have = {(k, a) for k, a, _, _ in base.get(f, [])}
        for key, text in sorted(items.items(), key=lambda kv: kv[0][1]):
            if key in have:
                continue
            by = [d for d in DECLASSIFIED_RETURNS if key not in alone[d].get(f, {})]
            out.setdefault(f, []).append((key[0], key[1], text, by))
    return out


def analyse(c_path, core_path, work, library, label, verbose=False, attribution=False):
    """Compile one C file, disassemble it and run every check. Returns (ok, lines, kinds,
    attributed) where attributed maps a function to the findings that declassifications
    remove (only with attribution=True)."""
    obj = os.path.join(work, label + "_arm64.o")
    run(cc_args(TARGET) + ["-c", c_path, "-o", obj])
    asm = os.path.join(work, label + "_arm64.s")
    with open(asm, "w") as f:
        f.write(run(["objdump", "-d", "-r", "--no-show-raw-insn", obj]))
    del CORE_LINES[:]
    CORE_LINES.extend(open(core_path).read().splitlines())
    c_text = open(c_path).read()
    C_REACHABLE.clear()
    C_REACHABLE.update(c_reachable(c_text))
    FUNC_AT.clear()
    GOT_CALL.clear()
    names = core_names(core_path)
    funcs = parse_objdump(asm)
    sym = {v: k for k, v in names.items()}
    out = []
    kinds = set()
    ok = True

    out.append("1. Entry points (recursive, out of line; depth != 0 path = call self, then scrub)")
    e_ok, levels = check_entries(funcs, names, out)
    if not e_ok:
        kinds.add("entry")
    ok = ok and e_ok
    if library:
        out.append("2. Exported public functions hand the secret pointer to their entry only")
        x_ok = check_exports(funcs, names, out)
        if not x_ok:
            kinds.add("export")
        ok = ok and x_ok
    out.append("3. scrub_stack frame")
    frame = scrub_frame(funcs, names, out)
    if frame is None:
        kinds.add("scrub")
    ok = ok and frame is not None

    out.append("3b. Declassifiers kept out of line by construction")
    d_ok = check_declassifiers(funcs, names, c_text, out)
    if not d_ok:
        kinds.add("declassifier")
    ok = ok and d_ok

    roots = [sym[e] for e in ENTRIES if sym.get(e) in funcs]
    an = Analyzer(funcs, names)
    root_args = {r: {x: ("A", x, 0) for x in X_ARGS + ["x8"]} for r in roots}
    seen = an.run(roots, root_args)
    attributed = attribute(funcs, names, roots, root_args, an.findings) if attribution else {}
    out.append("4. Taint analysis of %d functions reachable from the entries%s" % (
        len(seen), "; no branch is allowed by name, and the lines 'public by' name the declassification that"
        " makes a finding of the analysis without declassifications go away" if attribution else ""))
    for f in seen:
        name = names.get(f, f)
        nbr = sum(1 for i in funcs[f] if COND_BRANCH.match(i.op))
        idx = sum(1 for i in funcs[f] if (i.op.startswith("ld") or i.op.startswith("st"))
                  and re.search(r"\[\w+, [xw]\d+", " ".join(i.ops)))
        bad = []
        for kind, addr, text, why in an.findings.get(f, []):
            bad.append((kind, text))
            kinds.add(kind)
        out.append("  %s %-8s %-28s %4d insns, %2d conditional branches, %2d register-indexed accesses, frame %d" % (
            "ok  " if not bad else "FAIL", f.replace("_mk_fn", "fn"), name, len(funcs[f]), nbr, idx, an.sums[f].depth))
        for kind, addr, text, by in attributed.get(f, []):
            out.append("      public by %s: %s %s  (%s)" % (
                " or ".join(by) if by else "several declassifications together", kind, text,
                "; ".join(DECLASSIFIED_RETURNS[d] for d in by) if by else "none suffices alone"))
        for kind, text in bad:
            out.append("      %s: %s" % (kind, text))
        ok = ok and not bad

    out.append("5. Stack depth of the depth-0 work against the scrub")
    scrub_sym = sym.get(SCRUB)
    for e in ENTRIES:
        s = sym.get(e)
        if s not in funcs:
            continue
        d = depth_of(an, s, set(), {scrub_sym})
        lv = levels.get(e)
        cover = (lv + 1) * frame if (lv is not None and frame) else 0
        good = cover >= d
        if not good:
            kinds.add("depth")
        out.append("  %s %-28s work reaches %5d bytes below the entry; scrub overwrites %5d (%s levels)" % (
            "ok  " if good else "FAIL", e, d, cover, lv))
        ok = ok and good
    if verbose:
        for f in seen:
            out.append("  calls of %s: %s" % (names.get(f, f), ", ".join(
                "%s@%d" % (names.get(c, c), o) for c, o in an.sums[f].calls)))
    return ok, out, kinds, attributed


# Each mutation inserts code at the start of one function's C body (or rewrites a call),
# and must be caught with the given kind of finding. They show that the checks above can
# see the faults they are meant to exclude.
PROBE = "static volatile uint64_t mk_ct_probe;\n"
MUTATIONS = [
    ("table read at a secret index (lookup)", "p256::lookup",
     "return v0->data[v1 & 15];", "secret-address"),
    ("branch on a secret limb (sc_mul)", "p256::sc_mul",
     "if (v0.data[0] & 1) { mk_ct_probe = 1; }", "secret-branch"),
    ("division by a secret (sc_mul)", "p256::sc_mul",
     "mk_ct_probe = UINT64_C(0xfedcba9876543210) / (v0.data[1] | 1);", "secret-division"),
    ("branch on a secret byte inside secret_valid", "p256::secret_valid",
     "if (v0->data[0] == 0x55) { mk_ct_probe = 2; }", "secret-branch"),
    ("branch on the HMAC key (hmac_sha256)", "p256::hmac_sha256",
     "if (v0->data[3] & 0x80) { mk_ct_probe = 3; }", "secret-branch"),
    ("store at a secret index (rfc6979_core)", "p256::rfc6979_core",
     "{ static volatile uint8_t box[256]; box[v0->data[5]] = 1; }", "secret-address"),
    ("branch on a secret limb in the inversion (sc_invert_mont)", "p256::sc_invert_mont",
     "if (v0.data[2] >> 63) { mk_ct_probe = 4; }", "secret-branch"),
    ("table read at a secret window (mul_ct)", "p256::mul_ct",
     "{ static volatile uint64_t box[16]; mk_ct_probe = box[v0.data[0] & 15]; }", "secret-address"),
    ("branch on a coordinate in the field multiply (fe_mul)", "p256::fe_mul",
     "if (v0.data[0] == v1.data[0]) { mk_ct_probe = 5; }", "secret-branch"),
    ("branch on a secret limb in load_be's result (load_be)", "p256::load_be",
     "if (v0->data[v1 & 7] == 9) { mk_ct_probe = 6; }", "secret-branch"),
    ("entry without the scrub (secret_valid_entry)", "p256::secret_valid_entry",
     "@scrub", "entry"),
    ("entry that no longer recurses (sign_entry)", "p256::sign_entry",
     "@norecurse", "entry"),
    # The r == 0 and s == 0 tests. The allowance must follow the data (the result of
    # sig_half_is_zero), never a function name, and must not hide a secret branch beside it.
    ("secret branch beside the r/s tests (sign_core)", "p256::sign_core",
     "if ((*v0).data[0] & 1) { mk_ct_probe = 7; }", "secret-branch"),
    ("sign_core inlined into its callers: the r/s tests move with it", "p256::sign_core",
     "@inline", "pass-moved"),
    ("secret branch in the function that now holds the inlined r/s tests", "p256::sign_core",
     "@inline+if ((*v0).data[0] & 1) { mk_ct_probe = 8; }", "secret-branch"),
    ("r/s tests moved into a third function, without the declassifier", "p256::sign_core",
     "@plainzero", "secret-branch"),
    ("r/s tests moved into a third function that calls the declassifier", "p256::sign_core",
     "@thirdcaller", "declassifier"),
    ("zero test no longer out of line (sig_half_is_zero flattened, inlined)", "p256::sig_half_is_zero",
     "@flatten", "declassifier"),
    ("declassifier applied to the secret scalar instead of r (sign_core)", "p256::sign_core",
     "@secretarg", "declassifier"),
]


def mutate(c_text, names, target, code):
    sym = {v: k for k, v in names.items()}
    fn = sym[target][1:]                       # mk_fnN
    m = re.search(r"^static [^\n;]*\b%s\([^\n;]*\) \{$" % fn, c_text, re.M)
    if not m:
        raise SystemExit("mutation target %s (%s) not found" % (target, fn))
    body_end = c_text.index("\n}\n", m.end())
    zero = sym["p256::sig_half_is_zero"][1:]
    plain = sym["p256::is_zero_limbs"][1:]
    if code.startswith("@inline"):
        # force clang to inline the function into every caller
        head = c_text[m.start():m.end()]
        forced = head.replace("static ", "static inline __attribute__((always_inline)) ", 1)
        extra = code[len("@inline+"):] if code.startswith("@inline+") else ""
        return c_text[:m.start()] + forced + ("\n    " + extra if extra else "") + c_text[m.end():]
    if code == "@plainzero":
        # the zero tests computed by is_zero_limbs instead of the declassifier
        body = re.sub(r"\b%s\((\w+), UINT64_C\(1\)\)" % zero, r"%s(\1)" % plain, c_text[m.end():body_end])
        assert body != c_text[m.end():body_end]
        return c_text[:m.end()] + body + c_text[body_end:]
    if code == "@thirdcaller":
        # a new function calls the declassifier for sign_core
        body = re.sub(r"\b%s\((\w+), UINT64_C\(1\)\)" % zero, r"mk_ct_third(&\1)", c_text[m.end():body_end])
        assert body != c_text[m.end():body_end]
        helper = ("static __attribute__((noinline)) uint8_t mk_ct_third(mk_a4_uint64_t *a) {\n"
                  "    return %s(*a, UINT64_C(1));\n}\n\n" % zero)
        return c_text[:m.start()] + helper + c_text[m.start():m.end()] + body + c_text[body_end:]
    if code == "@secretarg":
        # the first zero test asks about the secret scalar d (load_be of *v0) instead of r
        body = c_text[m.end():body_end]
        d_var = re.search(r"^\s*(v\d+) = %s\(&\(mk_slice_uint8_t\)\{ \.data = \(\*v0\)\.data," %
                          sym["p256::load_be"][1:], body, re.M).group(1)
        body2 = re.sub(r"\b%s\(v\d+, UINT64_C\(1\)\)" % zero, "%s(%s, UINT64_C(1))" % (zero, d_var), body, count=1)
        assert body2 != body
        return c_text[:m.end()] + body2 + c_text[body_end:]
    if code == "@flatten":
        # no recursion: the self-call becomes the plain test, and clang may inline it
        head = c_text[m.start():m.end()].replace("static ", "static inline __attribute__((always_inline)) ", 1)
        body = re.sub(r"\b%s\((\w+), [^;]*\);" % fn, r"%s(\1);" % plain, c_text[m.end():body_end])
        assert body != c_text[m.end():body_end]
        return c_text[:m.start()] + head + body + c_text[body_end:]
    if code == "@scrub":
        scrub = sym[SCRUB][1:]
        body = re.sub(r"%s\(UINT64_C\(\d+\)\)" % scrub, "UINT64_C(0)", c_text[m.end():body_end])
        return c_text[:m.end()] + body + c_text[body_end:]
    if code == "@norecurse":
        # the self-call becomes a direct call of the core: the entry no longer recurses
        core = sym["p256::sign_core"][1:]
        body = re.sub(r"\b%s\(([^;]*), [^,;]*\);" % fn, r"%s(\1);" % core, c_text[m.end():body_end])
        return c_text[:m.end()] + body + c_text[body_end:]
    return c_text[:m.end()] + "\n    " + code + c_text[m.end():]


def normalised_bodies(asm_path):
    """Instruction text per mk_fn symbol, without relocations, addresses and the page
    offsets the linker fills in: adrp pages, and the immediate of an add, load or store
    whose base register still holds an adrp page."""
    out, cur, pages = {}, None, set()
    for line in open(asm_path):
        s = line.strip()
        m = re.match(r"^([0-9a-f]+) <(.+)>:$", s)
        if m:
            cur, pages = m.group(2), set()
            out[cur] = []
            continue
        if "ARM64_RELOC" in s or cur is None:
            continue
        m = re.match(r"^\s*[0-9a-f]+:\s+(\S+)\s*(.*)$", line)
        if not m:
            continue
        op, rest = m.group(1), re.sub(r"\s*;.*$", "", m.group(2)).strip()
        rest = re.sub(r"0x[0-9a-f]+ <[^>]+>", "<T>", rest)
        ops = split_ops(rest)
        dest = canon(ops[0]) if ops else None
        if op == "adrp":
            rest = re.sub(r"0x[0-9a-f]+", "PAGE", rest)
            out[cur].append(op + " " + rest)
            pages.add(dest)
            continue
        base = re.search(r"\[(\w+)", rest)
        if op == "add" and len(ops) == 3 and canon(ops[1]) in pages:
            rest = "%s, %s, #OFF" % (ops[0], ops[1])
        elif base and canon(base.group(1)) in pages:
            rest = re.sub(r"\[(\w+)(, #-?0x[0-9a-f]+|, #-?\d+)?\]", r"[\1, #OFF]", rest)
        out[cur].append(op + " " + rest)
        if dest in pages and not op.startswith("st"):
            pages.discard(dest)
    return out


def compare_binary(binary, work, out):
    """Check that the linked binary carries exactly the analysed code."""
    asm = os.path.join(work, "linked.s")
    with open(asm, "w") as f:
        f.write(run(["objdump", "-d", "--no-show-raw-insn", binary]))
    mine = normalised_bodies(os.path.join(work, "release_arm64.s"))
    theirs = normalised_bodies(asm)
    fns = [f for f in mine if f.startswith("_mk_fn")]
    differ = [f for f in fns if theirs.get(f) != mine[f]]
    good = not differ
    out.append("  %s %d of %d functions of %s are identical to the analysed object%s" % (
        "ok  " if good else "FAIL", len(fns) - len(differ), len(fns), binary,
        "" if good else "; differ: " + ", ".join(differ[:12])))
    return good


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", default=PKG, help="package to emit (default: the p256 library)")
    ap.add_argument("--work", default=None, help="work directory (default <p256>/target/ct/<shape>)")
    ap.add_argument("--self-test", action="store_true", help="also run the mutations, each must be caught")
    ap.add_argument("--checked", action="store_true",
                    help="analyse the checked build's C (runtime safety checks kept) instead of the release C")
    ap.add_argument("--binary", default=None,
                    help="a linked build of the same root (e.g. target/release/<name>): check that its code is the analysed code")
    ap.add_argument("--no-probes", action="store_true",
                    help="compile without -fstack-check (a 0.1 program, or one without the runtime)")
    ap.add_argument("--only", default=None,
                    help="with --self-test: run only the mutations whose label or target contains one of these "
                         "comma-separated texts")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    global PROBES
    PROBES = not args.no_probes
    root = os.path.abspath(args.root)
    library = root == PKG
    shape = "library" if library else os.path.basename(root.rstrip("/"))
    if args.checked:
        shape += "-checked"
    work = args.work or os.path.join(PKG, "target", "ct", shape)
    c_path, core_path, version = emit(root, library, work, args.checked)
    ok, lines, _, _ = analyse(c_path, core_path, work, library, "release", args.verbose, attribution=True)
    out = ["p256 machine-code check, shape %s (%s), %s, %s, %s" % (
               shape, root, TARGET, version, "stack probes on (-fstack-check)" if PROBES else "stack probes off"),
           "work files: %s" % work] + lines
    if args.binary:
        out.append("6. The linked binary")
        ok = compare_binary(os.path.abspath(args.binary), work, out) and ok
    out.append("RESULT: %s" % ("PASS" if ok else "FAIL"))
    if args.self_test:
        names = core_names(core_path)
        c_text = open(c_path).read()
        c_text = c_text.replace("#include <stdint.h>\n", "#include <stdint.h>\n" + PROBE, 1)
        out.append("Self-test: each mutation of the C must be caught (pass-moved: must pass, with the r/s"
                   " tests public by sig_half_is_zero outside sign_core)")
        caught_all = True
        sym = {v: k for k, v in names.items()}
        cfns = c_functions(c_text)
        reached = c_reach(cfns, [f for f, (_, root) in cfns.items() if root])
        on_path = c_reach(cfns, [sym[e][1:] for e in ENTRIES if sym.get(e) and sym[e][1:] in reached])
        for i, (label, target, code, want) in enumerate(MUTATIONS):
            if args.only and not any(w in label or w in target for w in args.only.split(",")):
                continue
            if sym.get(target, "")[1:] not in on_path:
                out.append("  skip    %-58s %s is not on a secret path of this program" % (label, target))
                continue
            mpath = os.path.join(work, "mutation%d.c" % i)
            with open(mpath, "w") as f:
                f.write(mutate(c_text, names, target, code))
            moved = want == "pass-moved"
            mok, mlines, kinds, attributed = analyse(mpath, core_path, work, library, "mutation%d" % i,
                                                     attribution=moved)
            if moved:
                core_sym = sym["p256::sign_core"]
                holders = sorted({names.get(f, f) for f, items in attributed.items()
                                  for _, _, _, by in items if "p256::sig_half_is_zero" in by})
                caught = mok and core_sym not in set(parse_objdump(os.path.join(work, "mutation%d_arm64.s" % i))) \
                    and bool(holders) and "p256::sign_core" not in holders
                found = ("passes; r/s tests public by sig_half_is_zero in " + ", ".join(holders)) if holders else (
                    ", ".join(sorted(kinds)) or "passes, but no r/s test found outside sign_core")
                if not mok:
                    found = "FAILED: " + ", ".join(sorted(kinds))
            else:
                caught = (not mok) and want in kinds
                found = ", ".join(sorted(kinds)) or "nothing"
                where = []
                for l in mlines:
                    if l.startswith("  FAIL"):
                        m = re.search(r"\b(\w+::[\w@]+)", l)
                        if m and m.group(1) not in where:
                            where.append(m.group(1))
                if where:
                    found += " (in %s)" % ", ".join(where)
            caught_all = caught_all and caught
            out.append("  %s %-58s expected %-15s found %s" % (("ok     " if moved else "caught ") if caught else
                                                                ("WRONG  " if moved else "MISSED "), label, want, found))
        out.append("SELF-TEST: %s" % ("PASS" if caught_all else "FAIL"))
        ok = ok and caught_all
    text = "\n".join(out)
    print(text)
    with open(os.path.join(work, "report.txt"), "w") as f:
        f.write(text + "\n")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
