"""Translate the linked AArch64 prefix writers and the bounded Text writer.

The unsigned path witnesses select traces only. Lean proves each selected edge,
address and result over the entire indicated width/capacity class. A class
partition includes every u64 and every valid or invalid destination cursor.
"""
import argparse
from dataclasses import dataclass
from core_binding import binding_digest
import json
import os
from pathlib import Path
import subprocess
import tempfile

from crc16 import require, signed
from macho import Image
from text_object import call
from utf8 import Routine

W = 1 << 64
HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Val:
    n: int
    term: str
    # A right-shift of the original unsigned value, for exact digit stores.
    shift: int | None = None


def lit(n):
    return Val(n, str(n))


def arith(a, op, b):
    n = a.n + b.n if op == "+" else a.n - b.n
    if a.term.lstrip("-").isdigit() and b.term.lstrip("-").isdigit():
        return lit(n)
    if b.term == "0":
        return a
    return Val(n, f"({a.term} {op} {b.term})")


class Trace:
    def __init__(self, k, region, compact, fixed_width=8):
        self.k = k
        self.width = k if compact else fixed_width
        self.compact = compact
        self.region = region
        self.lo = 0 if k == 1 or not compact else 128**(k-1)
        self.hi = min(128**k, W) if compact else W
        self.value = Val(self.lo, "v", 0)
        self.start = Val(10, "pos")
        self.end = Val({"past": 9, "short": 10, "fit": 10+self.width}[region], "lim")
        self.guards = {}
        self.stores = []

    def compare(self, a, relation, b):
        truth = {"=": a.n == b.n, "<": a.n < b.n, "≤": a.n <= b.n}[relation]
        if a.term != b.term and not (a.term.lstrip("-").isdigit() and b.term.lstrip("-").isdigit()):
            pred = f"({a.term} {relation} {b.term})"
            self.guards[pred if truth else "¬ " + pred] = None
        return truth

    def expect(self, a, relation, b):
        require(self.compare(a, relation, b), f"witness violates {a.term} {relation} {b.term}")

    def word(self, raw):
        # Exactly one wrap is possible for unsigned ADD or SUB.
        if self.compare(raw, "<", lit(0)):
            return arith(raw, "+", lit(W))
        if self.compare(raw, "<", lit(W)):
            return raw
        return arith(raw, "-", lit(W))

    def lsr(self, a, shift):
        require(a.shift is not None, "shift operand has no source-bit interpretation")
        bits = a.shift + shift
        return Val(a.n >> shift, f"(v / {1<<bits})", bits)

    def store(self, offset, src, size, continuation=False):
        # Only STR X, STRB, and STRB of a proved W-register OR #0x80 occur.
        i = len(self.stores)
        self.expect(offset, "=", arith(self.start, "+", lit(i)))
        self.expect(arith(offset, "+", lit(size)), "≤", self.end)
        if self.compact:
            require(size == 1 and i < self.k and src.shift == 7*i, "wrong digit or digit position")
            require(continuation == (i+1 < self.k), "wrong continuation bit")
            if not continuation:
                self.expect(src, "<", lit(128))
        else:
            require(i == 0 and size == self.width and src.shift == 0 and not continuation, "wrong fixed word")
        self.stores.extend(range(i, i+size))

    def lemma(self, prefix):
        reg = {
            "past": "lim < pos",
            "short": f"pos ≤ lim ∧ lim < pos + {self.width}",
            "fit": f"pos + {self.width} ≤ lim",
        }[self.region]
        result = " ∧\n      ".join(self.guards) or "True"
        return (f"theorem {prefix} (v pos lim : Int) (_hv : {self.lo} ≤ v ∧ v < {self.hi}) "
                f"(_hp : 0 ≤ pos ∧ pos < {W}) (_hl : 0 ≤ lim ∧ lim < {W}) "
                f"(_space : {reg}) :\n    {result} := by\n  repeat' constructor\n  all_goals omega\n")


def prefix_trace(r, t):
    # X0 points at a valid {data, len} slice and SP has a private frame.
    r.fixed(0, [0xa9bf7bfd, 0x910003fd, 0xa9402809])
    x = {1:t.start, 2:lit(int(t.compact)), 3:t.value, 9:"base", 10:t.end, 31:lit(0)}
    flags = None
    pc = 12

    def condition(cc):
        a,b = flags
        if cc == 0: return t.compare(a, "=", b)
        if cc == 1: return not t.compare(a, "=", b)
        if cc == 2: return t.compare(b, "≤", a)
        if cc == 3: return t.compare(a, "<", b)
        if cc == 8: return t.compare(b, "<", a)
        raise ValueError(f"unsupported flags {cc}")

    for _ in range(256):
        w = r.get(pc)
        d, n, m = w&31, w>>5&31, w>>16&31
        branch = w & 0x7e000000 == 0x34000000 or w & 0xff000010 == 0x54000000
        compare = w & 0xffc0001f in (0xf100001f,0xb100001f) or w & 0xffe0fc1f == 0xeb00001f
        if not branch and not compare and w != 0xa8c17bfd:
            require(d < 18, "write to reserved, callee-saved, SP or zero register")
        if w & 0xffc00000 in (0x91000000,0xd1000000,0xf1000000,0xb1000000):
            require(n != 31, "unexpected addressing through SP")
        if w & 0x7e000000 == 0x34000000:
            # Only X registers or the W boolean in W2 are tested.
            require(w>>31 or d==2, "narrow comparison on non-boolean")
            zero = t.compare(x[d], "=", lit(0))
            if zero != bool(w>>24&1):
                pc += 4*signed(w>>5&0x7ffff, 19)
                continue
        elif w & 0xff000010 == 0x54000000:
            if condition(w&15):
                pc += 4*signed(w>>5&0x7ffff, 19)
                continue
        elif w & 0xffc0fc00 == 0xd340fc00:
            x[d] = t.lsr(x[n], w>>16&63)
        elif w & 0x7fe00000 == 0x52800000:
            require(w>>31 or not (w>>22&1), "invalid narrow MOVZ shift")
            x[d] = lit((w>>5&65535) << (16*(w>>21&3)))
        elif w & 0xffe0ffe0 == 0xaa0003e0:
            x[d] = x[m]
        elif w & 0xffe0ffe0 == 0xaa2003e0:  # MVN = maxU64 - x
            x[d] = arith(lit(W-1), "-", x[m])
        elif w == 0x3219006d:  # ORR W13,W3,#128, observed only by STRB
            x[13] = ("continuation", x[3])
        elif w & 0xffc00000 == 0x91000000:
            x[d] = t.word(arith(x[n], "+", lit(w>>10&4095)))
        elif w & 0xffc00000 in (0xd1000000, 0xf1000000):
            rhs = lit(w>>10&4095)
            if w>>29&1:
                flags = x[n],rhs
            if d != 31:
                x[d] = t.word(arith(x[n], "-", rhs))
        elif w & 0xffe0fc00 in (0xcb000000, 0xeb000000):
            if w>>29&1:
                flags = x[n],x[m]
            if d != 31:
                x[d] = t.word(arith(x[n], "-", x[m]))
        elif w & 0xffe0fc00 == 0x8b000000:
            require(x[n] == "base", "wrong buffer in pointer addition")
            x[d] = ("address",x[m])
        elif w == 0xfa482900:  # CCMP X8,#8,#0,HS
            # Only C is consumed after this instruction. NZCV=0 has C=0.
            flags = (x[8],lit(8)) if condition(2) else (lit(0),lit(1))
        elif w & 0xffc003ff == 0xb100003f:  # CMN X1,#imm (only carry used)
            require(w>>10&4095, "unmodeled CMN zero immediate")
            a = arith(x[1], "+", lit(w>>10&4095))
            flags = a,lit(W)
        elif w & 0xffe0fc00 in (0xf8206800, 0x38206800):
            require(x[n] == "base", "wrong store base")
            size = 8 if w>>30 == 3 else 1
            t.store(x[m], x[d], size)
        elif w & 0xffe00c00 == 0x38000400:  # STRB Wt,[Xn],#simm9
            addr,offs = x[n]
            tag,digit = x[d]
            require(addr=="address" and tag=="continuation", "wrong post-index digit store")
            t.store(offs,digit,1,True)
            x[n] = (addr,arith(offs,"+",lit(signed(w>>12&511,9))))
        elif w == 0xa8c17bfd:
            r.fixed(pc+4,[0xd65f03c0])
            ok = t.region == "fit"
            t.expect(x[0], "=", lit(int(ok)))
            t.expect(x[1], "=", arith(t.start,"+",lit(t.width)) if ok else lit(0))
            require(len(t.stores) == (t.width if ok else 0), "emitted wrong number of bytes")
            return
        else:
            raise ValueError(f"unhandled prefix word {w:08x} at +{pc:x}")
        pc += 4
    raise ValueError("prefix trace did not terminate")


def trace_routine(r, label, lemmas):
    for compact in (False, True):
        for k in range(1, 11 if compact else 2):
            for region in ("past", "short", "fit"):
                t = Trace(k,region,compact)
                prefix_trace(r,t)
                name = f"{label}_{'var' if compact else 'fixed'}_{k}_{region}"
                lemmas.append(t.lemma(name))
    lemmas.extend(width_partition_lemmas())
    return len(r.seen)


def width_partition_lemmas():
    lemmas = []
    classes = []
    for k in range(1,11):
        lo = 0 if k == 1 else 128**(k-1)
        hi = min(W,128**k)
        classes.append(f"({lo} ≤ v ∧ v < {hi})")
        steps = []
        rewrites = []
        value = "v"
        for i in range(k):
            more = i+1<k
            test = f"¬ {value} < 128" if more else f"{value} < 128"
            steps.append(f"  have digit{i} : {test} := by omega")
            rewrites.extend(["groups",f"dif_{'neg' if more else 'pos'} digit{i}"])
            value = f"({value} / 128)"
        lemmas.append(f"theorem class_width_{k} (v : Nat) (_h : {lo} ≤ v ∧ v < {hi}) : "
                      f"groups v = {k} := by\n" + "\n".join(steps) +
                      "\n  rw [" + ", ".join(rewrites) + "]\n")
    lemmas.append(f"theorem widths_total (v : Int) (h : 0 ≤ v ∧ v < {W}) : " +
                  " ∨ ".join(classes) + " := by omega\n")
    return lemmas


def wrapper(r, prefix, dense):
    # Spill only a private copy of the descriptor. X1 cursor and X3 value
    # survive untouched. Fixed=0, Compact=1, Dense=2 in the checked Layout.
    r.fixed(0, [0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0])
    r.fixed(20, [0x7100085f,0x1a9f17e2] if dense else [0x7100005f,0x1a9f07e2])
    r.fixed(28,[0x910003e0])
    require(call(r,32)==prefix, "wrapper calls an unproved writer")
    r.fixed(36,[0xa9417bfd,0x910083ff,0xd65f03c0])
    return len(r.seen)


def check_width(r, simple, text=False):
    """Check right shifts, threshold, loop increment, target, and initial width."""
    if text:
        r.fixed(0x24,[0xb40001e8,0x52800029,0xf102027f,0x540000c3,0xaa1303ea,
                      0xd34efd4b,0xd347fd4a,0x91000529,0xb5ffffab])
        r.fixed(0x60,[0x52800109])
    elif simple:
        r.fixed(0,[0xf102001f,0x54000103,0xaa0003e8,0x52800020,
                   0xd34efd09,0xd347fd08,0x91000400,0xb5ffffa9,0xd65f03c0,0x52800020,0xd65f03c0])
    else:
        r.fixed(0,[0x34000120,0x52800020,0xf102003f,0x540000a3,0xd34efc28,0xd347fc21,
                   0x91000400,0xb5ffffa8,0xd65f03c0,0x52800100,0xd65f03c0])
    return len(r.seen)


def text_write(r,prefix,copy):
    r.fixed(0,[0xd10143ff,0xa9034ff4,0xa9047bfd,0x910103fd,0x3dc00000,0x3d8007e0,
               0x52a00028,0xf8686873,0x2a0203e8])
    check_width(r,False,True)
    # C=0 when size>>>16 != 0, otherwise C iff len >= at.
    r.fixed(0x48,[0xf9400fea,0xd350fe6b,0xf100017f,0xfa410140,0x54000102,0x14000023])
    r.fixed(0x64,[0xf9400fea,0xd350fe6b,0xf100017f,0xfa410140,0x540003a3])
    # SUBS sets C iff room >= width. CCMP on HS sets HI iff size >
    # room-width; fallback NZCV=2 has C=1 and Z=0, so it always fails.
    r.fixed(0x78,[0xcb01014a,0xeb090149,0xfa492262,0x54000328])
    # Stack descriptor (data,len) goes to verified put_prefix; W2 selects
    # layout != Fixed, X1 is at, X3 saved used, X20 saved source address.
    r.fixed(0x88,[0xaa0303f4,0x3dc00000,0x3d800be0,0xf100011f,0x1a9f07e2,0x910083e0,0xaa1303e3])
    require(call(r,0xa4)==prefix, "text calls an unproved prefix provider")
    # On a successful put_prefix x1=at+width. Copy disjoint loans with
    # source (Text*,65535) and length X19. The checked guards exclude carry.
    r.fixed(0xa8,[0xf2401c1f,0x540001e0,0x529fffe8,0xa90023f4,0x910043e0,0x910003e2,0xaa0103f4,0xaa1303e3])
    require(call(r,0xc8)==copy,"text calls an unproved copy routine")
    restore = [0xa9447bfd,0xa9434ff4,0x910143ff,0xd65f03c0]
    r.fixed(0xcc,[0xab130281,0x54000182,0x52800020,*restore,0xd2800000,0xd2800001,*restore])
    require(r.seen==set(range(0,0x100,4)), "uninterpreted text instruction")
    return len(r.seen)


def core_binding(core):
    names = {("payload",n) for n in ("length_size","varint_width","prefix_width","put_prefix",
                                      "write_length","write_count","put_le","fits")} | {("text","write")}
    fns = [f for f in core["fns"] if (f["name"]["module"],f["name"]["name"]) in names]
    types = [t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                             ("Text","Layout","Option") for k in ("Struct","Enum"))]
    require(binding_digest(core, [fns, types]) == "56b5743953d034bedf8e15fe92e3774786c69b9c12a087cb672fe9569a6de13f",
            "Core prefix writers or aggregate types changed")
    return {(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}


def prove(lemmas, out, log=None):
    out = Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    name = "LengthWriteCandidate"
    source = out/(name+".lean")
    source.write_text("import Lean\nset_option maxRecDepth 16000\nset_option maxHeartbeats 6000000\n" +
                      (HERE/"LengthWrite.lean.inc").read_text() + "\n" + "\n".join(lemmas))
    formal = HERE.parent/"lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(out/(name+".olean")),
                    str(source)],cwd=formal,env=env,check=True,stdout=log,stderr=log)
    subprocess.run(["lake","env","leanchecker",name],cwd=formal,env=env,check=True,stdout=log,stderr=log)


def run(image,core,out,benchmark=None):
    ids = core_binding(core)
    entries = image.core_entries(core)
    def routine(module,name):
        return Routine(*entries[ids[module,name]])
    prefix = routine("payload","put_prefix")
    lemmas = []
    result = {"payload::put_prefix":trace_routine(prefix,"library",lemmas)}
    for name,dense in [("write_length",False),("write_count",True)]:
        result["payload::"+name] = wrapper(routine("payload",name),prefix.base,dense)
    for name in ["length_size","prefix_width","varint_width"]:
        result["payload::"+name] = check_width(routine("payload",name),name=="varint_width")
    result["text::write"] = text_write(routine("text","write"),prefix.base,routine("text","copy").base)
    if benchmark is not None:
        caller = Routine(*benchmark.symbol("_makoto_encode_prepared"))
        timed = Routine(*benchmark.symbol("_mk_fn89"))
        require(call(caller,0xf4)==timed.base, "timed prefix producer BL changed")
        # When the functions have identical reachable code, instantiate the
        # same path theorems; relocated cold handlers are unreachable.
        require(all(timed.get(pc)==prefix.get(pc) for pc in list(prefix.seen)), "timed prefix body differs")
        result["benchmark::put_prefix"] = len(timed.seen)
    prove(lemmas,out)
    return result


if __name__=="__main__":
    import text_copy
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--benchmark",type=Path)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    image=Image(args.artifact)
    core=json.loads(args.core.read_bytes())
    with tempfile.TemporaryDirectory(prefix="text-write-dependency-") as work:
        text_copy.run(image,core,Path(work))
    print(run(image,core,args.output,Image(args.benchmark) if args.benchmark else None))
