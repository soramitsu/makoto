"""Check the linked Norito and SHA calls to Darwin memory routines on their typed loans."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from arrays import fixed
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release import fields, span_writer_result
from release.checksum_domains import lean
import sha_final
from sha_bytes import OtherLength, Ptr, bits, scalar
from sha_padding import shape
import text_copy
from utf8 import Routine


class Finalizer(sha_final.Final):
    """Capture the destination before the Darwin call invalidates caller-saved registers."""
    def cut(self, addr, code, pc):
        self.pc = addr+4*pc

    def call(self, target):
        if self.imports.get(target) == "_bzero":
            require(isinstance(self.reg[0], Ptr) and self.reg[0].region == "stack", "finalizer zeroing outside stack")
            self.zeros.append((self.pc, -self.sp, self.reg[0].offset-self.sp, scalar(self.reg[1])))
        super().call(target)


def finalizer(image, imports, entry, compressor, width, site):
    depth = 160 if width == 64 else 272
    block = width//2
    amounts = [None] * width
    for tag in range(1 if width == 64 else 4):
        size = 32 if width == 64 else (48,64,28,32)[tag]
        for valid in ([True] if width == 64 else [False,True]):
            for residue in range(width if valid else 1):
                s = Finalizer(image, imports)
                s.width, s.compressor, s.zeros = width, compressor, []
                # The mismatch path cannot read a counter or any output byte. Leave its low
                # counter bits symbolic too; every usize other than the accepted length is modeled.
                counter = sha_final.symbolic("count",8)
                if valid:
                    lo = (width-1).bit_length()
                    counter = sha_final.bytes_le(bits(residue,lo)+tuple(("countHigh",i) for i in range(lo,64)),8)
                ctx = sha_final.symbolic("stateBlock",width+block) + counter
                if width == 128:
                    ctx = sha_final.bytes_le(tag,4)+sha_final.symbolic("pad",4)+ctx+sha_final.symbolic("high",8)
                s.reg[0] = s.region("ctx",ctx)
                dest = s.region("out",sha_final.symbolic("out",size) if valid else [],mutable=True)
                if width == 64:
                    s.reg[8] = dest
                else:
                    s.reg[1] = s.region("desc",sha_final.bytes_le(dest,8)+sha_final.bytes_le(size if valid else OtherLength(size),8))
                s.run(*entry)
                expect = [(site,depth,block+residue+1,width-1-residue)] if valid and residue+1 < width else []
                require(s.zeros == expect, "incorrect SHA padding bzero span")
                if expect:
                    amounts[residue] = tuple(s.zeros[0][2:])
    expected = [(block+i+1,width-1-i) for i in range(width-1)]+[None]
    require(amounts == expected, "incomplete finalizer residue partition")
    return depth, block, amounts


def clear_tail(r,width,site):
    r.fixed(0,[0xf100003f+(width-1)*1024,0x54000128,0xa9bf7bfd,0x910003fd,
               0x52800008+width*32,0xcb010108,0x8b010000,0xaa0803e1])
    require(site==32 and len(r.words)==12, "inexact clear-tail body")
    fixed(r,36,"a8c17bfd 52800000 d65f03c0")


def bulk_path(r, text, positive, site, *, predicates=False):
    """Lift the admitted prefix-end block, retaining branch conditions and actual C arguments."""
    pc = 0x150 if text else 0x13c
    x = {1:"src",2:"n",10:"outLen",11:"out"} if not text else {3:"src",8:"outLen",9:"out"}
    x.update({19:"n",20:"atByte"})
    decls, goals, seen = [], [], set()
    def let(value):
        sym = f"b{len(decls)}"
        decls.append(f"  let {sym} : Nat := {value}")
        return sym
    carry = zero = None
    while pc not in seen:
        seen.add(pc)
        w = r.get(pc)
        d,n,m = w&31,w>>5&31,w>>16&31
        advance = pc+4
        if w & 0xffe0fc00 in (0x8b000000,0xcb000000,0xeb000000):
            a,b = x[n],x[m]
            if w >> 29 & 1:
                carry,zero = f"({b} ≤ {a})",f"({a} = {b})"
            if d != 31:
                x[d] = let(f"{'wsub' if w>>30&1 else 'wadd'} {a} {b}")
        elif w & 0xffe00c00 == 0x9a800000:
            test = text_copy.condition((w>>12)&15,carry,zero)
            x[d] = let(f"if {test} then {x[n]} else {x[m]}")
        elif w & 0xff000010 == 0x54000000 or w & 0xff000000 == 0xb4000000:
            if w & 0xff000000 == 0xb4000000:
                test,take = f"({x[d]} = 0)",not positive
            else:
                cc = w&15
                test = f"(¬ {carry})" if cc == 3 else text_copy.condition(cc,carry,zero)
                take = cc == 2
            goals.append(test if take else f"(¬ {test})")
            if take:
                advance = pc+4*signed((w>>5)&0x7ffff,19)
        elif w & 0xffe0ffe0 == 0xaa0003e0:
            x[d]=x[m]
        elif w>>26 == 37:
            require(positive and pc == site, "bulk path reached an unexpected import")
            goals.extend([f"{x[0]} = out+atByte",f"{x[1]} = src",f"{x[2]} = n",
                          f"{x[0]}+{x[2]} ≤ out+outLen",f"{x[1]}+{x[2]} ≤ src+srcLen",
                          f"({x[1]}+{x[2]} ≤ {x[0]} ∨ {x[0]}+{x[2]} ≤ {x[1]})"])
            break
        elif w == 0x52800020:
            # Shared return block starts with ADD X1,X20,X19. Only the empty path exits the trace here.
            require(not positive and r.get(pc-4)==0x8b130281, "bulk path skipped a nonempty copy")
            break
        else:
            raise ValueError(f"unhandled bulk dispatch instruction {w:#x} at +{pc:x}")
        pc = advance
    else:
        raise ValueError("cycle in bulk dispatch")
    if predicates:
        return decls,goals
    return text_copy.theorem(f"bulk_{int(text)}_{int(positive)}",decls,goals,positive)


NAMES = {"sha2::finalize", "sha2::clear_tail", "sha512::finalize", "sha512::clear_tail",
         "payload::finish_field","payload::copy_bytes","payload::put_span","text::write"}


def check(image, core, out):
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    entries = image.core_entries(core)
    ids = {f["name"]["module"]+"::"+f["name"]["name"]:i for i,f in enumerate(core["fns"])}
    imports,_ = linkage(image)
    fields.bind(core)
    span_writer_result.bind_prefix(core)
    span_writer_result.check_bulk(image, core, out/"bulk-prefix")
    rows = []
    src = [Path(__file__).with_name("memory_domains.lean.inc").read_text()]
    for caller in sorted(NAMES):
        entry = entries[ids[caller]]
        r = Routine(*entry)
        targets = {}
        for j,w in enumerate(r.words):
            if w>>26 not in (5,37):
                continue
            target = r.base+4*(j+signed(w&0x3ffffff,26))
            if imports.get(target) in {"_memcpy","_memmove","_bzero"}:
                callee=imports[target]
                require(w>>26==37 and callee not in targets,"ambiguous memory import")
                targets[callee] = (4*j,target)
        zeroing = caller.startswith("sha")
        require(set(targets)==({"_bzero"} if zeroing else {"_memmove","_memcpy"}), "changed memory imports in "+caller)
        stem = caller.replace("::","_")
        if zeroing:
            width = 64 if caller.startswith("sha2") else 128
            site = targets["_bzero"][0]
            if caller.endswith("clear_tail"):
                fn = core["fns"][ids[caller]]
                require(shape(fn) == width, "changed padding source shape")
                clear_tail(r,width,site)
                src.append(f"example (base start : Nat) (mem : base+{width} < W) (test : start ≤ {width-1}) : "
                           f"base+start+({width}-start) = base+{width} ∧ base+{width} < W := by omega")
                domain=f"mutable block of {width} bytes, start below {width}"
            else:
                compressor = entries[ids[caller.split('::')[0]+'::compress']][0]
                depth,block,amounts=finalizer(image,imports,entry,compressor,width,r.base+site)
                observed = ["none" if pair is None else f"some ({pair[0]}, {pair[1]})" for pair in amounts]
                src.append(f"private def offsets_{stem} : List (Option (Nat × Nat)) := [{', '.join(observed)}]")
                src.append(f"example : offsets_{stem} = (List.range {width}).map "
                           f"(fun i => if i+1 < {width} then some ({block}+i+1,{width}-1-i) else none) "
                           ":= by decide +kernel")
                src.append(f"example (sp used : Nat) (frame : {depth} ≤ sp ∧ sp < W ∧ sp%16=0) "
                           f"(taken : used%{width}+1 < {width}) : sp-{depth}+{block}+used%{width}+1+"
                           f"({width}-1-used%{width}) ≤ sp ∧ sp < W := by omega")
                domain=f"private {depth}-byte frame, padding block at {block}, every typed tag and counter residue"
            reached = {"_bzero"}
        elif caller.endswith("finish_field"):
            lemmas=fields.lift(r,imports)
            fields.prove_prefix(lemmas,out/"field-overlap")
            require(targets["_memmove"][0] in r.seen and targets["_memcpy"][0] not in r.seen,
                    "incorrect field import classification")
            reached = {"_memmove"}
            domain="one writable payload, verified right-shift within capacity with 0 < shift < child length"
        elif caller.endswith("copy_bytes"):
            name="full-slice"
            (out/name).mkdir(exist_ok=True)
            text_copy.run(image,core,out/name,full_source=True)
            reached=set()
            for positive in (False,True):
                _,_,seen,_ = text_copy.trace(r.words,r.base,imports,positive,True)
                reached.update(sym for sym,(pc,_) in targets.items() if pc//4 in seen)
            require(reached=={"_memcpy"}, "incorrect full-slice copy classification")
            domain="bounded output cursor and full source slice, disjoint transferred spans"
        else:
            text = caller.startswith("text")
            # The prefix interpreter verifies incoming source, capacity, base and prefix-end.
            # Its single-register definitions preserve X19; the only Rd=19 in this region
            # is a byte store in the fixed Text path, which reads W19.
            require(all((w&31)!=19 or w==0x39000153 for w in r.words[0x90//4:(0x150 if text else 0x13c)//4]),
                    "prefix clobbered copy count")
            for positive in (False,True):
                src.append(bulk_path(r,text,positive,targets["_memcpy"][0]))
            reached = {"_memcpy"}
            domain="prefix capacity, disjoint writable output and readable "+("65544-byte Text object with used ≤ 65535" if text else "byte slice")
        for callee,(pc,target) in targets.items():
            w=r.words[pc//4]
            src.append(f"example : ({w} : Nat) = 37*2^26+{(target-r.base-pc)//4%2**26} := by decide +kernel")
            rows.append(dict(caller=caller,callee=callee,pc=r.base+pc,target=target,
                             status="reached" if callee in reached else "unreachable",domain=domain))
    lean(out.resolve(),"MemoryDomains","\n".join(src)+"\n")
    return sorted(rows,key=lambda r:r["pc"])


def run(imagefile,corefile,out,previous=None):
    image=Image(imagefile)
    raw=corefile.read_bytes()
    sites=check(image,json.loads(raw),out)
    modules = ("MemoryDomains.lean","field-overlap/LengthWriteCandidate.lean",
               "bulk-prefix/LengthWriteCandidate.lean","full-slice/CopyCandidate.lean")
    proof_sources={name:sha((out/name).read_bytes()) for name in modules}
    report=dict(image_sha256=sha(image.data),core_sha256=sha(raw),sites=sites,proof_sources=proof_sources,
                assumptions=["valid typed Makoto ABI, initialized nonwrapping incoming loans and disjoint private stack",
                             "Darwin libc read, write and preservation semantics"])
    if previous is not None:
        require(report==json.loads(previous.read_bytes()),"stale Darwin memory-domain report")
        require(all(sha((previous.parent/name).read_bytes())==digest for name,digest in proof_sources.items()),
                "changed recorded Darwin memory-domain proof")
    write_json(out/"memory-domains.json",report)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out"):
        p.add_argument("--"+k,required=True,type=Path)
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    print("Verified memory import domains:",len(run(a.image,a.core,a.out,a.replay)["sites"]))
