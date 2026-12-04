"""Verify the parser, cache and checksum caller domains in the released literal codec."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import Terms, boolean
from flow import linkage, signed, words
from frame_kernel import audit_module
from literal_cache import Cached, conjoin
from literal_io import Literal, Sample, bind
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack, lit
from release.checksum_domains import Sites, lean


class Observer(Sites):
    def call(self, dest):
        if self.imports.get(dest) == "_memcpy":
            dst, src, count = (self.reg[i] for i in range(3))
            first = src.sample == self.tag.sample
            base, size, offset = (self.tag,self.t,lit(0)) if first else (self.body,self.b,self.start)
            self.eq(src,base)
            self.eq(count,size)
            self.eq(dst,self.op(self.out,"+",offset))
            for condition in (self.op(offset,"<=",self.cap), self.op(count,"<=",self.op(self.cap,"-",offset))):
                self.goals.append(condition.term)
            self.external[self.current_pc] = dest
            return super().call(dest)
        if dest not in (self.ids["crc"],self.ids["utf"]):
            return super().call(dest)
        slot = self.reg[0]
        if isinstance(slot, Stack):
            require(self.sp.offset <= slot.offset <= -16 and slot.offset % 8 == 0,
                    "invalid literal slice descriptor at native call")
            offset = slot.offset - self.sp.offset
        else:
            self.eq(slot, self.od)
            offset = None
        super().call(dest)
        record = dest, -self.sp.offset, offset
        require(self.sites.setdefault(self.current_pc, record) == record, "ambiguous literal ABI")


class Parser(Observer, Literal):
    pass


class Formatter(Observer, Cached):
    pass


def loan_proof(image, core, out, mode, mask, sites, external, previous):
    names, ids = bind(image,core)
    imports, _ = linkage(image)
    t = Terms()
    caller = "literal::parse" if mode == "parse" else ids["cache"]
    if mode == "parse":
        samples = [Sample(),Sample(cap=4),Sample(cap=7),Sample(colon=0),Sample(sharp=0)]
        for n in (0,2):
            samples.extend(Sample(tag=n,mismatch=i) for i in (-1,0,1,2,3))
            samples.extend((Sample(tag=n,tag_match=0), Sample(tag=n,tag_utf=0)))
    else:
        samples = [Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9),Sample(tag_utf=0),Sample(body_utf=0),
                   Sample(tag=0),Sample(body=0),Sample(tag=0,body=0)]
    all_good, covered = boolean(True), boolean(False)
    for sample in samples:
        if mode == "parse":
            state = Parser(image,ids,imports,t,"parse",sample)
        else:
            state = Formatter(image,ids,imports,t,sample,(mask & 1,mask >> 1))
        state.sites, state.external = sites, external
        state.trace(names["parse"] if mode == "parse" else caller)
        selected = conjoin(t,state.guards)
        domain = conjoin(t,[x.term for x in state.domain])
        # Include each symbolic address equality and summary precondition met
        # before RET, including the disjoint-copy branch and tag scan guards.
        covered = t.either(covered, selected)
        all_good = t.both(all_good,t.either(t.no(selected),conjoin(t,state.goals)))
    claim = t.either(t.no(domain), t.both(covered, all_good))
    tactic = "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})"
    audit_module(out,"SliceDistance")
    proof = ("import audit.Norito.SliceDistance\nimport Lean\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n"
             "set_option maxHeartbeats 4000000\nset_option linter.unusedVariables false\n"
             + t.theorem("loans",claim,tactic) + (HERE.parent/"core_axioms.lean.inc").read_text()
             + "\nrun_cmd checkCoreAxioms `loans true\n")
    lean(out,"LiteralLoans",proof,sat=True,previous=previous)


def run(image, core, out, previous=None):
    out = out.resolve()
    previous = previous.resolve() if previous else None
    out.mkdir(parents=True,exist_ok=True)
    names, ids = bind(image,core)
    functions = {core["fns"][i]["name"]["name"]: (pc, words(raw))
                 for i,(pc,raw) in image.core_entries(core).items() if core["fns"][i]["name"]["module"]=="literal"}
    crc_pc, crc_words = functions["checksum"]
    fmt_pc, fmt_words = functions["format"]
    cache = image.address(ids["cache"])
    # The wrapper copies the actual slice length into the CRC prefix-count
    # register. format zeroes the two private (ready,value) pairs before BL.
    expected = [0xd10083ff,0xa9017bfd,0x910043fd,0xb81fc3bf,0xd1000ba3,0xd10013a4]
    require(len(crc_words)==2 and crc_words[0]==0xf9400401 and crc_words[1]>>26==5,
            "checksum does not forward its actual length")
    require(len(fmt_words)==10 and fmt_words[:6]==expected and fmt_words[6]>>26==37,
            "formatter private cache initialization changed")
    def target(pc,word):
        return pc+4*signed(word%2**26,26)
    require(target(crc_pc+4,crc_words[1])==ids["crc"] and target(fmt_pc+24,fmt_words[6])==cache,
            "literal wrapper branches to wrong routine")
    source = f"""import Lean
def bits (w index count : Nat) := (w >>> index) % (2^count)
def imm12 (w : Nat) := bits w 10 12
def imm9 (w : Nat) : Int := let v := bits w 12 9; if v<256 then (v:Int) else (v:Int)-512
def privateFrame := imm12 {fmt_words[0]}
def fp : Int := -(privateFrame : Int) + imm12 {fmt_words[2]}
def zeroBegin : Int := fp + imm9 {fmt_words[3]}
def pairA : Int := fp - imm12 {fmt_words[4]}
def pairB : Int := fp - imm12 {fmt_words[5]}
theorem freshPairs (top : Int) (valid : 32 ≤ top ∧ top < 2^64 ∧ top % 16 = 0) :
    top-privateFrame ≤ top+pairB ∧ top+pairB+2 = top+pairA ∧ top+pairA+2 ≤ top ∧
    pairB = zeroBegin ∧ pairA+2 = zeroBegin+4 ∧ 0 ≤ top+pairB ∧ top+pairA+2 < 2^64 := by
  simp [privateFrame, fp, imm9, imm12, bits, pairA, pairB, zeroBegin]; omega
theorem prefixDomain (desc : Nat → BitVec 64) :
    desc (8*bits {crc_words[0]} 10 12) ≤ desc 8 := by change desc 8 ≤ desc 8; exact BitVec.le_refl _
"""
    lean(out/"wrappers","LiteralWrappers",source)
    result = [{"pc":crc_pc+4,"target":ids["crc"],"caller":"literal::checksum","callee":"literal::prefix_crc"},
              {"pc":fmt_pc+24,"target":cache,"caller":"literal::format","callee":ids["cache"]}]
    external = {}
    for mode,masks in (("parse",[0]),("cache",range(4))):
        sites = {}
        for mask in masks:
            key = mode+str(mask)
            loan_proof(image, core, out/key, mode, mask, sites, external, previous/key if previous else None)
        for pc,(dest,depth,offset) in sites.items():
            result.append({"pc":pc,"target":dest,"caller":"literal::parse" if mode=="parse" else ids["cache"],
                           "callee":"simdutf8::valid_utf8" if dest==ids["utf"] else "literal::prefix_crc",
                           "frame_bytes":depth,"private_descriptor_offset":offset})
    imports, _ = linkage(image)
    memory = []
    _, body = image.symbol(ids["cache"])
    for idx, word in enumerate(words(body)):
        pc = cache + idx*4
        dest = target(pc,word)
        if word >> 26 == 37 and imports.get(dest) in {"_memcpy","_memmove"}:
            reached = pc in external
            require((reached and external[pc] == dest and imports[dest] == "_memcpy") or
                    (not reached and imports[dest] == "_memmove"), "unclassified literal memory import")
            memory.append(dict(pc=pc,target=dest,callee=imports[dest],caller=ids["cache"],
                               outcome="domain proved" if reached else "unreachable on helper domain"))
    require(len(memory) == 4, "missing literal copy call")
    require(len(result)==len({r["pc"] for r in result})==7,"incomplete literal call coverage")
    report = {"image_sha256":sha(image.data),"sites":result,"memory_imports":memory,
              "assumptions":["valid incoming loans","two canonical and disjoint private cache records at helper entry"]}
    write_json(out/"domains.json",report)
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        cli.add_argument(key,type=Path)
    cli.add_argument("--replay",type=Path)
    args=cli.parse_args()
    run(Image(args.image),json.loads(args.core.read_bytes()),args.out,args.replay)
