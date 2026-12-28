"""Relate all four memoization states of the private formatter to the public ARM64 proof.

For each exhaustive public trace, run the real private entry from the Darwin ABI.
Common branch predicates and postconditions cancel structurally. Lean proves the
remaining predicates equivalent for arbitrary effective UTF-8 results. A ready
record provides its saved Boolean. An unready record calls the certified validator.
"""
from dataclasses import dataclass
from pathlib import Path
import re
import struct

from core_expr import Terms, boolean
from flow import linkage
from core_binding import verify_frame as verify
from literal_io import Literal, Sample, bind
from macho import require
from prepared_frame import lit


@dataclass(frozen=True)
class Cache:
    slot:int
    offset:int=0


class Cached(Literal):
    def __init__(self,image,ids,imports,terms,s,ready):
        super().__init__(image,ids,imports,terms,"format",s)
        self.reg.update({3:Cache(0),4:Cache(1)})
        self.nested_symbols=()
        self.ready=ready
        self.values={}
        self.writes=[]
        for slot,v in enumerate([self.utf1,self.utf2]):
            self.values[Cache(slot)]=lit(ready[slot])
            if ready[slot]: self.values[Cache(slot,1)]=v

    def op(self,a,k,b):
        if isinstance(a,Cache):
            require(k=="+" and b.term.literal is not None,"nonconstant cache offset")
            return Cache(a.slot,a.offset+b.term.literal)
        return super().op(a,k,b)

    def access(self,p,size,value=None):
        if not isinstance(p,Cache): return super().access(p,size,value)
        require(size==1 and p.offset in (0,1),"out-of-bounds cache access")
        if value is None:
            require(p in self.values,"unready cache result read")
            return self.resize(self.resize(self.values[p],8),64)
        self.values[p]=value
        self.writes.append(p)

    def check_updates(self,s):
        fit=s.cap>=6 and s.tag<=s.cap-6 and s.body<=s.cap-6-s.tag
        expected=[]
        for i,(visit,v) in enumerate([(fit,self.utf1),(fit and s.tag_utf,self.utf2)]):
            if visit and not self.ready[i]:
                expected.extend([Cache(i,1),Cache(i)])
                self.eq(self.resize(self.values[Cache(i,1)],8),self.resize(v,8))
                self.eq(self.resize(self.values[Cache(i)],8),self.resize(lit(1),8))
        require(self.writes==expected,"wrong cache write sequence")


def conjoin(terms,items):
    result=boolean(True)
    for x in sorted(items,key=lambda t:(t.name,t.width)):result=terms.both(result,x)
    return result


def mutation_checks(image,ids,imports):
    """Catch reads from unready values, missing readiness and wrong cache slots."""
    symbol=ids["cache"]
    addr,original=image.symbol(symbol)
    words=struct.unpack(f"<{len(original)//4}I",original)
    changes=[(0x39400068,1<<10,Sample(),(0,0)),(0x39000680,1<<10,Sample(),(0,0)),
             (0x39000288,1<<5,Sample(),(0,0)),(0x39400480,1<<10,Sample(body_utf=0),(1,1))]
    for word,mask,s,ready in changes:
        body=bytearray(original)
        at=words.index(word)
        struct.pack_into("<I",body,4*at,word^mask)
        class Changed:
            def symbol(self,n):return (addr,body) if n==symbol else image.symbol(n)
            def address(self,n):return image.address(n)
        try:
            case=Cached(Changed(),ids,imports,Terms(),s,ready)
            case.result(symbol);case.check_updates(s)
        except (ValueError,KeyError,IndexError):continue
        raise ValueError(f"memoized helper mutation survived at {symbol}+{at*4:#x}")
    return len(changes)


def run(image,core,out):
    names,ids=bind(image,core);imports,_=linkage(image)
    terms=Terms();wanted=set();seen=set();shapes=set()
    samples=[Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9),Sample(tag_utf=0),Sample(body_utf=0),
             Sample(tag=0),Sample(body=0),Sample(tag=0,body=0)]
    for s in samples:
        base=Literal(image,ids,imports,terms,"format",s)
        baseline,_,_=base.result(names["format"])
        shapes.add(baseline)
        for bits in range(4):
            case=Cached(image,ids,imports,terms,s,(bits&1,bits>>1))
            case.result(ids["cache"]);case.check_updates(s)
            seen.update(case.seen)
            require([v.term for v in base.domain]==[v.term for v in case.domain],"helper domain mismatch")
            # Conjunction is commutative and idempotent. Matched predicates
            # have the exact same typed SSA expression in the shared arena.
            common=set(case.guards)&set(base.guards)
            old=conjoin(terms,set(base.guards)-common)
            new=conjoin(terms,set(case.guards)-common)
            wanted.add(terms.op(old,"==",new))
            # Public postconditions already cover these terms. Discharge each
            # extra obligation independently under only the canonical-Bool ABI.
            wanted.update(set(case.goals)-set(base.goals))
    require(len(shapes)==9,"public formatter path decomposition changed")
    truth=conjoin(terms,wanted)
    valid=terms.both(terms.op(base.utf1.term,"<=",lit(1).term),terms.op(base.utf2.term,"<=",lit(1).term))
    claim=terms.either(terms.no(valid),truth)
    # Drop dead nested let binders before reflection; every retained expression
    # is exactly the original typed expression in this shared SSA arena.
    live={claim.name}
    kept=[]
    for val,expr in reversed(terms.lines):
        if val.name in live:
            kept.append((val,expr));live.update(re.findall(r"\bv[0-9]+\b",expr))
    terms.lines=kept[::-1]
    theorem=terms.theorem("cacheEquivalent",claim,"bv_decide (config := {binaryProofs := false, trimProofs := false})")
    verify(out,"LiteralCache","cacheEquivalent",theorem)
    return {"symbol":ids["cache"],"reachable_words":len(seen),"cache_states":4,"public_shape_classes":9,
            "mutation_checks":mutation_checks(image,ids,imports),
            "domain":"two disjoint two-byte caches; ready and active cached value canonical Booleans",
            "postcondition":"effective UTF-8 uses a ready value or validates and stores value then ready; "
                            "tag precedes body; capacity failures leave caches untouched"}
