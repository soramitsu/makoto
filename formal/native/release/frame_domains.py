"""Discharge native caller domains at header and word transfers in the public release frame API."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import frame_read
import frame_write
import header_write
from core_expr import Terms, boolean
from flow import linkage, signed, words
from frame_kernel import audit_module
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack, lit
from release.checksum_domains import Sites, cases, lean
from release.streaming_header import Bounded, binding as bounded_binding, bounded_cases


class Handoffs(Sites):
    def call(self, dest):
        if self.externals.get(dest) == "_bzero":
            require(isinstance(self,Header), "unexpected public frame zero fill")
            offset = lit(40)
            self.eq(self.reg[0], self.op(self.out,"+",offset))
            self.eq(self.reg[1], self.op(self.start,"-",offset))
            for cond in (self.op(offset,"<=",self.start), self.op(self.start,"<=",self.cap)):
                self.goals.append(cond.term)
            self.memory[self.current_pc] = dest
        name = self.names.get(dest)
        if name in {"write_header", "write_word", "inspect_header", "inspect_header_bounded", "read_word"}:
            regs = [0] if name in {"write_word", "read_word"} else [0, 1]
            slots = []
            for r in regs:
                ptr = self.reg[r]
                if isinstance(ptr, Stack):
                    slots.append((ptr.offset, 16))
                else:
                    # The caller may forward its original immutable descriptor.
                    require(isinstance(self, frame_read.Reader), "untracked external descriptor")
                    self.eq(ptr, self.schema_desc if r == 1 else self.in_desc)
            if name in {"inspect_header", "inspect_header_bounded"}:
                result = self.reg[8]
                require(isinstance(result, Stack), "header result not in the private frame")
                slots.append((result.offset, 32))
            for offset, size in slots:
                require(self.sp.offset <= offset and offset + size <= 0 and offset % 8 == 0,
                        "unaligned or incomplete private descriptor")
            for index, (off, size) in enumerate(slots):
                require(all(off+size <= other or other+n <= off for other,n in slots[index+1:]),
                        "overlapping private ABI records")
            if name in {"write_word", "read_word"}:
                at = self.reg[1]
                self.goals.extend((self.op(at, "<=", self.cap).term,
                                   self.op(lit(8), "<=", self.op(self.cap, "-", at)).term))
            expected = name, -self.sp.offset, tuple(slots)
            require(self.sites.setdefault(self.current_pc, expected) == expected, "ambiguous frame at call")
        super().call(dest)


class Header(Handoffs, header_write.Header):
    pass


class Reader(Handoffs, frame_read.Reader):
    pass


class BoundedReader(Handoffs, Bounded):
    pass


class Writer(Handoffs, frame_write.PathProof):
    pass


def inspection_cases():
    s = frame_read.Sample
    return [s(), s(cap=0), s(schema_len=8), s(size=100000000),
            *(s(bad=i) for i in (0,1,2,3,4,22)), *(s(mismatch=i) for i in range(16)),
            *(s(minor=m, flags=f) for m,f in [(0,1),(0,2),(1,0),(1,2),(2,0)])]


def run(image, core, out, previous=None):
    out = out.resolve()
    previous = previous.resolve() if previous else None
    out.mkdir(parents=True, exist_ok=True)
    public = {}
    imports, _ = linkage(image)
    for i, (pc, _) in image.core_entries(core).items():
        name = core["fns"][i]["name"]
        if name["module"] == "frame":
            public[pc] = name["name"]
    rows = []
    import_rows = []
    inspection = "inspect_header"
    bounded = "inspect_header_bounded" in public.values()
    if bounded:
        inspection = "inspect_header_bounded"
        entries, _ = bounded_binding(image, core)
        _, wrapper_pc, wrapper = entries["inspect_header"]
        _, target_pc, _ = entries[inspection]
        forwarded = out/"default-header"
        lean(forwarded, "Flow", (HERE.parent/"Flow.lean").read_text())
        lean(forwarded, "ForwardedHeader",
             "import Flow\nopen Norito.Native.Flow\nnamespace ForwardedHeader\n"
             + (HERE/"streaming_header.lean.inc").read_text()
             + f"\ntheorem defaultLoans : defaultTarget {wrapper_pc} #{words(wrapper)} = "
               f"some ({target_pc},67108864) := by decide +kernel\nend ForwardedHeader\n")
        rows.append(dict(pc=wrapper_pc+4, target=target_pc, caller="frame::inspect_header",
                         callee="frame::"+inspection, frame_bytes=0, private_records=[], outcome="domain proved",
                         forwarded_registers=[0,1,8], maximum=67108864))
    for name in ("write_header",inspection,"seal_frame","open_frame","write_frame"):
        sites, memory, path_words = {}, {}, set()
        folder = out / name
        imports_lean = "import Lean\nimport Std.Tactic.BVDecide\n"
        modules = []
        if name == "write_header":
            seen = set()
            symbol, callee = header_write.bind(image,core)
            for padded in (False,True):
                state = Header(image,callee,imports,padded)
                state.sites, state.names, state.memory, state.externals = sites, public, memory, imports
                modules.append(("padded" if padded else "plain", state.claim(symbol), "header"))
                seen.update(state.seen)
            path_words.update(seen)
            start, body = image.symbol(symbol)
            for idx, word in enumerate(words(body)):
                pc = start + idx*4
                if word >> 26 == 37 and pc + 4*signed(word % 2**26,26) == callee and pc not in sites:
                    require((symbol,idx) not in seen, "header word call was reached without its contract")
                    # Both complete header traces prove each taken guard for every
                    # admitted input (start=40 and start>40 partition that domain).
                    rows.append(dict(pc=pc, target=callee, caller="frame::write_header",
                                     callee="frame::write_word", outcome="unreachable on header domain"))
        else:
            reader = name in {"open_frame", inspection}
            symbols, ids = (frame_read if reader else frame_write).bind(image, core)
            cover, claims = boolean(False), boolean(True)
            terms = Terms()
            if name == "inspect_header_bounded":
                states = (BoundedReader(image, ids, terms, sample, maximum) for sample,maximum in bounded_cases())
            else:
                samples = inspection_cases() if name == "inspect_header" else cases(name)
                states = ((Reader if reader else Writer)(image, ids, terms, name, sample) for sample in samples)
            for state in states:
                state.sites, state.names, state.memory, state.externals = sites, public, memory, imports
                if reader:
                    selected, holds, domain = state.result(symbols[name])
                else:
                    selected, holds = state.result(symbols[name])
                    domain = state.conjunction(item.term for item in state.domain)
                path_words.update(state.seen)
                cover = terms.either(cover, selected)
                claims = terms.both(claims, terms.either(terms.no(selected), holds))
            prop = terms.either(terms.no(domain), terms.both(cover, claims))
            tactic = "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})"
            modules.append(("calls", terms.theorem("calls", prop, tactic), "calls"))
        for group, statement, ident in modules:
            chunk = folder / group
            if name == "write_frame":
                audit_module(chunk, "SliceDistance")
                imports_lean += "import audit.Norito.SliceDistance\n"
            if name == "open_frame":
                audit_module(chunk, "FramePadding")
            audit = (HERE.parent / "core_axioms.lean.inc").read_text()
            source = (imports_lean + "set_option maxRecDepth 65536\nset_option linter.unusedVariables false\n"
                      + "set_option maxHeartbeats 4000000\n" + statement + audit
                      + f"\nrun_cmd checkCoreAxioms `{ident} true\n")
            lean(chunk, "FrameCalls", source, sat=True, previous=previous/name/group if previous else None)
        start, = (addr for addr, fn in public.items() if fn == name)
        symbol, body = image.function(start)
        for idx, word in enumerate(words(body)):
            pc = start + 4*idx
            target = pc + 4*signed(word % 2**26,26)
            if word >> 26 == 37 and imports.get(target) in {"_bzero","_memmove","_memcpy"}:
                executed = pc in memory
                require(executed == ((symbol,idx) in path_words), "unqualified Darwin call")
                import_rows.append(dict(pc=pc,target=target,callee=imports[target],caller="frame::"+name,
                                        outcome="domain proved" if executed else "unreachable on frame domain"))
        for pc, (callee, depth, slots) in sorted(sites.items()):
            target, = (p for p,n in public.items() if n == callee)
            rows.append(dict(pc=pc, target=target, caller="frame::"+name, callee="frame::"+callee,
                             frame_bytes=depth, private_records=slots, outcome="domain proved"))
    require(len(rows) == len({r["pc"] for r in rows}) == (10 if bounded else 9),
            "incomplete public frame domain coverage")
    mutations = header_write.mutations(image, core)
    result = {"mutation_controls": mutations, "image_sha256": sha(image.data), "domain": "valid disjoint caller loans and private Darwin stack",
              "sites": rows, "memory_imports": import_rows}
    write_json(out/"domains.json",result)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("image", "core", "out"):
        cli.add_argument(arg,type=Path)
    cli.add_argument("--replay",type=Path)
    args=cli.parse_args()
    run(Image(args.image), json.loads(args.core.read_bytes()), args.out, args.replay)
