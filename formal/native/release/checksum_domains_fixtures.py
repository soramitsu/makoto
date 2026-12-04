"""Check private ABI loans at Core call sites in the five closed release frame fixtures."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import frame_closed
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack
from release.checksum_domains import HELPER, Sites, lean


class Caller(Sites, frame_closed.Fixture):
    def call(self, destination):
        name = self.ids.get(destination)
        if name == "crc":
            return super().call(destination)
        inspector = name in {"inspect_header", "inspect_header_bounded"}
        require(inspector or name in {"write_word","write_frame","write_header"}, "unmodeled frame callee")
        registers = (0,) if name == "write_word" else (0,1,4) if name == "write_frame" else (0,1)
        slots = []
        for reg in registers:
            offset = self.get(reg).offset
            require(offset % 8 == 0, "unaligned slice descriptor")
            base, count = self.descriptor(reg)
            # Prove every immutable input byte used as a source slice is defined.
            # Mutable output storage may be overwritten through its exclusive loan.
            writable = not inspector and reg == 0
            if not writable:
                self.bytes(base, count)
            slots += [dict(register=reg, displacement=-offset, length=16, alignment=8, kind="descriptor"),
                      dict(register=reg, displacement=-base, length=count, alignment=1,
                           kind="mutable data" if writable else "immutable data")]
        if inspector:
            slot = self.get(8)
            require(isinstance(slot, Stack) and slot.offset % 8 == 0, "unaligned private Header result")
            slots.append(dict(register=8, displacement=-slot.offset, length=32, alignment=8, kind="indirect return"))
        depth = -self.sp.offset
        for s in slots:
            require(s["length"] <= s["displacement"] <= depth, "private object outside caller frame")
        site = self.current_pc
        super().call(destination)  # checks writable overlap, scalar domains and public prefix constraints
        row = (depth,slots)
        require(self.observed.setdefault(site, row)==row, "inconsistent fixture ABI at repeated call")


def run(imagefile, corefile, out, previous=None):
    im = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    out = out.resolve()
    entries = im.core_entries(core)
    by_addr = {a:f["name"]["module"]+"::"+f["name"]["name"] for i,f in enumerate(core["fns"])
               if i in entries for a,_ in [entries[i]]}
    ids = {a: name.split("::")[1] for a, name in by_addr.items() if name.startswith("frame::")}
    ids[im.address(HELPER)] = "crc"
    content = [
        "import Lean", "set_option linter.unusedVariables false",
        "def wellPlaced (sp depth disp size align : Nat) : Prop :=",
        "  sp-depth ≤ sp-disp ∧ sp-disp+size ≤ sp ∧ sp-disp+size < 2^64 ∧ (sp-disp) % align = 0",
    ]
    results = []
    count = 0
    for i,(start, code) in entries.items():
        fn = core["fns"][i]
        if fn["name"]["module"] != "frame" or not fn["test"]:
            continue
        count += 1
        require(fn["ret"]=="Unit" and not any(fn[k] for k in ("params","requires","effects")),
                "closed Unit fixture required")
        words_ = words(code)
        name = "_mk_fn" + str(i)
        require(im.symbol(name) == (start,code), "fixture entry changed")
        trace = Caller(im,ids)
        trace.observed = {}
        content.append(trace.check(name))
        content.append(f"private def frame{i} : Array Nat := #{list(words_)}")
        pcs = set()
        for j,w in enumerate(words_):
            if w >> 26 not in (5,37):
                continue
            pc = start + 4*j
            dest = pc+4*signed(w%2**26,26)
            if dest not in by_addr or (w>>26==5 and start<=dest<start+len(code)):
                continue
            pcs.add(pc)
            row = dict(caller=by_addr[start],callee=by_addr[dest],pc=pc,target=dest)
            require(w>>26==37 and by_addr[dest].startswith("frame::"), "unexpected fixture transfer")
            off = (dest-pc)//4 % 2**26
            content.append(f"example : frame{i}[{j}]! = 37*2^26+{off} := by decide +kernel")
            if pc in trace.observed:
                depth,slots = trace.observed[pc]
                row.update(status="reached",frame_bytes=depth,private_slots=slots)
                for s in slots:
                    d,n,k = s["displacement"],s["length"],s["alignment"]
                    content += [f"example (sp : Nat) (stack : {depth} < sp ∧ sp < 2^64 ∧ sp%16=0) :",
                                f"    wellPlaced sp {depth} {d} {n} {k} := by unfold wellPlaced; omega"]
            else:
                require((name,j) not in trace.seen, "observed call lacks an ABI-domain proof")
                row.update(status="unreachable",private_slots=[])
            results.append(row)
        require(pcs >= trace.observed.keys(),"logged an unknown call site")
    require(count == (7 if "inspect_header_bounded" in ids.values() else 5), "incomplete fixture qualification")
    lean(out,"ClosedFrameLoans","\n".join(content)+"\n")
    report=dict(image_sha256=sha(im.data),core_sha256=sha(corefile.read_bytes()),sites=results,
                assumptions=["valid private Darwin stack; incoming SP is aligned",
                             "stable process canary", "certified frame and CRC64 callees"])
    if previous is not None:
        require(json.loads(previous.read_bytes()) == report, "fixture call-site replay mismatch")
    write_json(out/"fixture-domains.json",report)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for option in ("image","core","out"):
        p.add_argument("--"+option,required=True,type=Path)
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    print("Verified private frame call domains:",len(run(a.image,a.core,a.out,a.replay)["sites"]))
