"""Prove call domains for the release SHA finalizers, digests and schema fixtures."""
import argparse
from copy import copy
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.compose_sha import common_module
from sha_bytes import OtherLength, Ptr, plus, scalar
from sha_digest import Digest
from sha_test_entries import Test

TARGETS = {"sha2::finalize", "sha2::digest", "sha2::digest224",
           "sha512::finalize", "sha512::digest", "sha256::schema_hash"}
OUTPUT_WIDTHS = (48, 64, 28, 32)


@dataclass(frozen=True)
class Loan:
    role: str
    region: str
    offset: int
    size: int | str
    align: int
    mutable: bool


class Observe:
    def cut(self, addr, code, index):
        self.pc = addr + index*4
        return super().cut(addr, code, index)

    def call(self, target):
        name = self.names.get(target)
        if name in TARGETS:
            expected, owner = self.incoming[self.pc]
            require(target == expected and owner == self.caller, "unbound SHA call")
            self.observed.append(capture(self, name))
        return super().call(target)


class Fixture(Observe, Test):
    pass


class Production(Observe, Digest):
    pass


def capture(machine, name):
    loans = []
    wide = name.startswith("sha512::")

    def span(role, pointer, size, align=1, mutable=False):
        require(isinstance(pointer, Ptr) and pointer.region in ("stack", "out"),
                "unmodeled SHA call loan")
        region, offset = pointer.region, pointer.offset
        loans.append(Loan(role, region, offset, size, align, mutable))

    def slice_arg(role, descriptor, mutable=False):
        span(role+" descriptor", descriptor, 16, 8, mutable)
        pointer = machine.io(descriptor, 8)
        length = machine.io(plus(descriptor, 8), 8)
        if isinstance(length, OtherLength):
            require(isinstance(machine, Production) and length == machine.cap
                    and pointer == machine.destination and mutable, "unrelated symbolic output capacity")
            size = "cap"
        else:
            size = scalar(length)
        span(role, pointer, size, mutable=mutable)
        return size

    tag = None
    cap = None
    if name.endswith("::finalize"):
        ctx = machine.reg[0]
        span("context", ctx, 216 if wide else 104, 8)
        if wide:
            tag = scalar(machine.io(ctx, 4))
            cap = slice_arg("output", machine.reg[1], True)
        else:
            span("output", machine.reg[8], 32, mutable=True)
    else:
        slice_arg("input", machine.reg[1 if wide else 0])
        if wide:
            tag = scalar(machine.reg[0])
            cap = slice_arg("output", machine.reg[2], True)
        elif name != "sha256::schema_hash":
            span("output", machine.reg[8], 28 if name == "sha2::digest224" else 32, mutable=True)
    if wide:
        require(tag in range(4), "invalid SHA tag")
    external = [x for x in loans if x.region == "out"]
    if external:
        require(isinstance(machine, Production) and len(external) == 1
                and external[0].mutable and external[0].offset == 0 and
                external[0].size == ("cap" if wide and not machine.good else len(machine.original)),
                "private callee changed the caller's output loan")
    return (machine.pc, machine.sp, name, tag, cap, tuple(loans))


def source_domains(core):
    byte, u32, u64 = ({"Int": i} for i in ("U8","U32","U64"))
    arr = lambda typ, count: {"Array":[typ,count]}
    ids = {}
    types = {}
    for i, ty in enumerate(core["types"]):
        kind, value = next(iter(ty.items()))
        name = "::".join(value["name"][k] for k in ("module","name"))
        ids[name] = {kind: i}
        types[name] = value
    small = ids["sha2::Sha256"]
    big = ids["sha512::Hasher"]
    enum = ids["sha512::Algorithm"]
    require(types["sha512::Algorithm"]["variants"] == ["Sha384","Sha512","Sha512_224","Sha512_256"],
            "changed algorithm tag representation")
    for key, expected in [
        ("sha2::Sha256", [arr(u32,8),arr(byte,64),u64]),
        ("sha512::Hasher", [enum,arr(u64,8),arr(byte,128),u64,u64]),
    ]:
        require([f["ty"] for f in types[key]["fields"]] == expected, "changed SHA context layout")
    read = ("Ref", {"Slice": byte})
    write = ("RefMut", {"Slice": byte})
    expected = {
        "sha2::finalize": ([("Ref",small)],arr(byte,32)),
        "sha2::digest": ([read],arr(byte,32)),
        "sha2::digest224": ([read],arr(byte,28)),
        "sha256::schema_hash": ([read],arr(byte,16)),
        "sha512::digest": ([("Value",enum),read,write],"Bool"),
        "sha512::finalize": ([("Ref",big),write],"Bool"),
    }
    for f in core["fns"]:
        key="::".join(f["name"][k] for k in ("module","name"))
        if key in expected:
            actual = [(p["mode"], f["locals"][p["local"]]["ty"]) for p in f["params"]]
            require(not f["requires"] and not f["effects"] and (actual,f["ret"]) == expected[key],
                    "changed SHA call signature")


def rows(image, core):
    source_domains(core)
    imports, _ = linkage(image)
    entries = image.core_entries(core)
    names = {addr: "::".join(core["fns"][i]["name"][k] for k in ("module","name"))
             for i,(addr,_) in entries.items()}
    by_name = {name: addr for addr,name in names.items()}
    incoming = {}
    for addr in image.starts:
        code = words(image._function_bytes(addr))
        for i, w in enumerate(code):
            if w & 0x7c000000 != 0x14000000:
                continue
            target = addr + 4*(i + signed(w % 2**26,26))
            if names.get(target) in TARGETS and (w >> 31 or not addr <= target < addr+4*len(code)):
                require(w >> 31, "uncertified tail into SHA finalizer or digest")
                incoming[addr+4*i] = target,names[addr]

    records = []
    def execute(machine, name, addr, data):
        machine.caller, machine.names = name, names
        machine.incoming, machine.observed = incoming, records
        machine.run(addr,data)

    for i,(addr,data) in entries.items():
        name = names[addr]
        if name not in {caller for _,caller in incoming.values()}:
            continue
        f = core["fns"][i]
        if f["test"]:
            require(not f["params"] and f["ret"] == "Unit" and not f["effects"] and not f["requires"],
                    "uncertified SHA fixture inputs")
            machine = Fixture(image,imports,names)
            execute(machine,name,addr,data)
            require(machine.reg[0] == 0, "fixture did not return Unit")
        else:
            require(name in TARGETS, "missing production caller proof")
            wide = name == "sha512::digest"
            base = "sha512" if wide else "sha2"
            for tag in range(4 if wide else 1):
                for empty in (False,True):
                    for good in (False,True) if wide else (True,):
                        for above in (False,True) if name == "sha2::digest224" else (False,):
                            machine = Production(image,imports)
                            machine.init_case(core,f,tag,empty,good)
                            machine.out_above = above
                            machine.compressor = by_name[base+"::compress"]
                            machine.finalizer = by_name[base+"::finalize"]
                            if not good:
                                machine.regions["out"] = 0
                            execute(machine,name,addr,data)
                            require(machine.loop and machine.finished, "missing live production path")
    require({r[0] for r in records} == incoming.keys() and len(incoming) == 26,
            "not every SHA finalizer/digest call executed")
    return list(dict.fromkeys(records)), incoming, names


def lean_goal(record, case, *, proposition_only=False):
    pc, low, _, tag, _, loans = record
    spans = []
    checks = []
    outside = next((l for l in loans if l.region == "out"), None)
    params = "(top : Int)"
    hypotheses = [f"(stack : 0 ≤ top+({low}) ∧ top < 2^64 ∧ top%16 = 0)"]
    if outside:
        params += " (out : Int)"
        if outside.size == "cap":
            params += " (cap : Int)"
            hypotheses.append("(legal : 0 ≤ cap ∧ cap ≤ 65535)")
        hypotheses.append(f"(output : 0 ≤ out ∧ out < 2^64 ∧ out+{outside.size} ≤ 2^64 ∧ "
                          f"(out+{outside.size} ≤ top+({low}) ∨ top ≤ out))")
    if tag is not None:
        checks.append(f"({tag} : Nat) < 4")
    for loan in loans:
        base = "top" if loan.region == "stack" else "out"
        address = f"({base}+({loan.offset}))"
        sz = str(loan.size)
        checks.extend([f"0 ≤ {address}", f"{address}+{sz} ≤ 2^64", f"{address}%{loan.align} = 0",
                       f"0 ≤ ({sz} : Int)", f"({sz} : Int) ≤ 65535"])
        if loan.region == "stack":
            checks.extend([f"top+({low}) ≤ {address}", f"{address}+{sz} ≤ top"])
        else:
            checks.extend([f"out = {address}", f"{sz} = ({outside.size} : Int)"])
        spans.append((address, sz, loan.mutable))
    for i,(a,n,m) in enumerate(spans):
        for b,k,r in spans[i+1:]:
            if m or r:
                checks.append(f"({n} = (0 : Int) ∨ {k} = (0 : Int) ∨ {a}+{n} ≤ {b} ∨ {b}+{k} ≤ {a})")
    if proposition_only:
        return f"∀ {params} {' '.join(hypotheses)}, {' ∧ '.join(checks)}"
    return f"theorem domains{pc}_{case} {params} {' '.join(hypotheses)} :\n    {' ∧ '.join(checks)} := by omega"


def all_transfers(image, incoming, names, compile_module, out):
    # Pairwise batches reuse the independently implemented Lean branch decoder.
    targets = sorted(a for a,n in names.items() if n in TARGETS)
    require(len(targets) == 6, "missing SHA callee signature")
    source = ["import ShaLoans", "open Norito.Native.ShaLoans", "set_option maxRecDepth 16384"]
    count = 0
    for lo in image.starts:
        code = words(image._function_bytes(lo))
        hi = lo + 4*len(code)
        for i in range(0,len(code),24):
            chunk = code[i:i+24]
            packed = sum(w << (32*j) for j,w in enumerate(chunk))
            pc = lo + 4*i
            for a,b in zip(targets[::2], targets[1::2],strict=True):
                selected = [f"({p},{incoming[p][0]})" for p in range(pc,pc+4*len(chunk),4)
                            if p in incoming and incoming[p][0] in (a,b)]
                source.append(f"theorem edge{pc}_{a} : incoming {lo} {hi} {pc} {a} {b} 0x{packed:x} "
                              f"{len(chunk)} = [{','.join(selected)}] := by decide +kernel")
        count += len(code)
    require(count*4 == image.text.size, "incomplete linked text")
    filename = out / "FinalizerTransfers.lean"
    filename.write_text("\n".join(source)+"\n")
    compile_module("FinalizerTransfers",filename)
    return count


def mutation_controls(image, core, incoming, names):
    def alter(caller, callee, back, expected, replacement):
        pc = min(p for p,(dst,src) in incoming.items() if src == caller and names[dst] == callee)
        offset = image.text.offset + pc - image.text.addr - back
        data = bytearray(image.data)
        require(int.from_bytes(data[offset:offset+4],"little") == expected, "SHA control instruction changed")
        data[offset:offset+4] = replacement.to_bytes(4,"little")
        mutant = copy(image)
        mutant.data = bytes(data)
        return mutant,pc

    controls = []
    for caller,callee,back,old,new,message in (
        ("sha2::sha224_known_answer","sha2::digest224",8,0x910073e8,0x910067e8,"overlapping SHA test loans"),
        ("sha512::widths_and_padding","sha512::digest",4,0xd2800000,0xd2800080,"invalid SHA tag"),
        ("sha256::schema_digest_block_boundaries","sha256::schema_hash",4,0x910143e0,0x913fffe0,"stack bounds"),
    ):
        mutant,pc = alter(caller,callee,back,old,new)
        try:
            rows(mutant,core)
        except ValueError as err:
            require(str(err) == message, f"unrelated SHA domain failure at {pc:#x}: {err}")
        else:
            raise ValueError(f"SHA domain mutation survived at {pc:#x}")
        controls.append({"address":pc-back,"from":old,"to":new,"rejected":message})

    # Move the SHA-256 caller's indirect result into the context itself.
    # Both pointers still satisfy every individual bounds and alignment check.
    mutant,pc = alter("sha2::digest","sha2::finalize",4,0xaa1303e8,0xaa0003e8)
    mutated,_,_ = rows(mutant,core)
    case, = [r for r in mutated if r[0] == pc]
    ctx,result = case[-1]
    require(ctx.region == result.region == "stack" and result.mutable and ctx.size == 104
            and result.size == 32, "unexpected aliased SHA result")
    proof = (f"theorem aliasRefutesDisjoint (top : Int) : ¬(top+({ctx.offset})+104 ≤ top+({result.offset}) "
             f"∨ top+({result.offset})+32 ≤ top+({ctx.offset})) := by omega")
    controls.append({"address":pc-4,"from":0xaa1303e8,"to":0xaa0003e8,"rejected":"output overlaps context"})
    return controls,proof


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    records,incoming,names = rows(image,core)
    source = ["import Std", "set_option maxHeartbeats 1600000"]
    site_rows = {pc: {"pc":pc, "caller":caller, "target":target, "callee":names[target], "domains":[]}
                 for pc,(target,caller) in incoming.items()}
    for i,record in enumerate(records):
        pc,low,_,tag,cap,loans = record
        source.append(lean_goal(record,i))
        site_rows[pc]["domains"].append({"tag":tag,"output_capacity":cap,"stack_lower_offset":low,
                                         "loans":[asdict(loan) for loan in loans]})
    controls,alias_proof = mutation_controls(image,core,incoming,names)
    source.append(alias_proof)
    module = out / "FinalizerDomains.lean"
    module.write_text("\n".join(source)+"\n")
    compile_module = common_module(out)
    compile_module("FinalizerDomains",module)
    count = all_transfers(image,incoming,names,compile_module,out)
    result = {"image_sha256":sha(image.data), "sites":list(site_rows.values()), "distinct_domains":len(records),
              "call_inventory_words":count, "mutation_controls":controls, "replay":"symbolic execution of caller bytes followed by Lean and leanchecker",
              "caller_domain":"valid aligned private stack, stable canary and valid disjoint source loans",
              "forwarding":"production SHA-512 preserves the caller's writable output pointer and capacity for all four tags",
              "verification_sources":{name:sha((out/name).read_bytes()) for name in ("FinalizerDomains.lean","FinalizerTransfers.lean")}}
    write_json(out/"domains.json",result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    report=run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f"Checked {len(report['sites'])} SHA finalizer, digest and schema calls")
