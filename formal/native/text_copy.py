"""Lift the linked text::copy routine on valid Makoto slice loans to Lean."""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from core_binding import encoded, run_checker
from flow import annotate, linkage, signed, words
from macho import Image, require

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"


def condition(cc, carry, zero):
    return {0:zero, 1:f"(¬ {zero})", 2:carry, 8:f"({carry} ∧ ¬ {zero})", 9:f"(¬ {carry} ∨ {zero})"}[cc]


def trace(code, base, imports, positive, full_source=False, *, branch_conditions=None):
    """Decode each instruction followed by this path; every branch choice becomes a proof goal."""
    reg = {0:"outDesc",1:"atByte",2:"inDesc",3:"n",29:"fp",30:"lr",31:"0"}
    if full_source:
        del reg[3]  # payload::copy_bytes receives its count through the input descriptor
    declarations, goals, seen = [], [], set()
    private_pairs = []
    copy = None
    def let(term, typ="Nat"):
        v = f"v{len(declarations)}"
        declarations.append(f"  let {v} : {typ} := {term}")
        return v
    def branch(test, take):
        if branch_conditions is not None:
            branch_conditions.append((base + pc * 4, test, take))
        goals.append(f"({test})" if take else f"(¬ ({test}))")
        return take
    pc = 0
    while pc not in seen:
        require(0 <= pc < len(code), "branch outside function")
        seen.add(pc)
        w = code[pc]
        rd,rn,rm = w & 31, w >> 5 & 31, w >> 16 & 31
        rt2 = w >> 10 & 31
        if w == 0xa9bf7bfd:  # allocate private 16-byte frame and spill FP/LR
            require(not private_pairs, "unexpected frame allocation")
            private_pairs.append((reg[29],reg[30]))
        elif w == 0x910003fd:
            require(private_pairs, "frame pointer outside frame")
            reg[29] = "privateSP"
        elif w == 0xa8c17bfd:
            reg[29],reg[30] = private_pairs.pop()
        elif w & 0xffe0ffe0 == 0xaa0003e0:
            reg[rd] = reg[rm]
        elif w & 0xffc00000 == 0xa9400000:
            # LDP X,X,[base,#imm]. Source FFI slice records contain pointer then length.
            require((w >> 15 & 127) == 0 and reg[rn] in ("outDesc","inDesc"), "unexpected load")
            reg[rd],reg[rt2] = ("out","outLen") if reg[rn] == "outDesc" else ("src","n" if full_source else "srcLen")
        elif w & 0xffc003ff == 0xf100005f:  # CMP X2,#imm
            value = (w >> 10) & 4095
            carry,zero = let(f"{value} ≤ {reg[2]}","Prop"),let(f"{reg[2]} = {value}","Prop")
        elif w & 0xffe0fc00 in (0x8b000000,0xcb000000,0xeb000000):
            a,b = reg[rn],reg[rm]
            if w >> 29 & 1:
                carry,zero = let(f"{b} ≤ {a}","Prop"), let(f"{a} = {b}","Prop")
            if rd != 31:
                reg[rd] = let(f"{'wsub' if (w >> 30 & 1) else 'wadd'} {a} {b}")
        elif w & 0xffe00c10 == 0xfa400000:  # CCMP X,X,#nzcv,condition
            test = condition(w >> 12 & 15, carry, zero)
            a,b = reg[rn],reg[rm]
            c0,z0 = ("True" if w & 2 else "False"), ("True" if w & 4 else "False")
            carry,zero = let(f"if {test} then {b} ≤ {a} else {c0}","Prop"), let(f"if {test} then {a} = {b} else {z0}","Prop")
        elif w & 0xffe00c00 == 0x9a800000:  # CSEL
            test = condition(w >> 12 & 15, carry, zero)
            reg[rd] = let(f"if {test} then {reg[rn]} else {reg[rm]}")
        elif w & 0xff000010 == 0x54000000:
            test = condition(w & 15,carry,zero)
            # The preconditions imply the disjoint memcpy path; Lean proves every
            # skipped bounds/fault/overlap edge unreachable on that domain.
            if branch(test, (w & 15) == 2 or (full_source and (w & 15) == 9 and positive)):
                pc += signed(w >> 5 & 0x7ffff,19)
                continue
        elif w & 0xff000000 == 0xb4000000:
            if branch(f"{reg[rd]} = 0", not positive):
                pc += signed(w >> 5 & 0x7ffff,19)
                continue
        elif w >> 26 == 0x25:
            dst = base + 4*(pc+signed(w & 0x3ffffff,26))
            require(imports.get(dst) == "_memcpy" and copy is None and private_pairs, "unexpected call")
            copy = (reg[0],reg[1],reg[2])
            reg = {r:v for r,v in reg.items() if r in (29,31)}
            reg[30] = "afterCall"
        elif w & 0xff800000 == 0x52800000:
            reg[rd] = str((w >> 5 & 65535) << (16*(w >> 21 & 3)))
        elif w == 0xd65f03c0:
            require(not private_pairs and reg[29] == "fp" and reg[30] == "lr" and reg[0] == "0",
                    "return ABI mismatch")
            break
        else:
            raise ValueError(f"unhandled reached instruction {w:08x} at {pc}")
        pc += 1
    else:
        raise ValueError("cycle on the proposed disjoint path")
    require(positive == (copy is not None), "wrong number of copies")
    if positive:
        dst,src,n = copy
        goals.extend([f"{dst} = out+atByte",f"{src} = src",f"{n} = n"])
    return declarations,goals,seen,copy


def theorem(name, decls, goals, positive, *, memory=False, proof=None):
    binder = "(m : Nat → UInt8) " if memory else ""
    head = f"""theorem {name} {binder}(out outLen atByte src srcLen n : Nat)
    (validOut : out + outLen < W) (validSrc : src + srcLen < W)
    (within : atByte ≤ outLen) (fits : n ≤ outLen-atByte) (reads : n ≤ srcLen)
    (disjoint : src+n ≤ out+atByte ∨ out+atByte+n ≤ src)
    (count : {'0 < n' if positive else 'n = 0'}) :"""
    return "\n".join([head,*decls,"  " + " ∧ ".join(goals) + " := by",
                      proof or "  dsimp [wadd,wsub,W] at *\n  repeat' first | omega | split"])


def bind_text_copy(core, fn):
    # Obligation numbers move when another module adds a specification. Bind
    # the actual postcondition body as well as the executable that invokes it.
    resolved = copy.deepcopy(fn)
    calls = [post["prop"]["kind"]["Call"] for post in resolved["ensures"] if "Call" in post["prop"]["kind"]]
    require(len(calls) == 1, "unexpected text copy postcondition")
    call = calls[0]
    require(isinstance(call[0], int) and 0 <= call[0] < len(core["spec_fns"]), "invalid copy postcondition index")
    postcondition = core["spec_fns"][call[0]]
    call[0] = postcondition["name"]
    binding = json.dumps([resolved,postcondition],sort_keys=True,separators=(",",":")).encode()
    require(hashlib.sha256(binding).hexdigest() == "037806ae6eab1c7c452705e4ccc364b4bc3b22de0521258834a2ace37d34f0c5",
            "review Core copy semantics and postcondition after a source change")


def run(img, core, out, *, full_source=False):
    name,module = ("copy_bytes","payload") if full_source else ("copy","text")
    fnid,fn = next((i,f) for i,f in enumerate(core["fns"]) if f["name"] == {"name":name,"module":module})
    if full_source:
        require(run_checker("copy_loop", [], [encoded(fn)]) == b"ok\n", "invalid copy loop result")
    else:
        bind_text_copy(core, fn)
    addr,code = img.core_entries(core)[fnid]
    insns = [w for w, in struct.iter_unpack("<I",code)]
    imports,_ = linkage(img)
    parts = ["import TextCopy", "import Std.Tactic", "set_option linter.unusedVariables false",
             "set_option maxHeartbeats 2000000","def W : Nat := 2^64",
             "def wadd (a b : Nat) : Nat := if a+b < W then a+b else a+b-W",
             "def wsub (a b : Nat) : Nat := if b ≤ a then a-b else W+a-b"]
    if full_source:
        parts.append("""theorem copy_indices (out outLen atByte count i : Nat)
            (address : out+outLen < W) (within : atByte ≤ outLen)
            (fits : count ≤ outLen-atByte) (inside : i<count) :
            atByte+i < outLen ∧ atByte+i < W ∧ i+1 < W := by omega""")
    union = set()
    for name,positive in [("zero",False),("nonzero",True)]:
        d,g,seen,effect = trace(insns,addr,imports,positive,full_source)
        parts.append(theorem(name,d,g,positive,proof="  simp [count]" if full_source and not positive else None))
        native = "m" if not positive else f"Makoto.NativeLoops.Suffix.move m {effect[1]} {effect[0]} {effect[2]}"
        proof = ("  subst n; rfl" if not positive else
                 "  have safe : out+atByte < W := by omega\n"
                 "  dsimp [wadd, wsub]; rw [if_pos safe]\n"
                 "  exact (Norito.Native.TextCopy.scalar_eq_memcpy m src (out+atByte) n disjoint).symm")
        equality = native + " = Makoto.NativeLoops.Suffix.copy m src (out+atByte) n"
        parts.append(theorem(name+"_memory",d,[equality],positive,memory=True,proof=proof))

        union.update(seen)
    (out/"CopyCandidate.lean").write_text("\n".join(parts)+"\n")
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(FORMAL/".lake/build/lib/lean")]))
    for file,src in [("TextCopy",HERE),("CopyCandidate",out)]:
        subprocess.run(["lean","-DwarningAsError=true","-R",str(src),"-o",str(out/(file+".olean")),
                        str(src/(file+".lean"))],cwd=FORMAL,check=True,env=env)
    subprocess.run(["leanchecker","CopyCandidate"],cwd=FORMAL,check=True,env=env)
    return {"id":fnid,"instructions_in_valid_paths":len(union),"symbol_instructions":len(insns),
            "image_sha256":hashlib.sha256(img.data).hexdigest(),"name":"payload::copy_bytes" if full_source else "text::copy",
            "domain":"signed source bounds and disjoint readable/writable loans, valid ABI/stack",
            "effect":"native memcpy or empty return equals Core's forward loop at every memory address"}


def check_mutations(image, core):
    """Replay the generated linkage, flow and semantic controls."""
    metadata = image.entry_metadata(core)
    section = image._section("__DATA_CONST", "__const")
    metadata["base"] = [section.addr, section.offset, section.size, image.address("_makoto_core_entries")]
    rejected = []
    for case, data in image.controls("linkage", metadata):
        with tempfile.TemporaryDirectory(prefix="norito-image-control-") as folder:
            candidate = Path(folder) / "library.dylib"
            candidate.write_bytes(data)
            try:
                changed = Image(candidate)
                if case["check"] == "entries":
                    changed.core_entries(core)
                elif case["check"] == "flow":
                    imports, probes = linkage(changed)
                    body = changed.core_entries(core)[case["id"]][1]
                    annotate(case["pc"], words(body), set(changed.starts), imports, probes)
                elif case["check"] == "copy":
                    run(changed, core, Path(folder))
                else:
                    raise RuntimeError("unknown image control")
            except subprocess.CalledProcessError as error:
                if error.returncode != 1 or error.cmd[0] != "lean":
                    raise
            except ValueError:
                pass
            else:
                raise ValueError("accepted mutation " + case["label"])
            rejected.append(case["label"])
    require(len(rejected) == 8, "incomplete controls")
    return rejected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image",type=Path,required=True)
    p.add_argument("--core",type=Path,required=True)
    p.add_argument("--mutations", action="store_true")
    args = p.parse_args()
    image = Image(args.image)
    core = json.loads(args.core.read_bytes())
    if args.mutations:
        for label in check_mutations(image, core):
            print("Rejected", label)
    else:
        with tempfile.TemporaryDirectory(prefix="norito-copy-") as temp:
            print(json.dumps(run(image, core, Path(temp).resolve())))
