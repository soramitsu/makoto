"""Discharge the closed Text fixture loans and the unreachable short-input UTF-8 call."""
import argparse
from copy import copy
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import closed_text
from core_closed import FORMAL, abi_layout, closed_theorem, execute
from core_expr import Terms, Term, boolean, num
from core_stack import StackPointer, stack_read
from flow import annotate, lean_lookup, linkage, literal, signed, words
from macho import Image, require
from norito import sha, write_json
from package_closed import PackageCalls

TEXT = "text::owns_validated_bytes_and_preserves_failures"
SHORT = "payload::byte_and_string_payloads"
UTF = "simdutf8::valid_utf8"
WRITE = "text::write"


def number(word):
    require(isinstance(word, Term) and word.literal is not None, "uninitialized or symbolic integer")
    return word.literal


def collect(image, core):
    entries = image.core_entries(core)
    named = {"::".join(core["fns"][i]["name"][k] for k in ("module","name")): (i,start,raw)
             for i,(start,raw) in entries.items()}
    declarations, sites = [], {}
    _, text_start, text_raw = named[TEXT]
    text_fn = core["fns"][named[WRITE][0]]
    validate_fn = core["fns"][named[UTF][0]]
    text_types = [text_fn["locals"][arg["local"]]["ty"] for arg in text_fn["params"]]
    require([arg["mode"] for arg in text_fn["params"]] == ["RefMut","Value","Value","Ref"]
            and text_types[:2] == [{"Slice":{"Int":"U8"}},{"Int":"Usize"}]
            and "Enum" in text_types[2] and abi_layout(core,text_types[3]).size == 65544
            and not text_fn["requires"] and not text_fn["effects"], "changed Text writer domain")
    require([arg["mode"] for arg in validate_fn["params"]] == ["Ref","Value","Value"]
            and validate_fn["ret"] == "Bool" and not validate_fn["effects"], "changed validator ABI")
    frame = 0x20050 + closed_text.SAVE
    utf_id = named[UTF][1]

    class TextCalls(PackageCalls):
        def step(self, w, regs, get, put):
            self.word = w
            return super().step(w, regs, get, put)

        def invoke(self, dest, regs, get):
            require(self.word >> 26 == 37, "unexpected call encoding")
            pc = dest - 4*signed(self.word % 2**26,26)
            require(text_start <= pc < text_start+len(text_raw) and
                    int.from_bytes(image.read(pc,4),"little") == self.word, "Text call PC mismatch")
            who = self.entries[dest][0]
            require(who in (UTF,WRITE) and len(regs[-3]) == frame, "unexpected Text fixture callee or frame")
            descriptor = regs[0]
            require(isinstance(descriptor, StackPointer), "non-private slice descriptor")
            desc = descriptor.offset
            ptr = stack_read(self.t,regs,desc,64)
            n = number(stack_read(self.t,regs,desc+8,64))
            require(isinstance(ptr, StackPointer) and 0 <= ptr.offset <= frame-n, "invalid private byte span")
            start = number(get(1,64))
            rec = {"pc":pc, "target":dest, "caller":TEXT, "callee":who, "outcome":"domain",
                   "descriptor":desc, "data":ptr.offset, "bytes":n, "start":start, "frame":frame}
            # The numeric slice values at the validators supply the precise
            # return bits used by the subsequent Text object writes.
            if who == UTF:
                end = number(get(2,64))
                require(start <= end <= n, "invalid validator bounds")
                octets = [number(x) for x in regs[-3][ptr.offset+start:ptr.offset+end]]
                require(octets in ([0xc3,0xa9],[0xc3,0]), "unexpected UTF-8 fixture input")
                accepted = octets[1] == 0xa9
                rec.update(end=end, octets=octets, returns=accepted)
            else:
                obj = regs[3]
                require(isinstance(obj,StackPointer) and 0 <= obj.offset <= frame-65544, "invalid private Text loan")
                cells = regs[-3][obj.offset:obj.offset+65535]
                require(all(isinstance(b,Term) and b.width == 8 for b in cells), "uninitialized Text storage")
                used = number(stack_read(self.t,regs,obj.offset+65536,64))
                require(used == 2 and [number(b) for b in cells[:used]] == [0xc3,0xa9], "invalid owned text")
                require(all(isinstance(b,Term) and b.width == 8 for b in regs[-3][ptr.offset:ptr.offset+n]),
                        "uninitialized output storage")
                rec.update(text=obj.offset, text_bytes=65544, used=used, layout=number(get(2,64)))
            require(sites.setdefault(pc,rec)==rec, "site proof depends on an unresolved branch")
            guard = super().invoke(dest,regs,get)
            declarations.append(closed_theorem(self.t, f"arguments{pc}", guard))
            if who == UTF:
                regs[0] = num(int(accepted),64)
            return guard

    text, proof = closed_text.run(image,core,named.keys(),TextCalls,release=True)
    require(not text["excluded_paths"] and len(sites) == 4, "incomplete closed Text proof")
    declarations.append(proof)

    # Derive the unsigned comparison's operands independently of arbitrary
    # call clobbers. The CMP and BL encodings are unique inside this fixture.
    fid, base, raw = named[SHORT]
    f = core["fns"][fid]
    require(not any(f[k] for k in ("effects","params","requires")) and f["ret"] == "Unit","open short fixture")
    code = words(raw)
    cmp, = [i for i,w in enumerate(code) if w == 0xeb0b011f]
    expect = [0xeb0b011f,0x54000088,0x9100a3e0,0x8b010102]
    require(code[cmp:cmp+4] == expect, "changed short-string validation guard")
    forbidden = base + 4*(cmp+4)
    forbidden_word = code[cmp+4]
    require(forbidden_word>>26 == 37 and forbidden+4*signed(forbidden_word % 2**26,26) == utf_id,
            "short-string validator target changed")
    terms = Terms()
    terms.concrete_stack = True
    seen = []
    class ShortCalls(PackageCalls):
        def step(self, w, regs, get, put):
            if w == expect[0]:
                seen.append((get(8,64),get(11,64)))
            if w == forbidden_word:
                raise ValueError("short buffer reached UTF-8 validation")
            return super().step(w,regs,get,put)
    paths,bad = execute(raw,{},terms,boolean(True),1,True,base,image,
                        calls=ShortCalls(core,image,terms,named.keys()))
    require(paths and not bad and seen and code.count(forbidden_word)==1, "unaccounted short fixture path")
    total,_ = terms.outcomes(paths,1)
    declarations.append(closed_theorem(terms,"shortReturns",total))
    for i,(length,left) in enumerate(seen):
        declarations.append(closed_theorem(terms,f"shortCompared{i}",terms.op(length,">",left)))
    literals = sorted({(number(length),number(left)) for length,left in seen})
    sites[forbidden] = {"pc":forbidden, "target":utf_id, "caller":SHORT,"callee":UTF,"outcome":"unreachable",
                        "guard_pc":base+4*cmp,"unsigned_length_and_room":literals}
    return sites,declarations,named


def control_block(image, named, record):
    _,base,raw = named[SHORT]
    imports,probes = linkage(image)
    code = words(raw)
    depths,_ = annotate(base,code,set(image.starts),imports,probes)
    require(None not in depths,"unmodeled short-string predecessor")
    loc = record["guard_pc"]
    forbidden = record["pc"]
    entries = literal(image.starts)
    noreturn = literal(sorted(k for k,v in imports.items() if v in ("_exit","___stack_chk_fail")))
    runs = [(base+4*i,d) for i,d in enumerate(depths) if not i or depths[i-1]!=d]
    lines = [
        "open Norito.Native.Flow",
        f"def env : Env := ⟨{entries},{literal(sorted(imports))},{noreturn},{literal(sorted(probes))}⟩",
        f"def raw : Array Nat := {literal(code)}",
        f"def f : Routine := ⟨{base},{base+4*len(code)}, (List.range raw.size).map "
        f"(fun i => ({base}+4*i,raw[i]!)), fun p => {lean_lookup(runs)}⟩",
        "theorem flowChecked : check env f = true := by decide +kernel",
        "def entersThroughGuard (pair : Nat × Nat) : Bool :=",
        "  match eval env f.start f.finish pair.2 ⟨pair.1,f.depth pair.1⟩ with",
        "  | none => false",
        "  | some es => es.all fun e => match e with",
        f"    | .localStep q => !(q.pc > {loc} && q.pc ≤ {forbidden}) || q.pc == pair.1+4",
        "    | _ => true",
        "theorem noBypass : f.code.all entersThroughGuard = true := by decide +kernel",
        "def rejectedNext (cmpWord branch pc : Nat) (n room : BitVec 64) : Option Nat := do",
        "  guard (cmpWord == 0xeb0b011f && branch &&& 0xff00001f == 0x54000008)",
        "  -- CMP X8,X11 followed by B.HI takes the edge when unsigned X8 exceeds X11.",
        "  if n > room then target pc (bits branch 5 19) 19 else some (pc+4)",
    ]
    ix = (loc-base)//4
    pairs = record["unsigned_length_and_room"]
    for j,(n,room) in enumerate(pairs):
        lines += [f"theorem rejects{j} : rejectedNext (raw[{ix}]!) (raw[{ix+1}]!) {loc+4} "
                  f"{n} {room} = some {forbidden+4} := by decide +kernel"]
    return lines


def control_mutations(image, core, sites):
    def altered(pc, expect, change):
        offset = image.text.offset+pc-image.text.addr
        raw = bytearray(image.data)
        require(int.from_bytes(raw[offset:offset+4],"little")==expect,"stale fixture control")
        raw[offset:offset+4] = change.to_bytes(4,"little")
        mutated = copy(image)
        mutated.data = bytes(raw)
        return mutated

    cases = sorted(sites)
    short,first,_,write,_ = cases
    diagnostics = []
    for pc,w,new,reason in (
        (first-0x30,0x529fffe2,0x529fffc2,"unexpected instruction at +0xac"),
        (first-4,0x52800042,0x52800062,"invalid validator bounds"),
        (write-12,0x910103e3,0x9100c3e3,"uninitialized Text storage"),
    ):
        try:
            collect(altered(pc,w,new),core)
        except ValueError as err:
            require(reason in str(err),"unexpected fixture mutation failure: "+str(err))
        else:
            raise ValueError("fixture mutation survived")
        diagnostics.append({"pc":pc,"reason":reason})
    # Inverting B.HI into B.LS admits the short payload. Use full symbolic
    # execution here so rejection does not merely reflect the guard's shape.
    pc = sites[short]["guard_pc"]+4
    img = altered(pc,0x54000088,0x54000089)
    _,_,named = collect(image,core)
    _,start,raw = named[SHORT]
    raw = img.read(start,len(raw))
    w = int.from_bytes(img.read(short,4),"little")
    class Witness(PackageCalls):
        visited = 0
        def step(self, word, regs, get, put):
            if word == w:
                Witness.visited += 1
            return super().step(word,regs,get,put)
    t=Terms()
    t.concrete_stack=True
    execute(raw,{},t,boolean(True),1,True,start,img,calls=Witness(core,img,t,named.keys()))
    require(Witness.visited > 0,"mutated short-payload branch still inaccessible")
    diagnostics.append({"pc":pc,"reason":"inverted guard reaches the previously infeasible call"})
    return diagnostics


def run(image,core,out):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    sites,declarations,named=collect(image,core)
    lines=["import Lean","import TextObject","import Flow","import Makoto.Utf8",
           "set_option linter.unusedVariables false","set_option maxRecDepth 64000",
           "set_option maxHeartbeats 4000000",*declarations]
    short, = [r for r in sites.values() if r["outcome"]=="unreachable"]
    lines.extend(control_block(image,named,short))
    for pc,r in sites.items():
        if r["outcome"]=="unreachable":
            continue
        desc,data,n,frame=r["descriptor"],r["data"],r["bytes"],r["frame"]
        goals = [f"(sp+{desc})%8=0",f"sp+{desc}+16≤sp+{frame}",f"sp+{data}+{n}≤sp+{frame}",
                 f"sp+{data}+{n}≤sp+{desc} ∨ sp+{desc}+16≤sp+{data}"]
        if r["callee"]==UTF:
            goals += [f"({r['start']}:Nat) ≤ {r['end']}",f"({r['end']}:Nat) ≤ {n}"]
            pred = "" if r["returns"] else "¬ "
            lines.append(f"theorem utf{pc} : {pred}Makoto.Utf8.scalar 0 128 192 {r['octets']} := by "
                         "simp [Makoto.Utf8.scalar,Makoto.Utf8.tailCount,Makoto.Utf8.lower,Makoto.Utf8.upper]")
        else:
            text,used=r["text"],r["used"]
            require(r["layout"]==1 and r["start"]<=n,"invalid compact Text call")
            goals += [f"(sp+{text})%8=0",f"sp+{text}+65544≤sp+{frame}",
                      f"sp+{desc}+16≤sp+{text}",f"sp+{data}+{n}≤sp+{text}",f"({used}:Nat)≤65535"]
            fits = r["start"]+1+used<=n
            r["compact_write_fits"] = fits
            goals.append(f"({r['start']}+1+{used} : Nat) {'≤' if fits else '>'} {n}")
        lines += [f"theorem site{pc} (sp : Nat) (aligned : sp%16=0) (fits : sp+{frame}<2^64) :",
                  "  "+" ∧ ".join("("+g+")" for g in goals)+" := by omega"]
    # The initializer's instruction decoder already proved the exact vector
    # stores and authenticated these ABI arguments and the Darwin import stub.
    _,text_start,_ = named[TEXT]
    memcpy_pc=text_start+0xb0
    w=int.from_bytes(image.read(memcpy_pc,4),"little")
    target=memcpy_pc+4*signed(w%2**26,26)
    imports,_=linkage(image)
    require(w>>26==37 and imports.get(target)=="_memcpy","initializer provider mismatch")
    memory_site={"pc":memcpy_pc,"target":target,"caller":TEXT,"callee":"_memcpy","outcome":"domain",
                 "source_offset":0x10048,"destination_offset":0x40,"bytes":65535,"frame":0x20050+48,
                 "source_initialized":"all 65535 source bytes are zero","separation":"destination ends before source"}
    lines.extend([
        "open Norito.Native.TextObject Makoto.NativeLoops.Suffix",
        "theorem memcpyBounds (sp : Nat) (valid : sp+131200 < 2^64) :",
        "    sp ≤ sp+64 ∧ sp+64+65535 ≤ sp+65608 ∧ sp+65608+65535 ≤ sp+131200 ∧",
        "    sp+65608+65535 < 2^64 := by omega",
        "theorem memcpyInitialized (m : Memory) (sp i : Nat) (within : i < 65535) :",
        "    (stores m (sp+65608) fixtureStores) (sp+65608+i) = 0 := by",
        "  rw [fixtureInitialized]; unfold zeroRange; rw [if_pos (by omega)]",
        "theorem memcpyCopiesZero (m : Memory) (sp i : Nat) (within : i < 65535) :",
        "    move (stores m (sp+65608) fixtureStores) (sp+65608) (sp+64) 65535 (sp+64+i) = 0 := by",
        "  unfold move; rw [if_pos (by omega)];",
        "  have ix : sp+64+i-(sp+64) = i := by omega",
        "  rw [ix]; exact memcpyInitialized m sp i within",
    ])
    src=out/"TextFixtureDomains.lean"
    src.write_text("\n".join(lines)+"\n")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(FORMAL/".lake/build/lib/lean")]))
    for name,base in (("Flow",HERE.parent),("TextCopy",HERE.parent),("TextObject",HERE.parent),
                      ("TextFixtureDomains",out)):
        path=base/(name+".lean")
        subprocess.run(["lean","-j1","-DwarningAsError=true","-R",base,"-o",out/(name+".olean"),path],
                       cwd=FORMAL,env=env,check=True)
        subprocess.run(["leanchecker",name],cwd=FORMAL,env=env,check=True)
    report={"image_sha256":sha(image.data),"sites":list(sites.values()),"memory_sites":[memory_site],"source_sha256":sha(src.read_bytes()),
            "controls":control_mutations(image,core,sites),
            "domain":"closed capability-free Unit fixture, valid private stack and returning Darwin ABI calls",
            "uses":["simdutf8::valid_utf8","text::write","payload::put_span","payload::get_span"]}
    write_json(out/"domains.json",report)
    return report


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    r=run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f"Accepted {len(r['sites'])} Text fixture call-site verdicts")
