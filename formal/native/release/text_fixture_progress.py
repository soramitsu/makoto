"""Check the closed Text fixture domains and compose the native call bounds."""

import argparse
from copy import copy
from functools import cache
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import closed_text
from core_binding import encoded, run_checker
from core_closed import FORMAL, abi_layout, closed_theorem, execute
from core_expr import Terms, Term, boolean, num
from core_stack import StackPointer, stack_read
from flow import annotate, linkage, literal, signed, words
from macho import Image, require
from norito import sha, write_json
from package_closed import PackageCalls

from release.acyclic_progress import compile_module, get_report
from release.control_bounds import successors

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


def run_domains(image, core, out):
    """Project the closed calls and control graph and replay them independently."""
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    sites, declarations, named = collect(image, core)
    imports, probes = linkage(image)
    _, base, raw = named[SHORT]
    code = words(raw)
    depths, _ = annotate(base, code, set(image.starts), imports, probes)
    text = named[TEXT][1]
    instruction = int.from_bytes(image.read(text + 0xb0, 4), "little")
    memcpy, = [pc for pc, name in imports.items() if name == "_memcpy"]
    inputs = dict(starts=list(image.starts), imports=sorted(imports), probes=sorted(probes),
                  stops=sorted(k for k, v in imports.items() if v in ("_exit", "___stack_chk_fail")),
                  short=[base, code, depths], text=[text, instruction, memcpy, named[WRITE][1], named[UTF][1]],
                  declarations=declarations, sites=list(sites.values()))
    templates = [HERE / "text_loans" / (name + ".lean.inc")
                 for name in ("control", "validator", "write", "memory")]
    packet = run_checker("release/text_loans", [], [encoded(inputs)], trailing=templates)
    header, source = packet.split(b"\n", 1)
    report = json.loads(header)
    src = out / "TextFixtureDomains.lean"
    src.write_bytes(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(FORMAL / ".lake/build/lib/lean")]))
    for name, directory in (("Flow", HERE.parent), ("TextCopy", HERE.parent),
                            ("TextObject", HERE.parent), ("TextFixtureDomains", out)):
        path = directory / (name + ".lean")
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", directory, "-o",
                        out / (name + ".olean"), path], cwd=FORMAL, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=FORMAL, env=env, check=True)
    report.update(image_sha256=sha(image.data), source_sha256=sha(src.read_bytes()),
                  controls=control_mutations(image, core, sites))
    write_json(out / "domains.json", report)
    return report


def run(image, core, out, *, empty, bulk, utf8, control, guards, vector=None, scalar=None):
    out, empty, bulk, utf8, control, guards = [p.resolve() for p in (out, empty, bulk, utf8, control, guards)]
    out.mkdir(parents=True, exist_ok=True)
    digest = sha(image.data)
    zeroing = get_report(empty, 'empty-progress.json', digest)
    writers = get_report(bulk, 'bulk-progress.json', digest)
    writer = writers['entries'][WRITE]
    validator = get_report(utf8, 'utf8-complete.json', digest)
    require(zeroing['proof_sha256'] == sha((empty/'EmptyProgress.lean').read_bytes())
            and writers['proof_sha256'] == sha((bulk/'BulkEntries.lean').read_bytes())
            and validator['source_sha256'] == sha((utf8/'Utf8Complete.lean').read_bytes()),
            'changed Text fixture dependency')
    directory = guards/'text/domains'
    loans = get_report(directory, 'domains.json', digest)
    require(loans['source_sha256'] == sha((directory/'TextFixtureDomains.lean').read_bytes()),
            'changed native Text handoff proofs')
    normal, = [e for e in get_report(guards/'normal','normal-guards.json',digest)['entries'] if e['name']==TEXT]
    reload, = [e for e in get_report(guards/'reload','reload.json',digest)['entries'] if e['name']==TEXT]
    module = normal['model']
    normal_source = (guards/'normal'/(module+'.lean')).read_text()
    require(sha(normal_source.encode()) == normal['sha256'], 'changed normal guard theorem')
    names = {'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):r for i,r in image.core_entries(core).items()}
    base, raw = names[TEXT]
    require(writer['pc'] == names[WRITE][0] and validator['start'] == names[UTF][0], 'foreign text callee')
    opcodes = words(raw)
    guard_next, guard_failure = normal['next_pc'], reload['fail']
    guard_branch = guard_next-4
    require(reload['start']==base and normal['check']==reload['reload']==guard_branch-20 and reload['next_pc']==guard_next,
            'unmatched Text stack guard')
    imports, probes = linkage(image)
    calls = {s['pc']:s for s in loans['sites'] if s['caller']==TEXT}
    require(len(calls)==4, 'incomplete Text fixture loan domains')
    cfg = ','.join(literal(sorted(s)) for s in ([names[UTF][0],names[WRITE][0]],imports,
                         [p for p,n in imports.items() if n in ('_exit','___stack_chk_fail')], probes))
    paths = [out, empty, bulk, utf8, vector or utf8/'vector', scalar or utf8/'scalar', control, guards/'normal',guards/'reload',
             guards/'text',guards/'text/object',directory, guards/'final', FORMAL/'.lake/build/lib/lean']
    code = ['import Utf8Complete','import EmptyProgress','import BulkEntries','import TextFixtureDomains',
            'import '+module,'import Lean','namespace TextFixtureProgress','open Norito.Native.Flow Norito.Release.Bounds',
            'open Norito.Release.Utf8Progress Norito.Release.Guards Norito.Release.GuardReload',
            'set_option maxRecDepth 64000','set_option maxHeartbeats 4000000','set_option linter.unusedVariables false',
            f'def base := {base}',f'def code : Array Nat := #{opcodes}',f'def cfg : Env := ⟨{cfg}⟩',
            f'def guardBranch := {guard_branch}', f'def guardNext := {guard_next}', f'def guardFail := {guard_failure}',
            (HERE/'text_fixture_progress.lean.inc').read_text(), 'def Child (p dest cap : Nat) : Prop :=']
    call_proofs, budgets = [], {}
    for pc,rec in sorted(calls.items()):
        target=rec['target']
        if rec['callee']==UTF:
            require((rec['start'],rec['end'],rec['bytes'])==(0,2,2),'unexpected validator bounds')
            cap=580
            pred = (f'discharged (@site{pc}) ∧ discharged (@utf{pc}) ∧ ∀ pick fresh bytes, ∃ q n r, '
                    f'entry 0 2 2 = some q ∧ Run decodedTable nativeCost 84 pick fresh bytes q (entryCount 0 2 2) n r ∧ 19+n ≤ {cap}')
            body = [f'  refine ⟨@site{pc},@utf{pc},?_⟩','  intro pick fresh bytes',
                    '  exact validatorTerminates 0 2 2 (by decide) pick fresh bytes']
        else:
            require(rec['callee']==WRITE and rec['used']==2 and rec['layout']==1, 'unexpected Text writer loan')
            cap=writer['instruction_bound_including_ret']
            pred = f'discharged (@site{pc}) ∧ BulkEntries.FinishAt {target} {cap}'
            body = [f'  exact ⟨@site{pc},BulkEntries.named {target} {cap} (by decide +kernel)⟩']
        budgets[pc]=cap
        code += [f'  if p = {pc} ∧ dest = {target} ∧ cap = {cap} then ({pred}) else']
        call_proofs += [f'theorem child{pc} : Child {pc} {target} {cap} := by',
                        '  simp only [Child, Nat.reduceEqDiff, eq_self, and_self, and_false, false_and, if_true, if_false]',*body]
    code += ['  False','set_option linter.unusedSimpArgs false in\nsection',*call_proofs,'end']
    nodes = []
    @cache
    def visit(p):
        require(base <= p < base+len(raw) and (p-base)%4==0, 'Text fixture PC outside routine')
        child=[]
        if p==base+84:
            kind='zeroed'; deps=(base+120,); fixed=7163
        elif p==guard_branch:
            kind, branches=successors(p,opcodes[(p-base)//4],imports,probes,image.starts,None)
            require(kind=='choose' and branches==(guard_next,guard_failure),'changed normal guard branch')
            kind='guardPassed';deps=(guard_next,); fixed=1
        else:
            kind,deps=successors(p,opcodes[(p-base)//4],imports,probes,image.starts,None)
            require(not base+84 < p < base+120 and kind!='stop','unqualified loop entry or abort')
            fixed=1
            if kind=='call':
                target,resume=deps
                require(p in calls and calls[p]['target']==target, 'unqualified fixture call')
                deps=(resume,);fixed+=budgets[p];child=[f'child{p}']
        cap=fixed+max((visit(q) for q in deps),default=0)
        ctor={'choose':'branch','return':'ret'}.get(kind,kind)
        args=['fill'] if kind=='zeroed' else ['(by decide +kernel)']
        if kind=='guardPassed':args.append('cert')
        args.extend(child)
        args.extend(f'(node{q} cert)' for q in deps)
        nodes.append((p, f'theorem node{p} {{confirmed : Prop}} (cert : confirmed) : Returns Child confirmed {p} {cap} := '
                         f'.{ctor} '+' '.join(args)))
        return cap
    cap=visit(base)
    require(set(calls) <= {p for p,_ in nodes}, 'unvisited native Text call')
    code.extend(s for _,s in nodes)
    cert, = normal['theorems']
    # Use exactly the previously proved top, byte trace, FP and guard hypotheses.
    statement = normal_source.split('theorem '+cert+' ',1)[1].split(' := by',1)[0]
    binders, observed = statement.rsplit(' :\n    observes ',1)
    observed = 'observes '+observed
    code += [f'theorem nativeReturns {binders} :',f'    Returns Child ({observed}) {base} {cap} ∧',
             '    discharged (@textFixture) ∧ discharged (@fixtureInitialized) ∧ discharged (@memcpyCopiesZero) :=',
             f'  ⟨node{base} ({cert} top result slide s t fits beforeFP afterFP stable trace), '
             '@textFixture,@fixtureInitialized,@memcpyCopiesZero⟩','end TextFixtureProgress','open Lean in',
             'run_cmd do','  for n in [``TextFixtureProgress.nativeReturns, ``TextFixtureProgress.stuckFill] do',
             '    for ax in ← collectAxioms n do',
             '      unless [``propext,``Quot.sound,``Classical.choice].contains ax do throwError "unexpected axiom {ax}"',
             '#print axioms TextFixtureProgress.nativeReturns']
    proof = compile_module(out,'TextFixtureProgress','\n'.join(code)+'\n',paths)
    report = {'entry':TEXT,'pc':base,'image_sha256':digest,'proof_sha256':proof,'machine_sha256':sha(raw),
              'olean_sha256':sha((out/'TextFixtureProgress.olean').read_bytes()),'whole_instruction_bound':cap,
              'initialization_instructions':7163,'calls':list(calls.values()),'guard':normal,
              'mutation':{'pc':base+112,'replacement':0xb100014a},'theorem':'TextFixtureProgress.nativeReturns',
              'domain':'Private 131200-byte frame and callee stacks, stable Darwin canary, valid Darwin probe and memcpy semantics.'}
    write_json(out/'text-fixture-progress.json',report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--domains-only", action="store_true", help="check the closed call sites")
    for field in ("image", "core", "out"):
        parser.add_argument(field, type=Path)
    for field in ("empty", "bulk", "utf8", "control", "guards"):
        parser.add_argument(field, type=Path, nargs="?")
    parser.add_argument("--vector", type=Path)
    parser.add_argument("--scalar", type=Path)
    a = parser.parse_args()
    dependencies = (a.empty, a.bulk, a.utf8, a.control, a.guards)
    if a.domains_only:
        if any(dependencies) or a.vector or a.scalar:
            parser.error("--domains-only takes only the linked image, Core and output directory")
        result = run_domains(Image(a.image), json.loads(a.core.read_bytes()), a.out)
        print(f"Accepted {len(result['sites'])} Text fixture call-site verdicts")
    else:
        if not all(dependencies):
            parser.error("progress requires empty, bulk, utf8, control and guards")
        result = run(Image(a.image), json.loads(a.core.read_bytes()), a.out, empty=a.empty, bulk=a.bulk,
                     utf8=a.utf8, control=a.control, guards=a.guards, vector=a.vector, scalar=a.scalar)
        print(result["whole_instruction_bound"])
