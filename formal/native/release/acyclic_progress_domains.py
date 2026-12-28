"""Compose reader handoffs with finite RET paths of the actual linked prefix and UTF-8 decoders."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import replay as check_lrat
from flow import PIN, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release import scalar_progress
from release.control_bounds import successors

PREFIX = "payload::get_prefix"
UTF = "simdutf8::valid_utf8"
FIXTURE = "collections::empty_and_multi_element_sequences"


def source_register(word, reg):
    """Backward producer. Lean rechecks all live facts on all decoded CFG edges."""
    dest = word % 32
    if word & 0xffe00fe0 == 0x1a8007e0 and (word >> 16) % 32 == 31:
        return None if dest == reg else reg
    if word & 0xffe00000 == 0x52800000:
        require(dest != reg or (word >> 5) % 65536 < 2, "non-boolean MOVZ immediate")
        return None if dest == reg else reg
    if word & 0xffe0ffe0 == 0xaa0003e0:
        return (word >> 16) % 32 if dest == reg else reg
    if word >> 26 == 37:
        require(19 <= reg <= 29, "volatile mode value crosses BL")
    elif word & 0xffc00000 == 0xa9400000:
        require(reg not in (dest, (word >> 10) % 32), "mode overwritten by a paired load")
    elif word & 0xffc00000 in (0x91000000, 0xd1000000, 0x39400000) or (
        word & 0xffe0fc00 in (0x8b000000, 0xcb000000, 0xeb000000)
    ):
        require(reg != dest, "mode overwritten by arithmetic or memory")
    else:
        require(word & 0xffc00000 == 0xa9000000 or word & 0xff000010 == 0x54000000
                or word & 0x7e000000 == 0x34000000, f"unsupported mode dependency {word:#x}")
    return reg


def needed(ops, entry, sites, image, imports, probes):
    preds = defaultdict(set)
    for pc, word in ops.items():
        _, nexts = successors(pc, word, imports, probes, image.starts, range(entry, max(ops)+4))
        for target in nexts:
            preds[target].add(pc)
    facts = defaultdict(set)
    todo = [(pc,3) for pc in sites]
    while todo:
        pc, reg = todo.pop()
        if reg in facts[pc]:
            continue
        facts[pc].add(reg)
        for prev in preds[pc]:
            old = source_register(ops[prev], reg)
            if old is not None:
                todo.append((prev, old))
    return facts


def prefix_paths(image, core, identity, prefix_dir):
    fid, base, code = identity
    text, info = scalar_progress.obligation(image, core, fid, base, code)
    prefix_module = prefix_dir/"ScalarProgress.lean"
    digest = sha(text.encode())
    require(sha(prefix_module.read_bytes()) == digest, "prefix progress source differs from the release proof")
    lines = text.splitlines()
    args = re.findall(r"\((\w+) : ", next(s for s in lines if s.startswith("theorem entryFinishes ")))
    bindings = dict(a0len="w.size", a1="w.first", a2="w.last", a3="w.mode", initialBytes="w.bytes")
    lets = [s for s in lines if s.startswith("  let ")]
    require({a for a in args if re.search(r"\b"+a+r"\b","\n".join(lets))} == bindings.keys(),
            "new scalar argument contributes to progress")
    defs = [f"  let {a} := {v}" for a,v in bindings.items()]
    nodes, costs = set(), []
    choice, miss, final = None, None, None
    for line in lets:
        var, expr = re.fullmatch(r"  let (v\d+) : .+? := (.+)", line).groups()
        leaf = re.fullmatch(r"(v\d+) && decide \(\((\d+) : Nat\) ≤ (\d+)\)", expr)
        merge = re.fullmatch(r"(v\d+) \|\| (v\d+)", expr)
        if leaf:
            guard,n,maxcost = leaf.groups()
            require(int(maxcost) == info["instruction_bound_including_ret"], "cost bound mismatch")
            defs.append(f"  let {var} := Paths.leaf {guard} {n}")
            nodes.add(var)
            costs.append(int(n))
        elif merge and any(v in nodes for v in merge.groups()):
            l,r = merge.groups()
            if l in nodes and r in nodes:
                defs.append(f"  let {var} := Paths.either {l} {r}")
                nodes.add(var)
            else:
                require(l == miss and r in nodes, "unexpected scalar domain exclusion")
                choice,final = r,var
        else:
            defs.append(line)
            if expr.startswith("!"):
                miss = var
    require(costs == info["path_lengths"] and costs[-1] == 142 and choice and
            f"  {final} = true := by" in lines, "incomplete finite scalar paths")
    # Lean checks definitional equality with entryFinishes after specializing
    # irrelevant stack/observer inputs. No boolean SAT proof is regenerated here.
    applied = " ".join(bindings.get(a, "0") for a in args)
    return ("def prefixPaths (w : Witness) : Paths :=\n"+"\n".join(defs)+"\n  "+choice+"\n"
            "theorem prefixFinishes (w : Witness) (h : canonical w.mode = true) :\n"
            "    ∃ steps, (prefixPaths w).has steps ∧ steps ≤ 142 := by\n"
            f"  have kernel := entryFinishes {applied}\n"
            "  change (!canonical w.mode || (prefixPaths w).within 142) = true at kernel\n"
            "  rw [h] at kernel\n"
            "  exact Paths.select _ _ kernel\n"), info, digest


def list_nat(seq):
    return "["+",".join(str(x) for x in seq)+"]"


def run(image, core, out, *, readers, prefix, utf8, vector, scalar, bounds):
    out = Path(out).resolve()
    out.mkdir(exist_ok=True, parents=True)
    readers, prefix, utf8, vector, scalar, bounds = (
        Path(p).resolve() for p in (readers, prefix, utf8, vector, scalar, bounds)
    )
    functions = {"::".join(core["fns"][i]["name"][k] for k in ("module","name")):(i,pc,raw)
                 for i,(pc,raw) in image.core_entries(core).items()}
    digest = sha(image.data)
    loans = json.loads((readers/"domains.json").read_bytes())
    u = json.loads((utf8/"utf8-complete.json").read_bytes())
    require(loans["image_sha256"] == u["image_sha256"] == digest, "mixed release artifacts")
    pre, val = functions[PREFIX][1], functions[UTF][1]
    require(val == u["start"] and u["name"] == UTF, "UTF proof describes a different linked entry")
    imports, probes = linkage(image)
    groups = defaultdict(list)
    allowed = {row["address"] for row in loans["sites"] if row["callee"] == PREFIX}
    allowed.update(row["address"] for row in loans["excluded_fixture_sites"] if row["caller"] == FIXTURE)
    (utf_index, utf_row), = ((i,row) for i,row in enumerate(loans["sites"]) if row["callee"] == UTF)
    utf_site = utf_row["address"]
    require(len(allowed)==18 and utf_row["target"] == val and utf_row["caller"] == "payload::read_string"
            and all(row["target"] == pre for row in loans["sites"] if row["callee"] == PREFIX),
            "reader domain receipt describes different callees")
    for name,(_,base,raw) in functions.items():
        for i,word in enumerate(words(raw)):
            if word >> 26 not in (5,37):
                continue
            pc=base+4*i
            target=pc+4*signed(word % (2**26),26)
            if target==pre:
                require(pc in allowed, "unbound caller of prefix progress")
                groups[name].append(pc)
            if pc==utf_site:
                require(name=="payload::read_string" and target==val,"wrong UTF reader handoff")
    require({q for sites in groups.values() for q in sites}==allowed, "missing prefix handoff")
    source = ["import ControlBounds","import ScalarProgress","import ReaderDomains","import Utf8Complete",
              "set_option maxRecDepth 65536","set_option maxHeartbeats 0",
              "set_option linter.unusedVariables false",
              (HERE/"acyclic_progress_domains.lean.inc").read_text()]
    paths, info, prefix_hash = prefix_paths(image, core, functions[PREFIX], prefix)
    source.append(paths)
    stops = [k for k,v in imports.items() if v in ("_exit","___stack_chk_fail")]
    env = ", ".join("#"+list_nat(sorted(v)) for v in (image.starts, imports, stops, probes))
    source.append(f"def env : Env := ⟨{env}⟩")
    rows = []
    clauses = []
    for name,sites in groups.items():
        fid,base,raw = functions[name]
        ops = {base+4*i:w for i,w in enumerate(words(raw))}
        facts = needed(ops,base,sites,image,imports,probes)
        input_ = sorted(facts.get(base,set()))
        if name=="payload::get_span":
            fn=core["fns"][fid]
            require(input_ == [3] and fn["locals"][fn["params"][3]["local"]]["ty"]=="Bool",
                    "the forwarded mode has no typed source")
        else:
            require(not input_, "prefix mode depends on an untyped entry register")
        table = "["+",".join(f"({pc},{w:#x})" for pc,w in ops.items())+"]"
        demands = [f"  | {pc} => {list_nat(sorted(regs))}" for pc,regs in sorted(facts.items())]
        source += [f"private def needs{fid} : Nat → List Nat",*demands,"  | _ => []",
                   f"def body{fid} : Body := ⟨{base},{base+len(raw)},{table},needs{fid},{input_}⟩",
                   f"theorem checked{fid} : valid env body{fid} = true := by decide +kernel"]
        for pc in sites:
            source.append(f"theorem site{pc} {{regs}} (h : Reached env body{fid} {pc} regs) : canonical (regs 3) = true := reachedFacts checked{fid} h 3 (by decide +kernel)")
            clauses.append((pc,fid))
            rows.append(dict(site=pc,target=pre,caller=name,entry=base,typed_input_registers=input_,
                             native_domain_theorem=f"site{pc}",callee_save_crossing=name=="collections::next_entry" and pc==sites[-1]))
    source.append(f"private def modeSites : List Nat := {list_nat(sorted(allowed))}")
    source += [
        f"def utfSite := {utf_site}",
        "def accepted (site : Nat) : Bool := site == utfSite || modeSites.contains site",
        f"def target (site : Nat) : Nat := if site = utfSite then {val} else {pre}",
        "def Typed (site : Nat) (w : Witness) : Prop := site ≠ utfSite → canonical w.mode = true",
        "def limit (site : Nat) (w : Witness) : Nat := if site = utfSite then 88*(w.last.toNat-w.first.toNat)+404 else 142",
        "def uniformLimit (site : Nat) : Nat := if site = utfSite then 88*(2^64-1)+404 else 142",
        "theorem limit_le_uniform (site : Nat) (w : Witness) : limit site w ≤ uniformLimit site := by",
        "  have hl := w.last.isLt",
        "  unfold limit uniformLimit; split <;> omega",
        "open Norito.Release.Utf8Progress",
        "def Leaf (site : Nat) (w : Witness) (steps : Nat) : Prop := accepted site = true ∧",
        "  if site = utfSite then ∃ pc dt ret, entry w.first.toNat w.last.toNat w.size.toNat = some pc ∧",
        "    Run decodedTable nativeCost 84 w.choices w.clobbers w.scalarChoices pc (entryCount w.first.toNat w.last.toNat w.size.toNat) dt ret ∧ steps = 19+dt",
        "  else (prefixPaths w).has steps",
        "theorem leafFinishes (site : Nat) (w : Witness) (hsite : accepted site = true) (h : Typed site w) :",
        "    ∃ steps, Leaf site w steps ∧ steps ≤ limit site w := by",
        "  by_cases isUtf : site = utfSite",
        "  · obtain ⟨pc,dt,ret,ent,run,bound⟩ := validatorTerminates _ _ _ ⟨w.first.isLt,w.last.isLt,w.size.isLt⟩ w.choices w.clobbers w.scalarChoices",
        "    exact ⟨19+dt, ⟨hsite,by simpa only [if_pos isUtf] using (show ∃ q t r, entry w.first.toNat w.last.toNat w.size.toNat = some q ∧ Run decodedTable nativeCost 84 w.choices w.clobbers w.scalarChoices q (entryCount w.first.toNat w.last.toNat w.size.toNat) t r ∧ 19+dt = 19+t from ⟨pc,dt,ret,ent,run,rfl⟩)⟩,by simpa only [limit,if_pos isUtf] using bound⟩",
        "  · obtain ⟨steps,path,bound⟩ := prefixFinishes w (h isUtf)",
        "    exact ⟨steps,⟨hsite,by simpa only [if_neg isUtf] using path⟩,by simpa only [limit,if_neg isUtf] using bound⟩",
        "def LiveMode (site : Nat) (w : Witness) : Prop := match site with",
        *(f"  | {pc} => ∃ regs, Reached env body{fid} {pc} regs ∧ w.mode = regs 3" for pc,fid in clauses),
        f"  | {utf_site} => True", "  | _ => False",
        "theorem modeTyped (site : Nat) (w : Witness) (live : LiveMode site w) : Typed site w := by",
        "  unfold LiveMode at live; split at live",
    ]
    for pc,_ in clauses:
        source += ["  · obtain ⟨regs,reach,mode⟩ := live",
                   f"    exact fun _ => mode.symm ▸ site{pc} reach"]
    source += ["  · simp_all [Typed,utfSite]", "  · contradiction",
               "theorem utfReaderExtent (ok : Bool) (pos next count stop size final : Nat)",
               "    (post : ok = true → PrefixPost pos next stop size)",
               "    (acceptedGuard : (if ok then handoff next count stop else none) = some final) :",
               "    next ≤ final ∧ final ≤ stop ∧ final ≤ size ∧ final < 2^64 := by",
               f"  obtain ⟨decoded,granted⟩ := site{utf_index}_bounded ok pos next count stop size post",
               "  exact granted final (decoded.trans (congrArg some acceptedGuard))"]
    fid,base,raw = functions[FIXTURE]
    mutation_pc = base + 0x40
    original = words(raw)[(mutation_pc-base)//4]
    bad = (original & ~(65535<<5)) | (2<<5)
    require(original == 0x52800023 and bad==0x52800043, "fixture mutation lost the literal mode")
    body_by_site = sorted(clauses + [(utf_site, functions["payload::read_string"][0])])
    source += ["def callerBody : Nat → Option Body",
               *(f"  | {pc} => some body{fid_}" for pc,fid_ in body_by_site),
               "  | _ => none",
               "def decodedTarget (site : Nat) : Option Nat := do",
               "  let body ← callerBody site",
               "  let w ← body.words.lookup site",
               "  guard (w >>> 26 == 37 || w >>> 26 == 5)",
               "  Norito.Native.Flow.target site (w % 2^26) 26",
               "theorem allLinked : (utfSite :: modeSites).all (fun pc => decodedTarget pc == some (target pc)) = true := by decide +kernel",
               "theorem linked {site : Nat} (h : accepted site = true) : decodedTarget site = some (target site) := by",
               "  have mem : site ∈ utfSite :: modeSites := by simpa [accepted, List.contains_iff_mem] using h",
               "  exact eq_of_beq (List.all_eq_true.mp allLinked site mem)"]
    source += [f"def mutatedBody : Body := {{ body{fid} with words := body{fid}.words.map (fun (p,w) => (p,if p = {mutation_pc} then {bad} else w)) }}",
               "theorem nonBooleanModeRejected : valid env mutatedBody = false ∧ canonical 2 = false := by decide +kernel",
               f"theorem fixtureModeMutationReachable : ((List.range {(mutation_pc-base)//4+1}).all fun i =>",
               f"    let pc := {base}+4*i",
               "    ((mutatedBody.words.lookup pc).bind (nexts env mutatedBody.start mutatedBody.finish pc)) == some [pc+4]) = true ∧",
               f"    mutatedBody.words.lookup {mutation_pc} = some {bad} ∧ effect {bad} 3 = .value 2 := by decide +kernel",
               (HERE.parent/"core_axioms.lean.inc").read_text(),
               "run_cmd checkCoreAxioms ``entryFinishes true",
               "open Lean in",
               "run_cmd do",
               "  let existing ← collectAxioms ``entryFinishes",
               "  for name in #[``modeTyped, ``leafFinishes, ``linked, ``fixtureModeMutationReachable, ``utfReaderExtent] do",
               "    for a in ← collectAxioms name do",
               "      unless #[`propext, `Classical.choice, `Quot.sound].contains a || (name == ``leafFinishes && existing.contains a) do",
               '        throwError "unexpected proof dependency {a} for {name}"',
               "#print axioms modeTyped", "#print axioms leafFinishes", "#print axioms linked",
               "end Norito.Release.AcyclicDomains"]
    name="AcyclicDomains"
    f=out/(name+".lean")
    f.write_text("\n".join(source)+"\n")
    env_vars=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,bounds,readers,prefix,utf8,vector,scalar])))
    build = subprocess.run(["lean","-DwarningAsError=true","-R",out,"-o",f.with_suffix(".olean"),f],
                           cwd=PIN,env=env_vars,capture_output=True,text=True)
    (out/"axiom-audit.log").write_text(build.stdout+build.stderr)
    if build.returncode:
        raise ValueError(build.stdout+build.stderr)
    check_lrat(prefix/"problem.cnf",prefix/"refutation.lrat")
    subprocess.run(["leanchecker",name],cwd=PIN,env=env_vars,check=True)
    report=dict(image_sha256=digest,proof_sha256=sha(f.read_bytes()),prefix_proof_sha256=prefix_hash,
                prefix=info,
                prefix_refutation={"dimacs_sha256":sha((prefix/"problem.cnf").read_bytes()),
                                   "lrat_sha256":sha((prefix/"refutation.lrat").read_bytes()),
                                   "method":"independent RUP replay of the sole permitted BV evaluation assertion"},
                utf8_site=utf_site,utf8_target=val,prefix_sites=sorted(rows,key=lambda r:r["site"]),
                entry_assumption="typed Bool in W3 only for payload::get_span; ordinary readable/stack ABI loans",
                mutation=dict(pc=mutation_pc,original=original,mutated=bad,theorem="nonBooleanModeRejected"))
    write_json(out/"acyclic-domains.json",report)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out","readers","prefix","utf8","vector","scalar","bounds"):
        p.add_argument("--"+key,required=True,type=Path)
    k=vars(p.parse_args())
    im=Image(k.pop("image")); core=json.loads(k.pop("core").read_bytes())
    r=run(im,core,**k)
    print(f"Verified {len(r['prefix_sites'])} linked prefix handoffs and the UTF-8 reader handoff")
