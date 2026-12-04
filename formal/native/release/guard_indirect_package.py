"""Assemble every guarded Norito release routine's native indirect-write proof into one kernel theorem."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, literal, words
from macho import Image, require
from norito import sha, write_json
from release import guards
from release import guard_indirect_sha as sha_proof

GROUPS = {
    "frame": ("Frame", "frame-guards.json", "FrameGuardEffects.lean", "proposal_sha256", 5),
    "init": ("Initial", "initial-guards.json", "InitialGuard.lean", "proposal_sha256", 2),
    "final": ("Finalizer", "final-guards.json", "FinalGuard.lean", "proposal_sha256", 2),
    "digest": ("Digest", "digest-guards.json", "GuardDigest.lean", "source_sha256", 4),
    "text": ("TextEntry", "text-guards.json", "TextGuard.lean", "source_sha256", 2),
    "update": ("Update", "sha-guard.json", None, None, 2),
    "sha_fixtures": ("ShaFixture", "sha-fixture-guards.json", "ShaFixtureGuards.lean", "lean_sha256", 6),
    "units": ("UnitFixture", "unit-guards.json", "UnitGuardWrites.lean", "lean_sha256", 8),
}


def body(source):
    return "\n".join(line for line in source.splitlines() if not line.startswith("import "))


def conjunction(name, refs):
    require(refs and len(refs)==len(set(refs)), "missing or duplicate conjunct")
    prop = " ∧\n    ".join(f"(claim_of% {n})" for n in refs)
    proof = ",\n    ".join(f"@{n}" for n in refs)
    if len(refs)>1:
        proof="⟨"+proof+"⟩"
    return f"theorem {name} : {prop} :=\n    {proof}"


def decode_image(im,core):
    names={a:("::".join(core["fns"][fid]["name"][k] for k in ("module","name")),fid)
           for fid,(a,_) in im.core_entries(core).items()}
    imports,probes=linkage(im)
    terminal,=[pc for pc,s in imports.items() if s=="___stack_chk_fail"]
    got,=[pc for pc,s in im.bind_names.items() if s==("___stack_chk_guard",1,0)]
    functions={}
    protected={}
    all_starts=set(im.starts)
    for start in im.starts:
        ws=words(im._function_bytes(start))
        functions[start]=ws
        depths,_=annotate(start,ws,all_starts,imports,probes)
        site=guards.guard_site(im,start,ws,depths,terminal,got)
        if site:
            name,fid=names[start]
            require(name not in protected, "duplicate protected Core name")
            protected[name]=(fid,site,max(depths))
    expected = guards.expected_guarded_entries({name for name, _ in names.values()})
    require(protected.keys() == expected and sum(map(len,functions.values()))*4 == im.text.size,
            "expected all guarded routines and all of linked __text")
    return protected,functions,terminal,got


def inventory(protected,functions,terminal,got):
    sections=["namespace ReleaseInventory","open Norito.Release.Guards Norito.Native.Flow",
              "open Norito.Release.GuardPackage","set_option maxRecDepth 65536"]
    names=[]
    calls=[]
    chunks=[]
    failures={site["failure"] for _,site,_ in protected.values()}
    for start,ws in functions.items():
        for i in range(0,len(ws),80):
            pc=start+4*i
            block=ws[i:i+80]
            sites=[j for j in range(pc,pc+4*len(block),4) if j in failures]
            chunks.append(f"failureCalls {terminal} {pc} chunk{pc}")
            calls.append(f"scan{pc}")
            sections.extend([f"def chunk{pc} : List Nat := {block}",
                             f"theorem scan{pc} : {chunks[-1]} = {sites} := by decide +kernel"])
    sections.append("def linkedFailureCalls := ["+",\n".join(chunks)+"].flatten")
    sections.extend([f"theorem fullText : linkedFailureCalls = {sorted(failures)} := by",
                     "  unfold linkedFailureCalls","  simp only ["+", ".join(calls)+"]","  decide +kernel"])
    names.append("ReleaseInventory.fullText")
    for _,(fid,g,depth) in sorted(protected.items()):
        ws=functions[g["start"]]
        for line in guards.semantic_proofs(g,ws,fid,got,terminal):
            if line.startswith("def ") or line.startswith("theorem ") and "Decoded :" in line:
                sections.append(line)
        for tag in ("save","guard","failure"):
            names.append(f"ReleaseInventory.{tag}{fid}Decoded")
        setup=ws[(g["setup"]-g["start"])//4]
        save,load=sha_proof.decoded_guard(g)
        saveword,loadword=[ws[(pc-g["start"])//4] for pc in (save,load)]
        offset=g["fp_offset"]-g["frameDepth"]
        setup_depth=(setup >> 10 & 4095)+g["frameDepth"]
        sections.extend([f"theorem address{fid} : {setup} &&& (0xffc003ff : Nat) = 0x910003fd ∧",
                         f"    Norito.Release.GuardSha.spill {saveword} {loadword} "
                         f"((({setup} : Nat) >>> 10 % 4096 : Nat) - ({setup_depth} : Int)) = some ({offset}) ∧",
                         f"    (-{depth} : Int) ≤ {offset} ∧ ({offset} : Int)+8 ≤ 0 := by decide +kernel"])
        names.append(f"ReleaseInventory.address{fid}")
    sections.append("end ReleaseInventory")
    return sections,names


def properties(group,row,fid):
    if group=="frame":
        return [f"preserved{fid}",f"closed{fid}"]
    if group=="units":
        return [f"preserves{fid}",f"complete{row['start']}"]
    if group=="sha_fixtures":
        return [f"preserves{fid}"]
    mod=row["name"].split("::")[0]
    if group=="init":
        return [f"preserved_{mod}",f"decoded_{mod}"]
    if group=="final":
        expect=range(1 if mod=="sha2" else 4)
        require([c["tag"] for c in row["cases"]]==list(expect), "incomplete finalization classes")
        return [*(f"protected_{mod}_{tag}" for tag in expect),f"paddingSafe_{mod}"]
    if group=="digest":
        expected={(t,g) for t in range(4) for g in (True,False)} if mod=="sha512" else {(0,True)}
        actual={(c["tag"],c["accepted_width"]) for c in row["cases"]}
        require(actual==expected and len(actual)==len(row["cases"]),"incomplete digest domains")
        return [f"{prefix}_d{fid}_{t}_{int(g)}" for t,g in sorted(actual) for prefix in ("kept","index","mask")]
    if group=="text":
        if row["name"]=="text::empty": return ["protected_publicText","publicTextEveryZero"]
        require(row["name"]=="text::owns_validated_bytes_and_preserves_failures","unknown guarded text fixture")
        return ["protected_fixture","fixtureEveryZero"]
    raise ValueError(f"unexpected proof group {group}")


def one_update(folder,report,row,site,ws,loans):
    start=site["start"]
    stem=f"ShaLoansAt{start}"
    proposal=(folder/(stem+".lean")).read_text()
    require(sha(proposal.encode())==loans["lean_sha256"][stem+".lean"] and
            "def code : Array Nat := "+literal(ws) in proposal, "SHA caller words differ from this release")
    calls=[s for s in report["sites"] if s["caller"]==row["routine"]]
    require(len(calls)==1,"expected one compressor call per SHA update")
    call=calls[0]
    require(call["guard_offset_from_entry_sp"]==site["fp_offset"]-site["frameDepth"],"update guard offset mismatch")
    lookup=[f"guarded{call['pc']}","indexedGuard","indirectStoreInventory",
            *(f"contextGuard{c['pc']}" for c in row["context_stores"])]
    text=(folder/f"GuardShaAt{start}.lean").read_text()
    # The input report has no generated module hash for this proof. Reconstruct precisely
    # the evidence from the linked routine and match the emitted module byte for byte.
    expected=[f"import {stem}", "import GuardShaModel", "open Norito.Native.ShaLoans Norito.Release.GuardSha",
              "set_option maxRecDepth 524288","set_option maxHeartbeats 0",sha_proof.call_proof(call,site)]
    code,recovered=sha_proof.update_proofs(start,ws,site,call)
    require(recovered==row,"unexpected indexed store or context footprint")
    expected.extend(code)
    if row["routine"]=="sha2::update": expected.append(sha_proof.overlap_control(call,site)[0])
    require("\n".join(expected)+"\n"==text,"SHA update proof source does not match decoded words")
    return body(proposal)+"\n"+body(text),lookup


def run(image,core,out,groups):
    t0=time.monotonic()
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    require(set(groups)==set(GROUPS),"missing or unexpected guard proof group")
    folders={k:Path(p).resolve() for k,p in groups.items()}
    image_digest=sha(image.data)
    core_digest=sha(json.dumps(core,sort_keys=True,separators=(",",":")).encode())
    bound,functions,terminal,got=decode_image(image,core)
    common=(HERE/"guard_indirect_package.lean.inc").read_text()
    source=["import Lean","import Std.Tactic","import GuardShaModel","import TextObjectCandidate",
            "import TextFixtureDomains",common,"set_option maxRecDepth 524288","set_option maxHeartbeats 0"]
    stock,inventory_refs=inventory(bound,functions,terminal,got)
    source.extend(stock)
    receipts={}
    claims={}
    consumed={}
    for group,(ns,report_name,filename,hashkey,count) in GROUPS.items():
        folder=folders[group]
        rpt=json.loads((folder/report_name).read_bytes())
        require(rpt["image_sha256"]==image_digest,f"wrong release image for {group}")
        if group=="update":
            loans=json.loads((folder/"composition.json").read_bytes())
            require(loans["image_sha256"]==image_digest and loans["sorted_core_json_sha256"]==core_digest,
                    "incorrect SHA incoming-loan identity")
            records=rpt["updates"]
        else:
            data=(folder/filename).read_bytes()
            require(sha(data)==rpt[hashkey],f"changed {group} source after its image-bound proof")
            source.extend([f"namespace Group{ns}",body(data.decode()),f"end Group{ns}"])
            records=rpt["entries"]
        if group == "frame":
            count += int("frame::streamed_header_uses_the_protocol_payload_limit" in bound)
        if group == "update":
            count += int("sha512::update_prefix" in bound)
        require(len(records)==count, f"incorrect {group} routine count")
        receipts[group]=sha((folder/report_name).read_bytes())
        for entry in records:
            name=entry["routine"] if group=="update" else entry["name"]
            require(name not in consumed and name in bound, f"duplicate or unguarded routine {name}")
            consumed[name]=group
            fid,site,depth=bound[name]
            start=site["start"]
            scope=f"Group{ns}"
            if group=="update":
                scope+=str(start)
                code,local=one_update(folder,rpt,entry,site,functions[start],loans)
                source.extend([f"namespace {scope}",code,f"end {scope}"])
            else:
                offset=entry.get("slot",entry.get("guard",entry.get("guard_offset_from_entry_sp")))
                if offset is None:
                    field="canary_below_entry_sp" if group=="frame" else "guard_below_entry_sp"
                    offset=-entry[field]
                require(offset==site["fp_offset"]-site["frameDepth"] and
                        entry.get("depth",entry.get("frame_depth",entry.get("frame")))==depth and
                        entry.get("start",start)==start,f"{name} proof uses a different guard/frame")
                local=properties(group,entry,fid)
            claims[name]=[scope+"."+sym for sym in local]
    require(consumed.keys()==bound.keys(),"incomplete guarded Core routine coverage")
    source.extend(["namespace Norito.Release.PackageGuard","open Norito.Release.GuardPackage",
                   conjunction("decodedInventory",inventory_refs)])
    entry_claims=[]
    for name,refs in sorted(claims.items(),key=lambda item:bound[item[0]][1]["start"]):
        since=bound[name][1]["start"]
        prop=f"routine{since}"
        source.append(conjunction(prop,refs))
        entry_claims.append("Norito.Release.PackageGuard."+prop)
    source.append(conjunction("allGuardedBodies",["Norito.Release.PackageGuard.decodedInventory",*entry_claims]))
    source.extend(["end Norito.Release.PackageGuard",
                   "run_cmd do", "  for ax in ← Lean.collectAxioms `Norito.Release.PackageGuard.allGuardedBodies do",
                   '    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"'])
    module=out/"PackageGuardBodies.lean"
    module.write_text("\n".join(source)+"\n")
    deps=[out,folders["update"],folders["text"]/"domains",folders["text"]/"object",PIN/".lake/build/lib/lean"]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,deps)))
    subprocess.run(["lean","-j1","-DwarningAsError=true","-R",out,"-o",module.with_suffix(".olean"),module],
                   cwd=PIN,env=env,check=True)
    subprocess.run(["leanchecker",module.stem],cwd=PIN,env=env,check=True)
    report=dict(image_sha256=image_digest,sorted_core_json_sha256=core_digest,
                theorem="Norito.Release.PackageGuard.allGuardedBodies",source_sha256=sha(module.read_bytes()),
                body_claims=sum(map(len,claims.values())),inventory_claims=len(inventory_refs),
                linked_words=sum(map(len,functions.values())),group_reports_sha256=receipts,
                entries=[dict(name=name,group=consumed[name],claims=claims[name],
                              start=site["start"],save=site["save"],check=site["checkAt"],failure=site["failure"])
                         for name,(_,site,_) in sorted(bound.items(),key=lambda p:p[1][1]["start"])],
                elapsed_seconds=round(time.monotonic()-t0,2),
                meaning="Conjunction of the original body/footprint statements, preserving each theorem's stack, loan, ABI and instruction-model hypotheses.")
    write_json(out/"package-guards.json",report)
    return report


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out"):
        cli.add_argument(k,type=Path)
    for k in GROUPS:
        cli.add_argument("--"+k.replace("_","-"),type=Path,required=True)
    a=cli.parse_args()
    result=run(Image(a.image),json.loads(a.core.read_bytes()),a.out,{k:getattr(a,k) for k in GROUPS})
    print(f"Verified {len(result['entries'])} guarded routines in {result['elapsed_seconds']}s")
