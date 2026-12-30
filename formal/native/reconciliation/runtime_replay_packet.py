"""Seal the replays on the repaired runtime, the mixed helper proofs and the pending word.

  --out      build and run everything here, except the executions of runtime_replay.py,
             whose result files are read from --runs
  --archive  check a sealed folder. Kamotsu checks the pending transcript

The archive replay computes the helper cases, their expected values, the Lean table and
the source scans again. It does not run the C programs or Lean.
"""
import argparse
import gzip
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from integrated_build import Policy as policy
import operand_proofs as proof
import runtime_mixed as mixed
import runtime_repair as repair
import semantics_bits as bits
import integrated_proof as memory
import semantics_ir as ir
from core_binding import checker_path
from operand_proofs import check, read, digest, serialized

HERE = Path(__file__).resolve().parent
CANDIDATE = "e06cd6c1dff1045ad8f76f38a5c2e97c2c78c97eb0480ac94b5c59ae61ed2b93"
REPORT = "1229e55602d89e65fa6b1415572ae47468f51fe450e0c28700374c41ae06cb66"
RUNS = {
    "closure/atomic":"4cb3a0a92e1dd2570e6fd0ff0f76490a05f30fa391c29fa40468915e69cec867",
    "closure/execution":"77a81fe100e2cbda119737137277ff977cc54518d7791c83769f92ceedf7702c",
    "closure/storage":"438a841a91b5d7767a904fe2346698173446ea2f5f14c5925b727b386055e370",
    "closure/vector":"656f2680e91af1217b705e4d8e4ad3040df24ec2d0d16dfd02d6a07a554eff50",
    "concrete/replay":"2a12addcd54bce8cde41d0d68747d0c8d620e0e4bce4b9527d37d734bf68110e",
    "concrete/scalar":"53a3ebddfd1fef4e64e3b468a679e5f66c75ba6f18754f812e1c1efad5913024",
    "concrete/supplement":"15b6e1e547f2c59ebdd07496f219912af5882dae6851c37dea355bc29268b49a",
    "concrete/vector":"6ab70b993411899f70bf8f366b69aa3b8a42ad760e378f45f5526d1103ab7567",
    "integrated/float-trials":"69ee2efafbb4c340877e7f6ef8bcd05374281537394a381be25f2f9e666322c3",
    "integrated/memory":"c15b7a602b8d2a19fa862cf46a009678521c940fce9a4808e6d8ab613f769fa5",
    "integrated/policy-trials":"782aacc9c83623218152df6a69b9193bd40b4444eb03a470f7f1875c232128ad",
    "integrated/retail":"b2a3db8e3ec0cbb8ed65afaa94ff14a49dbf16d31328ea530b4d928aaaee9eab",
    "integrated/trials":"f2cd8fbfbcc749ba695e6320e16f0e39d2f8d68a7079e37f6f7652d96d5179a2",
}
# The recorded output does not depend on update_fbits. The first four never call it. The atomic
# programs call it once each, in AArch64_GetVARange with a zero bit, and record nothing it affects.
INSENSITIVE = {"integrated/trials lp64","integrated/policy-trials lp64","integrated/policy-trials policy",
               "closure/storage RAM and tag probe","closure/atomic policy object"}
# What the complete output was compared with.
STREAM,TRACE,KEPT = "regenerated output stream with the recorded digest","digest of each state trace","recorded files"
BASIS = {"integrated/trials":STREAM,"integrated/policy-trials":STREAM,"integrated/float-trials":TRACE,
         "closure/vector":TRACE,"concrete/vector":TRACE,"integrated/memory":KEPT,"closure/storage":KEPT,
         "concrete/replay":KEPT,"concrete/supplement":KEPT,"concrete/scalar":KEPT,
         "integrated/retail":"digest of each of the 103 output files",
         "closure/execution":"digest of the register bank and recorded files",
         "closure/atomic":"digest of the register bank and recorded files"}
NOT_REPEATED = {
    "Sail interpreter comparisons of every set":"needs the Sail compiler. Equal C output carries the recorded comparison over",
    "integrated/runner, concrete/ram and the Lean replays of closure/storage and concrete/scalar":
        "executes Lean over recorded streams, not C. The streams of the repeated C sets are equal",
    "concrete/vector hardware.bin":"an observation of an Apple processor. It does not use the runtime",
    "integrated/retail schedule":"its derivation needs capstone, z3 and Unicorn. The pinned instruction stream was used",
}
# The issued report predates the migration. Check present sources separately.
READER = "reconciliation/runtime_evidence"
READERS = "3d6329b0c8904ec636739cd50b1fa0bfd324047ffad0eb7487b177b72dcd2348"


def reader_sources():
    raw = read(HERE/"runtime_evidence/readers.json",1<<20,READERS)
    return json.loads(proof.run_checker(READER,["readers"],[raw],trailing=[HERE]))


def pending_observations(work,gmp,model,obj,original,candidate,sail):
    for name,data in (("model",model),("armv9.o",obj),("header",memory.memory_source(model)),("main.c",policy.build.MAIN)):
        (work/name).write_bytes(data)
    for name,files in (("original",original),("candidate",candidate)):
        folder = work/("input-"+name)
        folder.mkdir()
        for path,data in files.items():
            (folder/path).write_bytes(data)
    return json.loads(subprocess.check_output(
        ["sh",HERE/"runtime_evidence/run.sh",checker_path(READER),work,gmp,sail]))


def executions(files):
    """One row for each repeated program set, from the result files of runtime_replay.py."""
    check(files.keys()==RUNS.keys(),"repeated sets "+str(files.keys()^RUNS.keys()))
    rows = {}
    for name,raw in files.items():
        check(digest(raw)==RUNS[name],"different result "+name)
        for part,row in json.loads(raw).items():
            counts = row["update_fbits"]
            check(counts["processes"]>0 and not any(counts[k] for k in ("clears a set bit","bodies differ")),
                  "call on which the two bodies differ "+name)
            # A set that calls the helper and accepts both wrong bodies says nothing about it.
            seen = row["broken"]["detected"] or row.get("inverted",{}).get("detected",False)
            check(seen if name+" "+part not in INSENSITIVE else not seen,"wrong body "+name+" "+part)
            check((counts["calls"]>0)==("inverted" in row or row["broken"]["detected"]),"wrong body runs "+name)
            rows[name+" "+part] = dict(inputs=row["inputs"],cases=row["cases"],comparison="equal",basis=BASIS[name],
                calls=counts["calls"],bodiesDiffer=counts["bodies differ"],clearsSetBit=counts["clears a set bit"],
                processes=counts["processes"],sensitive=seen)
    return rows


def source_controls(model,source):
    """Edits of the inputs that the static steps must refuse."""
    result = []
    def reject(what,message,act):
        try:
            act()
        except ValueError as e:
            check(str(e).startswith(message),f"control {what} failed elsewhere: {e}")
            result.append([what,message])
            return
        check(False,"control accepted "+what)
    reject("other runtime source","transcribed text differs",
           lambda: mixed.transcriptions(model,repair.swap(source.decode(),"  mpz_xor(","  mpz_ior(").encode()))
    reject("unlisted GMP function","GMP functions",lambda: mixed.contracts(repair.swap(model,"mpz_combit(","mpz_other(",2)))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--evidence",type=Path,required=True)
    for name in ("gmp","lean-bin","runs"):
        p.add_argument("--"+name,type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    check(all(bool(a.out)==bool(x) for x in (a.gmp,a.lean_bin,a.runs)),"use --gmp, --lean-bin and --runs with --out")
    sources = reader_sources()
    e = a.evidence
    packet,arm = e/"qualification-sail-20261221",e/"qualification-dispatch-20261221/arm64"
    model,original,_,_ = policy.inputs(packet,arm)
    fixed,_ = bits.repair(original["sail.c"])
    check(digest(fixed)==CANDIDATE,"different candidate runtime")
    candidate = original|{"sail.c":fixed}
    listing = ir.restore(e/"qualification-semantics-20261222/ir/armv9.ll.gz")
    check(digest(listing)==ir.MODULES["armv9.ll"],"model listing")

    files = {k:read(HERE/(k+".lean"),1<<20).decode() for k in mixed.MODULES}
    text = files["RuntimeMixedModel"]+files["RuntimeMixedMore"]
    quoted = mixed.transcriptions(text,fixed)
    check(quoted==mixed.transcriptions(text,original["sail.c"]),"helper changed by the repair")
    contracts = mixed.contracts(text)
    print("shared cells in the generated calls",flush=True)
    shared = mixed.aliases(model)
    check(not any(v["excluded"] for v in shared["helpers"].values()),"call outside a theorem")
    controls = dict(source=source_controls(text,fixed),
                    aliases=mixed.alias_controls(model))
    rows,extra,table = mixed.valid(),mixed.raw(),mixed.table()
    if a.out:
        with TemporaryDirectory() as tmp:
            work,gmp = Path(tmp).resolve(),a.gmp.resolve()
            obj = policy.verify_folder(e/"armv9-policy-20261222",model,original)
            print("pending word",flush=True)
            stopped = pending_observations(work,gmp,model,obj,original,candidate,packet/"inputs/new/arm-v9.4-a/src")
            print("mixed helpers",flush=True)
            seen = mixed.native(work,gmp,obj,candidate,original,memory.memory_source(model,"choices.c.in"))
            exe = work/"mixed/trial"
            compiled = mixed.execute(exe,table)[0]
            check(seen.pop("cases")==mixed.encode(rows) and seen.pop("extra")==mixed.encode(extra),"helper cases")
            print("Lean controls",flush=True)
            controls["lean"] = mixed.lean_controls(work/"mutants",a.lean_bin.resolve(),files)
        output,outside,probe = seen.pop("output"),seen.pop("extraOutput"),seen.pop("probe")
        native = json.loads(serialized(dict(pending=stopped,wrong=seen.pop("wrong"))))
        check(not seen,"unsealed output")
        runs = {k:read(a.runs/(k.replace("/","-")+".json"),1<<20) for k in RUNS}
    else:
        get = lambda k,n=1<<20: read(a.archive/k,n)
        output,outside,compiled = (gzip.decompress(get(k,16<<20)) for k in ("mixed.txt.gz","outside.txt.gz","table.txt.gz"))
        probe,native = get("probe.txt"),json.loads(get("native.json"))
        runs = {k:get(k.replace("/","-")+".json") for k in RUNS}
        controls["lean"] = [[f,kind,name,x,y] for f,name,x,y,kind in mixed.EDITS]
    decoded = mixed.decode(output)
    check(len(decoded)==len(rows)==mixed.CASES*len(mixed.HELPERS),"helper case count")
    check(not mixed.failures(rows,decoded),"helper result differs from the oracle")
    result = mixed.decode(compiled)
    n = len(table)-len(extra)
    check(not mixed.failures(table[:n],result[:n]) and result[n:]==mixed.decode(outside),"Lean table input")
    proof.run_checker(READER,["settle"],[serialized(native["pending"])])
    check(sorted(native["wrong"])==sorted(mixed.WRONG) and
          all(sorted(native["wrong"][k])==v[2] for k,v in mixed.WRONG.items()),"wrong runtime bodies")
    observed = mixed.probe_table(probe)
    check(not any(v["outside"] for v in observed["calls"].values()),"operand outside a precondition")
    files["RuntimeMixedRows"] = mixed.observed(table,result)
    report = dict(model=policy.MODEL,object=policy.OBJECT,originalRuntime=digest(original["sail.c"]),candidateRuntime=CANDIDATE,
        transcriptions=quoted,contracts=contracts,shared=shared,calls=mixed.calls(listing),probe=observed,
        helperCases=len(rows),outsideCases=len(extra),leanRows=len(table),seed=mixed.SEED,
        executions=executions(runs),notRepeated=NOT_REPEATED,sources=sources,
        status="candidate runtime, not the qualified runtime")
    pack = lambda raw: gzip.compress(raw,compresslevel=9,mtime=0)
    proof.seal(a,REPORT,files,dict(controls=controls,native=native),report,mixed.IMPORTS,mixed.FALSE,
        {"mixed.txt.gz":pack(output),"outside.txt.gz":pack(outside),"table.txt.gz":pack(compiled),"probe.txt":probe,
         **{k.replace("/","-")+".json":v for k,v in runs.items()}})


if __name__=="__main__":
    main()
