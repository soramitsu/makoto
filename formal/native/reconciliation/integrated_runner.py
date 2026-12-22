"""Rebuild the independent Lean instruction runner for the two new recordings."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import integrated_observations as observations
from open_operands import base, check, read
from operand_proofs import digest, serialized

HERE = Path(__file__).resolve().parent
NATIVE = ("RetailDecode","RetailDelta","RetailBytes","RetailBackend","RetailRunner")
SCHEDULE = "82f0dd9c97d11adbd4190adeb2efcf926b1ddab62d2d1fbebe24f59bc74e8866"
REPORT = "408fa6303f1248a1e9553d000bdd8bc26afa01c07fbb129c8389d20d04af19da"


def schedule(root):
    data = bytearray()
    for i in range(33):
        d = root/"run"/str(i)
        raw = read(d/"out",64<<20)
        pc = read(d/"pc.bin",8<<20)
        check(len(raw)>=4992 and int.from_bytes(raw[8:16],"little")*4==len(pc),"boundary")
        data.extend(raw[8:16])
        data.extend(pc)
        data.extend(raw[16:4992])
    check(digest(data)==SCHEDULE,"wrong replay history")
    return data


def execute(lean,records,boot,expected,sources):
    # Only fresh execution imports the earlier native toolchain and dependencies.
    import step_replay as replay
    check(tuple(replay.NATIVE)==NATIVE and replay.BOOT==digest(boot),"runner identity")
    with TemporaryDirectory() as tmp:
        parent = Path(tmp)
        out = parent/"lean"
        logs = base.dispatch_audit.replay({k:v.decode() for k,v in sources.items()},out,lean.resolve(),1)
        # Prior modules use fully qualified names in the seven print commands.
        prints = {k:v.decode().replace("#print axioms NiuePay."+k+".","#print axioms ")
                  for k,v in sources.items()}
        check(base.dispatch_audit.verified(prints,logs)==7,"unexpected Lean dependency list")
        runner = replay.compile_runner(lean,out,sources)
        result = {}
        for label in ("retail","policy-retail"):
            scratch = parent/label
            scratch.mkdir()
            root = records/label/"run"
            answer = replay.native(runner,root,scratch,boot,expected)
            check(read(scratch/"schedule",82<<20)==schedule(records/label),"schedule mismatch")
            controls = replay.mutations(runner,root,scratch)
            result[label] = dict(execution=answer,controls=controls)
            print(label,answer["steps"],"steps,",len(controls),"damaged streams rejected",flush=True)
        return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","records","request","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name=="packet")
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    expected = observations.expected(a.packet)
    check(digest(expected["report.json"])==observations.REPORT,"wrong integrated ledgers")
    ref = json.loads(expected["integrated-report.json"])
    sources = {k:read(HERE/(k+".lean"),1<<20) for k in NATIVE}
    if a.records:
        observations.recording(a.records/"retail",expected,"integrated")
        observations.recording(a.records/"policy-retail",expected,"constraint-policy")
    if a.out:
        check(a.request and a.lean_bin and a.records,"need --request, --lean-bin and --records")
        request = read(a.request,51<<20,ref["boot_sha256"])
        results = execute(a.lean_bin,a.records,request,ref["result"],sources)
    else:
        check(not a.lean_bin and not a.request,"archive mode does not run the native interpreter")
        request = read(a.archive/"request",51<<20,ref["boot_sha256"])
        results = json.loads(read(a.archive/"report.json",1<<20,REPORT))["runs"]
        if a.records:
            for label in ("retail","policy-retail"):
                schedule(a.records/label)
    check(results.keys()=={"retail","policy-retail"} and
          results["retail"]==results["policy-retail"],"replay disagreement")
    run = results["retail"]
    check(len(run["controls"])==20 and len(bytes.fromhex(ref["result"]))==96 and
          run["execution"]==dict(pc=ref["final_pc"],steps=ref["steps"],reads=50923864,
          writes=418392,fetches=80279916,table_bytes=217952040,changed_slots=18993364,
          result=ref["result"],schedule_sha256=SCHEDULE,instruction_bytes=ref["packet_bytes"]),
          "execution mismatch")
    report = serialized(dict(observations=observations.REPORT,request=digest(request),
        sources={k:digest(v) for k,v in sources.items()},runs=results))
    print("Independent execution",digest(report),flush=True)
    check(digest(report)==REPORT,"different independent replay")
    if a.out:
        a.out.mkdir()
        (a.out/"request").write_bytes(request)
        (a.out/"report.json").write_bytes(report)
    else:
        check(set(p.name for p in a.archive.iterdir())=={"report.json","request"} and
              read(a.archive/"report.json",1<<20)==report,"runner archive drift")


if __name__=="__main__":
    main()
