"""Compare both uninterrupted recordings with the pinned regenerated run."""
import argparse
import hashlib
import json
from pathlib import Path

import integrated_build as joint
import integrated_policy as policy
from open_operands import check, read
from operand_proofs import digest, serialized

REFERENCE = "9a9c7ca0fab1606ef5f2c78f1f8961012f2d57193e02921f87e659d314f780dc"
BUILD = "65ef389e6cfc83afb930f6ea54a6ec6055b803ab57762d7eb9a95280bc0fa2a6"
RECORDERS = {
    "integrated":"bcd954a3055ba6568d310a212ba54f725af62387272cde9979ce20f741984601",
    "constraint-policy":"f6f7eb80dddc4e94b0211b65af2615640a4a481148846574c4a6020938283b9c",
}
REPORT = "d209fb01c9589316ad0c7ea58b3aea5913ec897048bbb495414b9f9ef50d49f8"


def pretty(data):
    return (json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()


def expected(packet):
    root = packet/"native/continuous"
    ref = json.loads(read(root/"report.json",1<<20,REFERENCE))
    inputs = json.loads(read(root/"build.json",1<<20,BUILD))["inputs"]
    del inputs["armv9.c"]
    items = {}
    for name,profile in [("integrated",joint),("constraint-policy",policy)]:
        params = dict(profile=name,model_sha256=profile.MODEL,object_sha256=profile.OBJECT,
                      runtime_sources=joint.RUNTIME)
        info = dict(inputs=inputs|{"armv9.o":profile.OBJECT,"sail.c":joint.RUNTIME["sail.c"]},
                    exe=RECORDERS[name],model=profile.MODEL)
        items[name+"-build.json"] = pretty(info)
        items[name+"-report.json"] = pretty(ref|params)

    observation, = ref["observations"]
    steps = offset = 0
    for i,segment in enumerate(ref["matched_packets"]):
        check((i,offset)==(segment["index"],segment["offset"]),"missing packet interval")
        steps += segment["steps"]
        offset += segment["size"]
    check(len(ref["visible"])==len(ref["matched_packets"])==33 and ref["uninterrupted"] and
          steps==ref["steps"]==20069979 and ref["samples"]==steps+1 and
          offset==ref["packet_bytes"]==1303714456 and observation["final"]=="RET" and
          ref["full_schedule"] and ref["final_pc"]==0x340000000,"wrong reference")
    files = {"instructions.bin":ref["packet_reference_sha256"],
             "opening.bin":"4b6c0303b5f1e3f0e0487684b387a72c472fcf3412ec682460bc686c6cf6204a",
             "steps.log":"0e762837b309b360e864b3a5e7e928724d720657b01e0a852b78882ccf6c3f52",
             "bank.bin":observation["bank_sha256"],"control.bin":observation["control_sha256"],
             "branches.bin":observation["branch_sha256"]}
    for i,item in enumerate(ref["visible"]):
        check(item["index"]==i,"unordered segment")
        for name,key in [("out","response"),("pc.bin","pc"),("memory.bin","memory")]:
            files[f"{i}/{name}"] = item[key]
    items["streams.json"] = serialized(files)
    items["report.json"] = serialized(dict(reference=REFERENCE,profiles=[joint.REPORT,policy.REPORT],
        files={k:digest(v) for k,v in items.items()},streams=len(files),perRun=steps,packetBytes=offset))
    return items


def recording(root,items,name):
    for key in ("build.json","report.json"):
        check(read(root/key,1<<20)==items[name+"-"+key],"wrong "+name+" "+key)
    folder = root/"run"
    files = json.loads(items["streams.json"])
    check(not folder.is_symlink() and
          {str(p.relative_to(folder)) for p in folder.rglob("*") if not p.is_dir()}==files.keys(),
          "wrong recording inventory")
    for path,pin in files.items():
        p = folder/path
        check(p.is_file() and not p.is_symlink() and p.stat().st_size<=1303714456,"bad stream")
        with p.open("rb") as f:
            check(hashlib.file_digest(f,"sha256").hexdigest()==pin,"wrong "+name+" "+path)
    print("Checked",len(files),"recorded streams for",name,flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--records",type=Path,help="parent of retail and policy-retail")
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    items = expected(a.packet)
    pin = digest(items["report.json"])
    print("Continuous reference",pin,flush=True)
    check(pin==REPORT,"changed observation report")
    if a.records:
        recording(a.records/"retail",items,"integrated")
        recording(a.records/"policy-retail",items,"constraint-policy")
    if a.out:
        check(a.records,"fresh comparison needs both sets of --records")
        a.out.mkdir()
        for k,v in items.items():
            (a.out/k).write_bytes(v)
    else:
        check({p.name for p in a.archive.iterdir()}==items.keys(),"wrong report inventory")
        for k,v in items.items():
            check(read(a.archive/k,1<<20)==v,"changed "+k)


if __name__=="__main__":
    main()
