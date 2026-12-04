"""Reject an insufficient instruction budget and an infinite loop on a valid two-byte store."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flow import words
from macho import Image
from release.scalar_progress import obligation
from release.checksum_domains import lean


def check(image, core, out):
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    fid, (pc, data) = next((i, entry) for i,entry in image.core_entries(core).items()
                          if core["fns"][i]["name"] == {"module":"payload","name":"write_word"})
    raw = words(data)
    i, = [j for j,w in enumerate(raw) if w==0x54ffffa1]
    raw[i]=0x54000001
    mutant=b"".join(w.to_bytes(4,"little") for w in raw)
    values = {"a0len":8, "a1":0, "a2":2, "a3":255, "observe":0, **{f"flag{j}":0 for j in range(4)}}
    for label, body, limit, returns in (
        ("original",data,None,True), ("too-small",data,1,False), ("self-branch",mutant,None,False)
    ):
        source,_=obligation(image, core, fid, pc, body, bound=limit, witness=(values,returns))
        lean(out/label, "ProgressWitness", source)
    print("Two-byte store accepted on the original and rejected on the one-instruction budget and self-branch")



if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    a=parser.parse_args()
    check(Image(a.image),json.loads(a.core.read_bytes()),a.out)
