"""Join all five early helper families and both ordered decoder tables."""
import argparse
from pathlib import Path

import inner_chain
import inner_expand
import inner_masks
import inner_system
import operand_proofs as proof
from open_operands import dims,check

REPORT = "1c1eacabba6be541e9d1864b4b5b8d548826c3084226f714ec7c10140b662502"
PARENTS = dict(chain=inner_chain.REPORT,expand=inner_expand.REPORT,
               masks=inner_masks.REPORT,system=inner_system.REPORT)
IMPORTS = "import InnerLocations\nopen NiuePay"
FALSE = ["InnerRequests.sites.length = 87",
         "InnerSystem.access ⟨\"decoder\",\"CheckMOPSEnabled\",0,[]⟩ = true",
         "InnerLocations.known ⟨\"decoder\",\"CheckMOPSEnabled\",0,[.num 1]⟩ = true",
         "InnerLocations.known ⟨\"decoder\",\"Unknown\",0,[]⟩ = true"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in PARENTS:
        p.add_argument("--"+name,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    args = p.parse_args()
    files = {}
    for name,pin in PARENTS.items():
        _,raw = dims.pinned(getattr(args,name),pin)
        for k,v in raw.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"inconsistent "+k)
    for name in ("InnerHandlers","InnerRealized","InnerLocations"):
        check(name not in files,"repeated module")
        files[name] = (proof.HERE/(name+".lean")).read_text()
    report = dict(parents=PARENTS,decoders=3909,helpers=88,arguments=196)
    proof.seal(args,REPORT,files,{},report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
