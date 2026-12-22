"""Check the feature-to-execution composition for the count family."""
import argparse
import re
from pathlib import Path

import feature_bank
import inner_chain
import inner_observe
import operand_proofs as proof
from open_operands import abi,check,dims,read

REPORT = "b8bc292e4e107359aa99d26e6bd929fa2766792dda16ece95802abcb9f146cf2"
ENABLE = {"InnerEnable": "1233dc9df9663c3fd8e92d6c777cdf78359997b11eaa695562522f50232d404f", "EnableRows": "f8268f9f853571334323416f9ef35be883226ae584fd8ba3b54037d78c860384"}
IMPORTS = "import InnerSelected\nopen NiuePay.InnerChain NiuePay.InnerSelected"
NEGATIVE = ["which true 2048 = 0","which false 1024 = 3",
            "lengthOf ⟨true,true,512,128⟩ = 128"]


def composition(a):
    files = {}
    for folder,pin in [(a.chain,inner_chain.REPORT),(a.observe,inner_observe.REPORT)]:
        _,data = dims.pinned(folder,pin)
        for name,raw in data.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],raw.decode())==raw.decode(),"module drift")
    for k in ("InnerEnable","EnableRows"):
        files[k] = read(a.enable/(k+".lean"),4<<20,ENABLE[k]).decode()
    files["InnerSelected"] = (proof.HERE/"InnerSelected.lean").read_text()
    tree = a.packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"])
    names,_,_ = feature_bank.source(text)
    summary = {}
    for key,slot in re.findall(r"(\w+) := query b c ⟨(\d+),by decide⟩",files["InnerSelected"]):
        check(names[int(slot)]=="FEAT_"+key.upper(),"feature position")
        summary[key] = int(slot)
    check(len(summary)==4,"missing feature")
    report = dict(chain=inner_chain.REPORT,observe=inner_observe.REPORT,enable=ENABLE,
                  features=summary,groups=64,sites=176)
    return files,report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","chain","observe","enable"):
        p.add_argument("--"+k,type=Path,required=True)
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    args = p.parse_args()
    files,report = composition(args)
    proof.seal(args,REPORT,files,{},report,IMPORTS,NEGATIVE)


if __name__=="__main__":
    main()

