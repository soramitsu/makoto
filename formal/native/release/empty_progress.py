"""Check the complete register countdown and instruction count of Text's zeroed constructor."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, words
from macho import Image, require
from norito import sha, write_json
from text_object import constructor
from utf8 import Routine
from release.control_bounds import lean_module


def run(image,core,out):
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    fid, = [i for i,f in enumerate(core["fns"]) if f["name"]=={"module":"text","name":"empty"}]
    p,raw=image.core_entries(core)[fid]
    imports,probes=linkage(image)
    layout={}
    constructor(Routine(p,raw),image,imports,probes,layout)
    body=words(raw)
    require(len(body)==54 and layout["times"]==1023, "changed constructor shape")
    encode=lambda xs: "#["+",".join(map(str,sorted(xs)))+"]"
    env="⟨"+",".join(encode(xs) for xs in ([],imports.keys(),[k for k,v in imports.items() if v=="___stack_chk_fail"],probes))+"⟩"
    lean_module(out,"Flow",(HERE.parent/"Flow.lean").read_text())
    lean_module(out,"ControlBounds",(HERE/"ControlBounds.lean.inc").read_text())
    template=(HERE/"EmptyProgress.lean.inc").read_text()
    source=template.replace("IMAGEWORDS","#["+ ",".join(map(str,body))+"]").replace("IMAGEENV",env).replace("ENTRYPC",str(p))
    lean_module(out,"EmptyProgress",source)
    report={"image_sha256":sha(image.data),"entries":{"text::empty":{"pc":p,"loop_iterations":1023,
            "guard_failure_instructions":7203,"instruction_bound_including_ret":7207}},
            "proof_sha256":sha(source.encode()),"domain":"valid indirect Text result and private stack, normal ARM64, returning Darwin stack probe and memcpy"}
    write_json(out/"empty-progress.json",report)
    return report


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out"): parser.add_argument(k,type=Path)
    a=parser.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)["entries"])
