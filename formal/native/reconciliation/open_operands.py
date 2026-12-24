"""Read the exact complement of the operand and dimension proofs."""
import json
from pathlib import Path

import execution_dimensions as dims

check, read = dims.check, dims.read
base = dims.parent
abi = base.abi
SCALAR = frozenset("sub div ne shl and id add unsigned zero_extend or sign_extend lsl "
                   "not eq concat bits_zero lit mul mod slice repeat bool".split())
HELPER = frozenset("round_mode undefined rounding simd_imm asl reg_shift reg_extend decode_shift "
                   "a32_imm vfp_imm t32_imm undefined_enum fp_rm carry".split())


def family(op):
    if op == "writes":
        return "writes"
    if op in HELPER:
        return "helpers"
    check(op in SCALAR,"unclassified operation "+op)
    return "scalar"


def read_open(arm,root):
    """Returns (decoder, zero-based call, zero-based position, x, y, kind, Sail, C)."""
    arm,root = Path(arm),Path(root)
    sig,source = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    ops,proof = dims.pinned(root/"execution-operands",base.REPORT)
    dim,supplement = dims.pinned(root/"execution-dimensions",dims.REPORT)
    check(dim["model"] == ops["model"] == sig["model"] == abi.dec.MODEL and
          dim["signatures"] == ops["signatures"] == abi.REPORT and
          dim["operands"] == base.REPORT,"different parent identity")
    sites = json.loads(source["sites.json"])
    pos = json.loads(proof["positions.json"])
    named = json.loads(proof["named.json"])
    anonymous = json.loads(proof["anonymous.json"])
    sizes = json.loads(supplement["dimensions.json"])
    anon = {(k,r["call"],r["slot"]):(r["source"],r["source_tree"],r["c_tree"])
            for k,records in anonymous.items() for r in records}
    check(len(anon) == 2976 and sites.keys() == pos["calls"].keys(),"operand inventory")
    positions = []
    earlier = []
    for k,shapes in pos["calls"].items():
        for i,(sh,call) in enumerate(zip(shapes,sites[k]["calls"],strict=True)):
            xs,ys,kinds = call
            row = pos["rows"][sh]
            if not xs:
                check(row == [["unit"]],"wrong unit call")
                continue
            for j,(atom,x,y,kind) in enumerate(zip(row,xs,ys,kinds,strict=True)):
                if atom != ["other"]:
                    continue
                if kind.startswith("dimension_"):
                    check(j == 1 and sizes[k]["parent_shapes"][i] == sh,"unbound dimension")
                    earlier.append((k,i))
                    continue
                if kind == "anonymous":
                    origin,a,b = anon[k,i,y]
                else:
                    check(kind in ("name","shadow"),"unexpected open position")
                    origin,a,b = named[k][y]
                check(x == origin,"operand name")
                positions.append((k,i,j,x,y,kind,a,b))
    check(len(earlier) == 195 and set(earlier) == {(k,i) for k in sizes for i in range(5)}
          and len(positions) == 5848 and len({z[:2] for z in positions}) == 2901,
          "wrong complement")
    return positions
