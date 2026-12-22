"""Recompile the complete decoder and execution proof with key-specific replies."""
import argparse
from pathlib import Path
import re

import effect_lookup as parent
import integrated_policy as policy
import operand_proofs as proof
from open_operands import abi, check, dims

REPORT = "ea312128e4905f73f4a44dff517ada2d04a4f4b75fc5fa620cf6b27e66c20c16"
IMPORTS = "import IntegratedBridge\n"+parent.IMPORTS+"""
open NiuePay.ExecutionReplies NiuePay.IntegratedMachine
open NiuePay.InnerObserve"""
FALSE = parent.FALSE+[
    "within true 3 2 = true","within false 2 3 = true","within false 0 0 = false",
    "next true (-1) = -2","next false 1 = 2",
    'fromC.constraints.lookup "zUnpredictable_LDPOVERLAP" = some 0',
    'fromC.constraints.lookup "zUnpredictable_WBOVERLAPST" = some 2',
    'NiuePay.InnerObserve.table.constants.lookup "zUnpredictable_MOPSOVERLAP31" = some 0',
]


def modules(packet,arm,effects):
    _,data = dims.pinned(effects/"lookup",parent.REPORT)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==89,"lookup modules")
    model,_,_,rules = policy.inputs(packet,arm)
    _,code = policy.source(packet)
    values = abi.compare_enum("Constraint",code,model.decode())
    seen = {}
    for name,count in (("ObservationRows",7),("ExecutionRepliesRows",10)):
        rows = []
        def resolve(m):
            key = m[1]
            value = values.index(rules.get(key,policy.FALLBACK))
            rows.append((key,value))
            return f'("z{key}",{value})'
        files[name] = re.sub(r'\("z(Unpredictable_\w+)",0\)',resolve,files[name])
        check(len(rows)==count,"wrong read count")
        seen[name] = rows
    decoder = dict(seen["ObservationRows"])
    bank = seen["ExecutionRepliesRows"]
    check(bank[:5]==bank[5:] and len(dict(bank))==5 and dict(bank).items()<=decoder.items()
          and list(decoder.values()).count(2)==6,"inconsistent decoder and execution reads")
    # A single constant is no longer an appropriate witness for all keys.
    name = "ExecutionRepliesRows"
    old = """theorem chosen : ∃ pick : Fin 29, fromC.constraints.all (fun p => p.2 == pick.val) = true := by
  exact ⟨⟨0,by decide⟩,by decide⟩"""
    new = """theorem chosen : fromC.constraints.all (fun p => p.2 < 29) = true ∧
    fromC.constraints.all (fun p => p.2 == 0) = false := by decide"""
    check(files[name].count(old)==1,"old choice proof")
    files[name] = files[name].replace(old,new)
    for name in ("IntegratedMachine","IntegratedDispatch","IntegratedBridge"):
        files[name] = (proof.HERE/(name+".lean")).read_text()
    return files,dict(replies=seen),dict(parent=parent.REPORT,policy=policy.REPORT,decoders=3909,
        calls=11235,targets=2573,modules=len(files))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","effects","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name!="lean-bin")
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    proof.seal(a,REPORT,*modules(a.packet,a.arm,a.effects),IMPORTS,FALSE)


if __name__=="__main__":
    main()
