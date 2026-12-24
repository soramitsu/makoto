"""Resolve every decoder to an effect proof and restrict ABI laws to reached arguments."""
import json

import effect_execution
import effect_values
import inner_invocation as iv
import inner_join
from open_operands import dims, check

REPORT = "206d5451639edc9a0b02ebbdb1bd555d549aac3eed2afb99e98be1408b0e05a8"
PINS = dict(execution=effect_execution.REPORT,values=effect_values.REPORT,join=inner_join.REPORT)
IMPORTS = "import EffectLookupRows\nopen NiuePay.EffectLookup"
FALSE = ["resolve (.prior 64) = some (204,\"zexecute_CNTB_R_S__\")",
         "resolve (.prior 0) = some (205,\"zexecute_CNTB_R_S__\")",
         "resolve (.value 0 0 0) = none",
         "resolve (.value 0 0 1) = resolve (.value 0 0 0)"]


def generate(headers,targets):
    pos = {name:divmod(i,48) for i,name in enumerate(sorted(targets))}
    check(len(pos)==2509 and len(headers)==3909,"different populations")
    refs,groups,covered = [],0,0
    for j,(_,name,_,calls,_,_) in enumerate(headers):
        if name in pos:
            i,k = pos[name]
            refs.append(f".value {j} {i} {k}")
            covered += calls
        else:
            refs.append(f".prior {groups}")
            groups += 1
    check((groups,covered)==(64,11059),"decoder split")
    pages = []
    body = []
    for i in range(0,len(refs),64):
        pages.append(f"r{i}")
        body.append(f"def r{i} : List Ref := ["+",".join(refs[i:i+64])+"]")
    body.append("def table := ["+",".join(pages)+"].flatten")
    return """import EffectLookup
namespace NiuePay.EffectLookup
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section
"""+"\n".join(body)+"""

theorem covered : table.map resolve = expected := by rfl
theorem priorCount : (table.filter (fun r => match r with
    | .prior _ => true
    | _ => false)).length = 64 := by rfl

theorem lookup (j : Fin 3909) :
    Prior j ∨ ∃ p, ((InnerChain.decoder j).target,p) ∈ EffectProgram.batches.flatten :=
  selectRow table covered j

def dispatch {α : Type} := @selected α table covered

#print axioms covered
#print axioms priorCount
#print axioms lookup
#print axioms dispatch
end
end NiuePay.EffectLookup
"""


def sources(a):
    _,parent = dims.pinned(a.execution,PINS["execution"])
    _,join = dims.pinned(a.inner/"join",PINS["join"])
    _,values = dims.pinned(a.values,PINS["values"])
    files = {k[:-5]:v.decode() for k,v in parent.items() if k.endswith(".lean")}
    files["EffectLookup"] = (iv.proof.HERE/"EffectLookup.lean").read_text()
    files["EffectLookupRows"] = generate(json.loads(join["headers.json"]),
                                         json.loads(values["targets.json"]))
    return files


def main():
    a = iv.options(__doc__,["inner","values","execution"])
    iv.replay(a,sources,PINS,REPORT,IMPORTS,FALSE,"Lookup")


if __name__=="__main__":
    main()
