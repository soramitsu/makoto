"""Carry the value theorem through argument supply and caller completion."""
import effect_values
import inner_completion
import inner_invocation as iv
from open_operands import dims,check

REPORT = "56100bce4db2dd57b7f996c674e2dd404ba66da40c7cb6b10e357cb7cdbc8d8a"
PINS = dict(completion=inner_completion.REPORT,values=effect_values.REPORT)
IMPORTS = "import EffectExecution\nopen NiuePay"
FALSE = inner_completion.FALSE + [
    "EffectProgram.indices true 3 1 = [3,2,1]",
    "EffectProgram.indices false 3 1 = [3,2]",
]


def sources(a):
    files = {}
    for k,pin in PINS.items():
        _,parent = dims.pinned(a.inner/k if k=="completion" else a.values,pin)
        for name,blob in parent.items():
            if name.endswith(".lean"):
                check(name[:-5] not in files,"duplicate parent "+name)
                files[name[:-5]] = blob.decode()
    files["EffectExecution"] = (iv.proof.HERE/"EffectExecution.lean").read_text()
    return files


def main():
    a = iv.options(__doc__,["inner","values"])
    iv.replay(a,sources,PINS,REPORT,IMPORTS,FALSE,"Execution")


if __name__=="__main__":
    main()
