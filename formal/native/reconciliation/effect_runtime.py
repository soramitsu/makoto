"""Bind word masks and MOPS cutoff observations to the projected programs."""
import json
import sys

import effect_graph as graph
import operand_proofs as proof
from open_operands import abi,check,dims,read

REPORT = "ca8c55ec261c20afb62b8a327b1de36ddeb53c4ad74e61b6fb658f05793f8edb"
IMPORTS = "import EffectRuntimeRows\nopen NiuePay.EffectRuntime NiuePay.EffectProgram"
FALSE = [
    "indices true 1 0 = [1]",
    "next 13 0 < 13",
    "next (-4) 1 = -5",
    "applyOp .add (65535#16) 1 = 65535",
    "applyOp .sub (0#32) 1 = 0",
    "applyOp .inv (0#56) 0 = 0",
    "cutoff = 275",
]

WIDTH_REPORT = "43f846a2ab0ef572ab74ee77d3fcd72595621af08a93f35d3b18f7151321088b"
WIDTH_IMPORTS = "import EffectWidthRows\nopen NiuePay.EffectWidths"
NEGATIVE = ["fits (8,64) = true","fits (64,8) = true","fits (65,65) = true",
            "fits (16,32) = true","fits (0,1) = true"]

def word_check(mode,packet):
    template = proof.HERE/"word_checks"/(mode.capitalize()+".lean.in")
    raw = proof.run_checker("reconciliation/word_checks",[mode],
                            [proof.serialized(packet),template.read_bytes()])
    header,source = raw.decode().split("\n",1)
    return json.loads(header),source


def limits(a):
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(tree,"new")[0]["inputs"])
    stubs = read(tree/"src/stubs.sail",12<<20,pins["src/stubs.sail"]).decode()
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    choices = {k:model[spans[k]].decode() for k in ("zCPYSizzeChoice","zSETSizzeChoice")}
    accepted = proof.run_checker("reconciliation/word_checks",["choices"],
                                 [proof.serialized([stubs,choices])])
    check(accepted==b"true","unexpected size choice")
    return choices


def main():
    a = proof.options(__doc__,["packet","arm","inner","values"])
    _,data = dims.pinned(a.values,graph.VALUE_REPORT)
    sigs,_,texts,bodies = graph.inputs(a)
    targets = sorted(json.loads(data["targets.json"]))
    widths = json.loads(data["widths.json"])
    actions = json.loads(data["actions.json"])
    inputs = [[k,sigs[k],texts[k],bodies[k]] for k in targets]
    (cutoff,masks,rows,metrics),source = word_check("runtime",
        [sorted(widths.items()),actions,inputs])
    check((len(masks),metrics["named"],metrics["typed"])==(353,4346,2249),"coverage")
    tables = dict(masks=masks,conversions=rows,zero=limits(a))
    files = dict(EffectProgram=data["EffectProgram.lean"].decode(),
                 EffectRuntime=(proof.HERE/"EffectRuntime.lean").read_text(),
                 EffectRuntimeRows=source)
    report = dict(model=abi.dec.MODEL,values=graph.VALUE_REPORT,masks=len(masks),cutoff=cutoff,
                  counts=metrics,mutations=metrics["typed"]+2)
    print(report,flush=True)
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


def widths():
    a = proof.options("Check the producers of fixed-width conversions.",["packet","arm","inner","values","runtime"])
    _,val = dims.pinned(a.values,graph.VALUE_REPORT)
    _,run = dims.pinned(a.runtime,REPORT)
    sigs,_,texts,bodies = graph.inputs(a)
    programs = json.loads(val["targets.json"])
    inputs = [[k,sigs[k],texts[k],bodies[k],graph.body(bodies[k],True),programs[k]]
              for k in sorted(programs)]
    (traces,contracts,fields,count,total),source = word_check("widths",inputs)
    check(total==4582 and count["guarded"]==2,"explicit conversion coverage")
    report = dict(values=graph.VALUE_REPORT,runtime=REPORT,targets=len(traces),
                  conversions=total,producers=count)
    tables = dict(records=traces,contracts=contracts,fields=fields)
    files = dict(EffectProgram=val["EffectProgram.lean"].decode(),
                 EffectRuntime=run["EffectRuntime.lean"].decode(),EffectWidthRows=source)
    print(len(traces),total,"fixed-width sites",flush=True)
    proof.seal(a,WIDTH_REPORT,files,tables,report,WIDTH_IMPORTS,NEGATIVE)


if __name__=="__main__":
    if sys.argv[1:2]==["--run-widths"]:
        del sys.argv[1]
        widths()
    else:
        main()
