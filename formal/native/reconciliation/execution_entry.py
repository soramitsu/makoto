#!/usr/bin/env python3
"""Instantiate the ordered call proof with both reconstructed helper interfaces."""
from collections import Counter
import json
from pathlib import Path

import execution_carry
import execution_closure
import execution_condition
import execution_replies
import execution_scalar
import execution_writes
from open_operands import abi,check,dims
import operand_proofs as proof

REPORT = "6984235e250d801d9ec5336805b7789d98a57aff626c519b8c373b1e5ac6539e"
PINS = {name:mod.REPORT for name,mod in [
    ("closure",execution_closure),("condition",execution_condition),
    ("scalar",execution_scalar),("writes",execution_writes),
    ("carry",execution_carry),("replies",execution_replies)]}

NEGATIVE = ["ExecutionReplies.widthIndex 8 = some 0",
            "ExecutionReplies.masks 0 63 0 true 64 = .pair 0 0",
            "ExecutionCarry.index true 4095 = 0",
            "ExecutionCarry.index false 128 = 0",
            "Condition.execute Condition.generated 0 0 = some true",
            "Condition.execute Condition.sail 4 0 = some false"]


def cover(products):
    calls,programs = (products["closure"][k] for k in ["calls","programs"])
    condition = products["condition"]
    carry,other = (set(map(tuple,products[k]["positions"])) for k in ("carry","replies"))
    check(len(carry) == 34 and len(other) == 550 and not carry & other,"reply overlap")
    needs,gated,reads = set(),[],[]
    for k,i,j,x,y,trace,helpers,marks in products["writes"]["bindings"]:
        pos = k,i,j
        check(programs[calls[k][i]][1][j] == "w"+str(trace),"misplaced write")
        keys = set(helpers)-{"ConditionPassed"}
        if keys:
            check((pos in carry) == ("carry" in keys),"wrong reply circuit")
            needs.add(pos)
        if "ConditionPassed" in helpers:
            gated.append([k,i,j])
    check(needs == carry | other and gated == condition["uses"]["bindings"],"reply coverage")
    for k,x,y,trace,n,helpers in products["writes"]["locals"]:
        if helpers:
            check(helpers == ["ConditionPassed"],"uncovered local reply")
            reads.append([k,x,y])
    check(sorted(reads) == sorted(condition["uses"]["locals"]),"local gate")
    special = set()
    for n,shape in enumerate(products["scalar"]["forms"]):
        if "simd_imm" in json.dumps(shape):
            special.add(n)
    check(special == {109},"uncovered vector read")
    vectors = []
    records = []
    kinds = Counter()
    for k,indices in calls.items():
        for i,index in enumerate(indices):
            env,formulas = programs[index]
            flag = k in condition["gates"]
            for j,name in enumerate(formulas):
                pos = k,i,j
                if name == "s109":
                    vectors.append(list(pos))
                if pos in needs or name == "s109":
                    tag = "vector" if name == "s109" else "carry" if pos in carry else "table"
                    records.append([k,i,j,index,name,tag,flag])
                    kinds[tag,flag] += 1
    check(len(vectors) == 5 and len(records) == 589 and len(gated) == 811 and
          len(reads) == 46 and sum(len(calls[k]) for k in condition["gates"]) == 1078,
          "wrong covered families")
    return records,[[tag,flag,n] for (tag,flag),n in sorted(kinds.items())]


def main():
    p = proof.parser(__doc__)
    for k in PINS:
        p.add_argument("--"+k,type=Path,required=True)
    args = p.parse_args()
    _,verified = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    parts,files = {},{}
    for k,expected in PINS.items():
        info,data = dims.pinned(getattr(args,k),expected)
        check(info["model"] == abi.dec.MODEL,"different model")
        parts[k] = {key[:-5]:json.loads(raw) for key,raw in data.items() if key.endswith(".json")}
        for key,raw in data.items():
            if key.endswith(".lean"):
                check(files.setdefault(key[:-5],raw.decode()) == raw.decode(),"conflicting module")
    check(parts["closure"]["calls"].keys() == json.loads(verified["sites.json"]).keys(),
          "unmatched decoder")
    for k in ("DefinedReplies","OperandMachine","OperandEntry"):
        files[k] = (proof.HERE/(k+".lean")).read_text()
    records,kinds = cover(parts)
    report = dict(model=abi.dec.MODEL,parents=PINS,coverage=kinds,positions=len(records),
                  modules=len(files))
    proof.seal(args,REPORT,files,{"uses":records},report,"import OperandEntry\nopen NiuePay\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000",NEGATIVE)
    print("Checked",len(files),"modules, 584 write arguments, 5 vector reads and 1,078 conditional calls.")


if __name__ == "__main__":
    main()
