#!/usr/bin/env python3
"""Check the 2,666 scalar argument positions in the repaired decoder corpus."""
from collections import Counter

import operand_proofs as proof
import scalar_guards as guards
import scalar_inputs as reader
import scalar_terms as terms
from open_operands import abi, base, check, dims

REPORT = "88c432744a9295934c4658e7e57eb2212554ed57c04fe57dacfe5f7b4c66d3d7"

NEGATIVE = [
    "getSigned (2^63) = some (2^63)",
    "pack 6 (123 <<< 2) = 492",
    "setHigh 4 8 4 = 8",
    "replicateBits 3 5 3 = 45",
    "scan true 5 16 0 6 = some 3",
    "scan true 5 0 0 5 = some 5",
    "scan false 4 0 3 5 = some 0",
    "scan false 4 9 3 5 = some 0",
    "((quotient (num 9) (num 2) (by decide)).dst) = some 5",
]


def checked_guard(g,s,c,fields):
    check(fields[g] == {"immh":(19,4),"imm3H":(19,3),"imm5":(16,5)}[g],
          "wrong gated field")
    result = guards.code_guard(g,s,c)
    for left,right in [(s.replace(guards.TEST[g][0],"false"),c),
                       (s,c.replace("have_exception = true;","have_exception = false;"))]:
        try:
            guards.code_guard(g,left,right)
        except ValueError:
            continue
        raise ValueError("accepted changed throw")
    return result


def choice(e,typ,carrier):
    if carrier == "bool":
        check(e == ("bool","false"),"different Boolean choice")
        return "false"
    check(typ in ("bits(1)","bits(5)","bits(32)") and carrier == "uint64_t","choice width")
    width = int(typ[5:-1])
    check(e == (("lit","0b0") if width == 1 else ("bits_zero",width)), "different chosen word")
    return "zero"+str(width)


def check_scalar(packet,arm,root):
    bodies, guards_at, shapes, used, gates = {}, {}, {}, Counter(), Counter()
    slots, rows, choices, locals_ = [], [], [], []
    def inspect(text,model,spans):
        bodies.update(guards.helpers(text,model,spans))
    for k,refs,fields,sail,c,args in reader.inputs(packet,arm,root,inspect):
        bindings = reader.bindings(sail,c,fields,refs)
        for local,(y,a,b) in bindings.items():
            check(a[0] == b[0] == "writes" and len(a) == len(b),"different branches")
            locals_.append([k,local,y,len(a)-1])
        reach = set()
        for i,j,x,y,kind,a,b in refs:
            expr = terms.expand(a,fields,sail)
            typ,carrier = args[j][2:]
            gate = terms.gate(expr)
            gates[gate] += 1
            if gate != "any":
                if k not in guards_at:
                    guards_at[k] = checked_guard(gate,sail.text,c.text,fields)
                check(guards_at[k][0] == gate,"multiple domains")
            used.update({e[0] for e in terms.walk(expr)})
            for e in terms.walk(expr):
                if e[0] == "pick":
                    reach.add(e[1])
                    check(len(e)-2 == len(bindings[e[1]][1])-1,"wrong selector range")
            if sail.bindings.get(x) == ["undefined"] or x in sail.initial:
                choices.append([k,i,j,choice(expr,typ,carrier)])
            shape = shapes.setdefault((expr,typ,carrier),len(shapes))
            slots.append([k,i,j])
            rows.append([k,i,j,shape,gate,x,y])
        check(reach == bindings.keys(),"unresolved local")
    check(len(slots) == len(set(map(tuple,slots))) == 2666 and len(shapes) == 201 and
          len(locals_) == 576 and len(guards_at) == 40 and len(choices) == 23 and
          gates == dict(any=2539,immh=99,imm5=26,imm3H=2),"scalar coverage")
    tables = dict(positions=slots,forms=list(shapes),instances=rows,guards=guards_at,
                  choices=choices,locals=sorted(locals_))
    report = dict(positions=len(slots),decoders=len(set(k for k,_,_ in slots)),
                  calls=len({(k,i) for k,i,_ in slots}),shapes=len(shapes),operations=used,
                  locals=len(locals_),gates=gates,guard_sites=len(guards_at),bodies=bodies,
                  mutations=2*len(guards_at)+len(bodies),initial_choices=Counter(z[-1] for z in choices),
                  model=abi.dec.MODEL,signatures=abi.REPORT,operands=base.REPORT,dimensions=dims.REPORT,
                  runtime=base.values.runtime(packet))
    return report,tables,terms.source(list(shapes))


def main():
    args = proof.parser(__doc__).parse_args()
    report,tables,src = check_scalar(args.packet,args.arm,args.root)
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in
             ("ExecutionOperands","ScalarValues","ScalarWords","ScalarScan","ScalarChecked")}
    _,parent = dims.pinned(args.root/"execution-operands",base.REPORT)
    check(files["ExecutionOperands"].encode() == parent["ExecutionOperands.lean"],"parent module")
    files["ScalarCorpus"] = src
    proof.seal(args,REPORT,files,tables,report,
               "import ScalarChecked\nopen NiuePay.Scalar NiuePay.ExecutionOperands",NEGATIVE)
    print("Checked 2,666 positions, 201 typed expressions, 576 local selectors and 40 immediate tests.")


if __name__ == "__main__":
    main()
