"""Bind the eleven normal MemAtomic alternatives and their sparse RAM effects."""
import argparse
from pathlib import Path
import re

import integrated_policy as policy
from operand_proofs import check, seal, digest, HERE

REPORT = "861d5a443e391f9120a4e559c30a2899bae4607fc288a4e849011791f60bbb40"
MODULES = ("ConcreteRam", "ConcreteRamRead", "ConcreteRamWrite", "ConcreteRamBlocks",
           "ClosureStorage", "ClosureEffects")
SAIL = {
    "oldvalue + operand": "plus",
    "oldvalue & not_vec(operand)": "clear",
    "EOR(oldvalue, operand)": "xor",
    "oldvalue | operand": "ior",
    "operand": "swap",
    "operand; cmpfail = cmpoperand != oldvalue": "compare",
    **{f"{op}({sign}Int(oldvalue), {sign}Int(operand))['size - 1 .. 0]": sign.lower()+op
       for op in ("Max", "Min") for sign in ("S", "U")},
}


def extract(s, c):
    sail = {}
    for k, value in re.findall(r"MemAtomicOp_(\w+) => \{\s*newvalue = ([^}]+)\}", s):
        text = " ".join(value.split())
        check(text in SAIL and k not in sail, "unrecognized Sail arm")
        sail[k] = SAIL[text]
    check(len(sail) == 11 and s.count("PhysMemRead(") == s.count("PhysMemWrite(") == 1,
          "Sail arm count or memory calls")
    check(s.count("if not_bool(cmpfail) then {") == 1 and
          s.index("PhysMemRead(") < s.index("match accdesc.modop") < s.index("if not_bool(cmpfail)") <
          s.index("PhysMemWrite(") < s.index("return(oldvalue)") and
          s.count("BigEndianReverse(") == 2, "Sail sequencing")
    out = {}
    guards = list(re.finditer(r"if \(\(zMemAtomicOp_(\w+) != zgaz315063\)\) goto (case_\d+);", c))
    for g in guards:
        k, label = g.groups()
        raw = c[g.end():c.index(label+": ;", g.end())]
        check(raw.count("goto finish_match_14553;") == 1 and k not in out, "C switch")
        calls = re.findall(r"(add_bits|xor_bits|or_bits|and_bits)\(&zghz313791, zghz313796, (\w+)\);", raw)
        if calls:
            (f, rhs), = calls
            if f == "and_bits":
                check(f"not_bits(&{rhs}, zoperand);" in raw, "not operand")
                out[k] = "clear"
            else:
                check(rhs == "zoperand", "arithmetic operand")
                out[k] = {"add_bits": "plus", "xor_bits": "xor", "or_bits": "ior"}[f]
        elif "zinteger_subrange" in raw:
            (sign, x), (other, y) = re.findall(r"sail_(signed|unsigned)\(&(\w+), (?:zghz313796|zoperand)\);", raw)
            check(sign == other and f"&{x}, zghz313796" in raw and f"&{y}, zoperand" in raw,
                  "extremum operands")
            (op, tmp), = re.findall(r"(max|min)_int\(&(\w+), "+x+", "+y+r"\);", raw)
            check(f"zinteger_subrange(&zghz313791, {tmp}," in raw and "length_lbits(" in raw
                  and "INT64_C(1)" in raw and "sub_int(" in raw and "INT64_C(0)" in raw,
                  "truncation")
            out[k] = sign[0]+op.title()
        else:
            check("COPY(lbits)(&zghz313791, zoperand);" in raw, "transfer operand")
            out[k] = "compare" if "zcmpfail = neq_bits(zcmpoperand, zghz313796);" in raw else "swap"
    check(sail == out and c.count("zcmpfail =") == 3 and c.count("zPhysMemWrite(") == 1
          and c.count("zPhysMemRead(") == 1 and c.count("zreverse_endianness(") == 2,
          "different arm semantics")
    order = ["zPhysMemRead(", "zreverse_endianness(", "COPY(lbits)(&zghz313796, zghz313792);",
             "zcmpfail = false;", "finish_match_14553: ;", "zgaz315094 = not(zcmpfail);",
             "if (zgaz315094) {", "zreverse_endianness(&zghz313791, zghz313791);",
             "zPhysMemWrite(zghz313794, zghz313790, zghz313793, zgaz315098, zghz313791);",
             "COPY(lbits)((*(&zcbz32680)), zghz313796);"]
    check([c.index(k) for k in order] == sorted(c.index(k) for k in order), "generated effect order")
    return {"sail": sail, "c": out}


def binding(t):
    def arms(side):
        return "".join(f"  | .{k} => .{v}\n" for k, v in t[side].items())
    return ("import ClosureEffects\nnamespace NiuePay.ClosureAtomic\n"
            "inductive Op where\n  | " + " | ".join(t["sail"]) + "\n"
            "inductive Prim where\n  | " + " | ".join(sorted(set(t["sail"].values()))) +
            "\n  deriving DecidableEq\n\ndef sailOp : Op → Prim\n"+arms("sail")+
            "\ndef cOp : Op → Prim\n"+arms("c")+
            "\ntheorem binding (op : Op) : cOp op = sailOp op := by cases op <;> rfl\n"
            "#print axioms binding\nend NiuePay.ClosureAtomic\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("packet", "arm", "lean-bin"):
        parser.add_argument("--"+k, type=Path, required=k != "lean-bin")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--out", type=Path)
    a = parser.parse_args()
    model = policy.inputs(a.packet, a.arm)[0]
    text = policy.source(a.packet)[1]
    sail = text[text.index("function MemAtomic ("):text.index("val IsD128Enabled :")]
    c = b"\n".join(model.splitlines()[267649:268125]).decode()
    table = extract(sail, c)
    for s1, c1 in [(sail.replace("oldvalue + operand", "oldvalue | operand"), c),
                   (sail, c.replace("not(zcmpfail)", "zcmpfail")),
                   (sail, c.replace("min_int(", "max_int(")),
                   (sail, c.replace("neq_bits(", "eq_bits("))]:
        try:
            extract(s1, c1)
        except (ValueError, SystemExit):
            continue
        raise ValueError("accepted mutation")
    files = {k: (HERE/(k+".lean")).read_text() for k in MODULES}
    files["ClosureAtomicCases"] = binding(table)
    files["ClosureAtomic"] = (HERE/"ClosureAtomic.lean").read_text()
    report = dict(model=policy.MODEL, sail=digest(sail.encode()), generated=digest(c.encode()),
                  cases=len(table["c"]), sourceMutations=4)
    seal(a, REPORT, files, {"operations": table}, report,
         "import ClosureAtomic\nopen NiuePay.ClosureAtomic",
         ["source .CAS (1#8) 2 3 = some 3", "source .GCSSS1 (5#8) 5 4 = none",
          "source .SMAX (255#8) 0 1 = some 255", "source .BIC (7#8) 0 3 = some 3",
          "source .ADD (255#8) 0 1 = some 255", "source .SWP (12#8) 23 4 = none"])


if __name__ == "__main__":
    main()
