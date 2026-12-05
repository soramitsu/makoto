"""Lift the i128 product corners and comparison directions in Range::proves."""

import argparse
import re
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/ranges.rs"
OUTPUT = HERE / "IntervalSource.lean"


def extract(source):
    compact = re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", source))
    start = "iflet(Some(al),Some(ah),Some(bl),Some(bh))=(self.lo,self.hi,b.lo,b.hi){"
    block = compact.split(start, 1)[1].split("out}fnhull", 1)[0]
    match = re.fullmatch(
        r"iflet\(Some\(a\),Some\(b\),Some\(c\),Some\(d\)\)=\((.*?)\)"
        r"\{returnSelf::both\(([^,]*),([^,]*)\);\}\}", block
    )
    if not match:
        raise ValueError("unsupported four-corner product")
    corners = re.findall(r"(al|ah)\.checked_mul\((bl|bh)\),", match[1])
    if len(corners) != 4 or "".join(f"{a}.checked_mul({b})," for a,b in corners) != match[1]:
        raise ValueError("expected four checked products")
    def extremum(chain):
        cols = re.fullmatch(r"([abcd])\.(min|max)\(([abcd])\)\.(min|max)\(([abcd])\)\.(min|max)\(([abcd])\)", chain)
        if not cols:
            raise ValueError("unsupported product extrema")
        a, one, b, two, c, three, d = cols.groups()
        return f"{three} ({two} ({one} {a} {b}) {c}) {d}"

    start = "letxy=x.hi.zip(y.lo);letyx=y.hi.zip(x.lo);matchop{"
    tail = compact.split(start, 1)[1].split("Op::Eq=>", 1)[0]
    runs = re.findall(r"Op::(Le|Lt|Ge|Gt)=>(xy|yx)\.is_some_and\(\|\(a,b\)\|a(<=|<)b\),", tail)
    if len(runs) != 4 or "".join(f"Op::{op}=>{pair}.is_some_and(|(a,b)|a{rel}b)," for op,pair,rel in runs) != tail:
        raise ValueError("unsupported interval comparison")
    start = "letb=self.bounds(b,d+1);matchop{"
    stop = "_=>Bounds::default(),}}Term::Ite(_,a,b)|Term::CIte(Carrier::Int,_,a,b)=>{"
    dispatch = compact.split(start, 1)[1].split(stop, 1)[0]
    arms, rest = dispatch.split("Op::Mod", 1)
    ops = {"a.sum(b)": "add", "a.sum(b.negate())": "sub", "a.product(b)": "mul"}
    pairs = re.findall(r"Op::(Add|Sub|Mul)=>([^,]+),", arms)
    if len(pairs) != 3 or "".join(f"Op::{op}=>{body}," for op,body in pairs) != arms:
        raise ValueError("unsupported interval arithmetic dispatch")
    div = re.fullmatch(
        r"ifb.lo.is_some_and\(\|n\|n>(-?\d+)\)=>Bounds\{lo:Some\(0\),hi:b.hi.and_then\(\|n\|n.checked_sub\(1\)\),\},"
        r"Op::Divifa.lo.is_some_and\(\|n\|n>=(-?\d+)\)&&b.lo.is_some_and\(\|n\|n>=(-?\d+)\)=>"
        r"\{Bounds\{lo:Some\(0\),hi:a.hi.zip\(b.lo\).map\(\|\(n,k\)\|n/k\),\}\}", rest
    )
    if not div:
        raise ValueError("unsupported division or remainder bounds")
    start = "let(a,b,delta)=matchop{"
    stop = "_=>return,};let(x,y)=(self.bounds(a,0),self.bounds(b,0));"
    rels = compact.split(start, 1)[1].split(stop, 1)[0]
    arm = re.compile(
        r"((?:Op::\w+\|)*Op::\w+)=>\(([ab]).as_ref\(\),([ab]).as_ref\(\),i128::from\(op==Op::(\w+)\)\),"
    )
    observations = {}
    names = {"Le":"le","Ge":"ge","Lt":"lt","Gt":"gt","Eq":"equal","Ne":"unequal"}
    while rels:
        m = arm.match(rels)
        if not m or m[2] == m[3]:
            raise ValueError("unsupported lower/upper-bound learning rule")
        for op in m[1].split("|"):
            code = op.removeprefix("Op::")
            if code in observations:
                raise ValueError("duplicate learning arm")
            observations[code] = m[2] == "b", code == m[4]
        rels = rels[m.end():]
    writes = compact.split(stop,1)[1].split("fnproves(",1)[0]
    required = (
        "self.known.entry(key(a)).or_default().intersect(Bounds{hi:y.hi.and_then(|n|n.checked_sub(delta)),"
        "lo:ifop==Op::Eq{y.lo}else{None},});self.known.entry(key(b)).or_default().intersect(Bounds{"
        "lo:x.lo.and_then(|n|n.checked_add(delta)),hi:ifop==Op::Eq{x.hi}else{None},});}"
    )
    if writes != required:
        raise ValueError("unsupported update to learned interval")
    result = ["/- Generated from ranges.rs by range_rules.py. -/", "namespace NativeProof.IntervalArithmetic", ""]
    for pos,(a,b) in enumerate(corners):
        params = " ".join(x if x in (a,b) else "_"+x for x in ("al","ah","bl","bh"))
        result.append(f"def corner{pos} ({params} : Int) := {a} * {b}")
    result.extend(["", f"def fourLo (a b c d : Int) := {extremum(match[2])}",
                   f"def fourHi (a b c d : Int) := {extremum(match[3])}",
                   "", "inductive Order | le | lt | ge | gt", "",
                   "def direction : Order → Bool × Bool"])
    for op, pair, relation in runs:
        result.append(f"  | .{op.lower()} => ({str(pair=='yx').lower()}, {str(relation=='<').lower()})")
    result.extend(["", "inductive Arithmetic | add | sub | mul", "",
                   "def transfer : Arithmetic → Arithmetic"])
    for op, body in pairs:
        result.append(f"  | .{op.lower()} => .{ops[body]}")
    for label, threshold in zip(("modLower", "divNumerator", "divDenominator"), div.groups(), strict=True):
        result.append(f"def {label} : Int := {int(threshold)}")
    result.extend(["", "inductive FactOp | le | lt | ge | gt | equal | unequal deriving DecidableEq", "",
                   "def observation : FactOp → Option (Bool × Int × Bool)"])
    for name,label in names.items():
        facts = observations.get(name)
        if facts is None:
            data = "none"
        else:
            swap, strict = facts
            data = f"some ({str(swap).lower()}, {int(strict)}, {str(name=='Eq').lower()})"
        result.append(f"  | .{label} => {data}")
    logic = re.search(
        r"if\*op==Op::And\{returnself.proves\(a,d\+1\)(&&|\|\|)self.proves\(b,d\+1\);\}"
        r"if\*op==Op::Or\{returnself.proves\(a,d\+1\)(&&|\|\|)self.proves\(b,d\+1\);\}"
        r"ifa==b\{returnmatches!\(op,([A-Za-z:|]+)\);\}", compact)
    if not logic:
        raise ValueError("unsupported propositional or reflexive interval check")
    for label, join in zip(("bothProved", "eitherProved"), logic.groups()[:2], strict=True):
        result.append(f"def {label} (a b : Bool) := a {join} b")
    operations = [op.removeprefix("Op::").lower() for op in logic[3].split("|")]
    if not set(operations) <= {"le", "lt", "ge", "gt", "eq", "ne", "iff", "imp"}:
        raise ValueError("unsupported reflexive comparison")
    result += ["", "inductive Relation | le | lt | ge | gt | eq | ne | iff | imp",
               "def reflexive : Relation → Bool",
               "  | " + " | ".join("." + x for x in operations) + " => true", "  | _ => false"]
    interval_eq = re.search(r"Op::Eq=>x.lo.is_some\(\)&&x.lo==x.hi(&&x==y)?,", compact)
    if not interval_eq:
        raise ValueError("unsupported singleton equality check")
    agree = "equality" if interval_eq[1] else "_equality"
    result.append(f"def compareSingleton (present singleton {agree} : Bool) := present && singleton"
                  + (" && equality" if interval_eq[1] else ""))
    unequal = re.search(r"Op::Ne=>xy.is_some_and\(\|\(a,b\)\|a(<|<=)b\)\|\|yx.is_some_and\(\|\(a,b\)\|a(<|<=)b\),", compact)
    if not unequal:
        raise ValueError("unsupported disjoint interval check")
    for name, op in zip(("before", "after"), unequal.groups(), strict=True):
        result.append(f"def {name} (a b : Int) := decide (a {'≤' if op == '<=' else '<'} b)")
    driver = re.search(r"fnestablish\(goal:&Goal\)->bool\{let\(mutev,facts\)=matchcollect\(goal\)\{"
                       r"Ok\(result\)=>result,Err\(verdict\)=>returnverdict,\};for_in0\.\.(\d+)\{"
                       r"fortinfacts.iter\(\).rev\(\)\{ev.learn\(t\);\}ifev.proves\(&goal.claim,0\)\{"
                       r"returntrue;\}\}(true|false)\}", compact)
    if not driver:
        raise ValueError("unsupported interval verdict driver")
    result += [f"def rounds : Nat := {driver[1]}", f"def exhausted : Bool := {driver[2]}"]
    return "\n".join([*result, "", "end NativeProof.IntervalArithmetic", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    result = extract(source)
    if args.write:
        OUTPUT.write_text(result)
    elif OUTPUT.read_text() != result:
        raise SystemExit("IntervalSource.lean differs from ranges.rs")
    if args.mutations:
        cases = [
            ("ah.checked_mul(bl),", "ah.checked_mul(bh),", "IntervalArithmetic"),
            ("Op::Gt => yx.is_some_and(|(a, b)| a < b)", "Op::Gt => xy.is_some_and(|(a, b)| a < b)", "IntervalArithmetic"),
            ("Op::Sub => a.sum(b.negate()),", "Op::Sub => a.sum(b),", "IntervalExpression"),
            ("b.lo.is_some_and(|n| n >= 1)", "b.lo.is_some_and(|n| n >= 0)", "IntervalExpression"),
            ("b.as_ref(), a.as_ref(), i128::from(op == Op::Gt)",
             "a.as_ref(), b.as_ref(), i128::from(op == Op::Gt)", "IntervalFacts"),
            ("return self.proves(a, d + 1) && self.proves(b, d + 1);",
             "return self.proves(a, d + 1) || self.proves(b, d + 1);", "IntervalVerdict"),
            ("Op::Ge | Op::Eq | Op::Iff | Op::Imp);", "Op::Ge | Op::Ne | Op::Iff | Op::Imp);", "IntervalVerdict"),
            ("x.lo.is_some() && x.lo == x.hi && x == y", "x.lo.is_some() && x.lo == x.hi", "IntervalVerdict"),
            ("Op::Ne => xy.is_some_and(|(a, b)| a < b)", "Op::Ne => xy.is_some_and(|(a, b)| a <= b)", "IntervalVerdict"),
            ("    false\n}\n\n#[cfg(test)]", "    true\n}\n\n#[cfg(test)]", "IntervalVerdict"),
        ]
        check_mutations(source, extract, OUTPUT.name, ["IntervalSource", "IntervalArithmetic", "IntervalExpression", "IntervalFacts", "IntervalVerdict"], cases)


if __name__ == "__main__":
    main()
