"""Lift Ukehi's supported recursive guards, bound scan and call decisions."""

import argparse
import re
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/ukehi/src/countdown/descent.rs"
OUTPUT = HERE / "DescentSource.lean"
OPS = {"Le": "le", "Lt": "lt", "Ge": "ge", "Gt": "gt", "Eq": "equal", "Ne": "unequal"}
ARM = re.compile(
    r"\(Op::(\w+),(true|false)\)\|\(Op::(\w+),(true|false)\)"
    r"=>\(Op::(\w+),([ab]),([ab])\),"
)


def comparison_table(source):
    compact = method(source, "assume", "at_least")
    # These are the scope and resource semantics used by Descent.assume_sound.
    # A change to the scaffolding must be interpreted before accepting its table.
    start = (
        "&mutself,k:Key,truth:bool,depth:usize)->Check{self.budget.visit(depth)?;"
        "matchself.nodes[k]{Symbol::Not(a)=>self.assume(a,!truth,depth+1)?,"
        "Symbol::Bin(Op::And,a,b)iftruth=>{self.assume(a,true,depth+1)?;"
        "self.assume(b,true,depth+1)?;}Symbol::Bin(op,a,b)=>{"
        "let(op,l,r)=match(op,truth){"
    )
    stop = (
        "_=>returnOk(()),};ifself.facts.len()>=256{returnErr(LIMIT);}"
        "self.facts.push((op,l,r));}_=>{}}Ok(())}"
    )
    if not compact.startswith(start) or not compact.endswith(stop):
        raise ValueError("unsupported recursive guard walker")
    arms = compact[len(start) : -len(stop)]
    table = {}
    while arms:
        match = ARM.match(arms)
        if not match:
            raise ValueError("unsupported comparison arm")
        first, first_polarity, second, second_polarity, result, left, right = match.groups()
        for op, polarity in ((first, first_polarity), (second, second_polarity)):
            key = OPS[op], polarity
            if key in table or left == right:
                raise ValueError("duplicate comparison or endpoint")
            table[key] = OPS[result], left == "b"
        arms = arms[match.end() :]
    if len(table) != 2 * len(OPS):
        raise ValueError("missing comparison case")
    return table


def method(source, name, following):
    body = source.split(f"fn {name}(", 1)[1].split(f"fn {following}(", 1)[0]
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", body))


def bounds_table(source):
    body = method(source, "at_least", "ordered")
    start = (
        "&self,k:Key,n:i128)->bool{ifletSome(v)=self.number(k){returnv>=n;}"
        "letmutlo=matches!(self.nodes[k],Symbol::Len(_)).then_some(0);letmutnonzero=false;"
        "for&(op,l,r)in&self.facts{letother=ifr==k{l}elseifl==k&&matches!(op,Op::Eq|Op::Ne)"
        "{r}else{continue;};letSome(c)=self.number(other)else{continue;};letbound=matchop{"
    )
    stop = (
        "_=>continue,};lo=Some(lo.map_or(bound,|old:i128|old.max(bound)));}"
        "lo.is_some_and(|v|v>=n||(nonzero&&v==0&&n==1))}"
    )
    if not body.startswith(start) or not body.endswith(stop):
        raise ValueError("unsupported lower-bound scan or endpoint selection")
    arms = body[len(start) : -len(stop)]
    action = {
        "c,": "weak",
        "c.saturating_add(1),": "strict",
        "{nonzero|=c==0;continue;}": "nonzero",
    }
    pattern = re.compile(r"((?:Op::\w+\|)*Op::\w+)=>(" + "|".join(map(re.escape, action)) + ")")
    result = {}
    while arms:
        match = pattern.match(arms)
        if not match:
            raise ValueError("unsupported lower-bound action")
        for op in match[1].split("|"):
            name = OPS[op.removeprefix("Op::")]
            if name in result:
                raise ValueError("duplicate lower-bound action")
            result[name] = action[match[2]]
        arms = arms[match.end() :]
    return result


def move_limit(source):
    body = method(source, "moved", "descent")
    pattern = (
        "&mutself,mutnew:Key,old:Key,op:Op)->Result<bool,&'staticstr>{letmutstrict=false;"
        "for_in0..LIMIT{ifnew==old{returnOk(strict);}letSymbol::Bin(bin,left,delta)=self.nodes[new]"
        "else{returnOk(false);};ifbin!=op||!self.at_least(delta,0){returnOk(false);}"
        "strict|=self.at_least(delta,1);new=left;}Err(LIMIT)}"
    )
    before, after = pattern.split("0..LIMIT")
    match = re.fullmatch(re.escape(before) + r"0\.\.(\d+)" + re.escape(after), body)
    if not match:
        raise ValueError("unsupported endpoint traversal")
    return int(match[1])


def ordered_table(source):
    body = method(source, "ordered", "moved")
    match = re.fullmatch(
        re.escape("&self,l:Key,h:Key)->bool{self.facts.iter().any(|&(op,a,b)|{(matches!(op,")
        + r"((?:Op::\w+\|)*Op::\w+)"
        + re.escape(")&&a==l&&b==h)||(op==Op::") + r"(\w+)" + re.escape("&&a==h&&b==l)})}"),
        body,
    )
    if not match:
        raise ValueError("unsupported ordered endpoint scan")
    return {OPS[op.removeprefix("Op::")] for op in match[1].split("|")}, OPS[match[2]]


def call_thresholds(source):
    # Parse the complete restricted decision procedure. Error text cannot affect
    # the acceptance predicate. Changes in control flow or queried terms require
    # a new interpretation. The four numeric thresholds become Lean data.
    body = method(source, "descent", "check_requires").removesuffix("pub")
    body = re.sub(r'returnErr\("(?:[^"\\]|\\.)*"\);', "returnErr(REJECT);", body)
    parts = [
        "&mutself,args:&[Key])->Check{ifargs.len()!=self.params.len(){returnErr(ARG);}"
        "matchself.measure{Measure::Scalar(i)=>{letm=self.params[i];"
        "ifletSymbol::Bin(Op::Div,n,d)=self.nodes[args[i]]{"
        "ifn!=m||!self.number(d).is_some_and(|v|v>=",
        "){returnErr(ARG);}if!self.at_least(m,",
        "){returnErr(GUARD);}}else{"
        "if!matches!(self.nodes[args[i]],Symbol::Bin(Op::Sub,x,c)ifx==m&&"
        "self.number(c).is_some_and(|v|v>0)){returnErr(ARG);}if!self.at_least(m,",
        "){returnErr(GUARD);}}}Measure::Interval{high,low}=>{"
        "let(hi,lo)=(self.params[high],self.params[low]);letnew_hi=args[high];letnew_lo=args[low];"
        "letshrinking=(new_lo==lo&&self.moved(new_hi,hi,Op::Sub)?)||"
        "(new_hi==hi&&self.moved(new_lo,lo,Op::Add)?);if!shrinking{returnErr(REJECT);}"
        "letm=self.intern(Symbol::Bin(Op::Sub,hi,lo));"
        "if!self.ordered(lo,hi)&&!self.at_least(m,0){returnErr(REJECT);}}"
        "Measure::Length(i)=>{lets=self.params[i];"
        "letSymbol::Prefix(base,start,end)=self.nodes[args[i]]else{returnErr(REJECT);};"
        "letlen=self.intern(Symbol::Len(s));ifbase!=s||self.number(start)!=Some(0)||"
        "!self.moved(end,len,Op::Sub)?{returnErr(REJECT);}if!self.at_least(len,",
        "){returnErr(REJECT);}}}Ok(())}",
    ]
    match = re.fullmatch(r"(-?\d+)".join(map(re.escape, parts)), body)
    if not match:
        raise ValueError("unsupported decision in recursive call")
    return dict(zip(("minDivisor", "minDividend", "minDecrementBase", "minPrefixLength"),
                    map(int, match.groups()), strict=True))


def walk_polarities(source):
    # Interpret the conditional and strict let arms, the scope's fact lifetime
    # and the two paths of the symbol interner. The remaining term constructors
    # need their own coverage and meaning proofs.
    compact = method(source, "scoped", "walk").removesuffix("pub")
    expected = (
        "&mutself,guard:Key,truth:bool,t:&Term,d:usize)->Result<Key,&'staticstr>{"
        "letmark=self.facts.len();self.assume(guard,truth,d)?;letk=self.walk(t,d)?;"
        "self.facts.truncate(mark);Ok(k)}"
    )
    if compact != expected:
        raise ValueError("unsupported fact lifetime at conditional branch")
    interner = method(source, "intern", "number")
    expected = (
        "&mutself,s:Symbol)->Key{ifs!=Symbol::Unknown{ifletSome(&id)=self.table.get(&s){returnid;}"
        "self.table.insert(s.clone(),self.nodes.len());}letid=self.nodes.len();self.nodes.push(s);id}"
    )
    if interner != expected:
        raise ValueError("unsupported interning or uninterpreted term identity")
    walk = method(source, "walk", "__end_of_file__")
    start = ("Term::Ite(c,a,b)|Term::CIte(_,c,a,b)|Term::Dite(_,c,a,b)|Term::CDite(_,_,c,a,b)"
             "=>{letguard=self.walk(c,depth)?;self.scoped(guard,")
    middle = ",a,depth)?;self.scoped(guard,"
    end = (",b,depth)?;Symbol::Unknown}Term::Let(b,_,v,body)=>{letrhs=self.walk(v,depth)?;"
           "ifself.env.insert(b.id,rhs).is_some(){returnErr(\"collidingcountdownletbinder\");}"
           "letk=self.walk(body,depth)?;self.env.remove(&b.id);returnOk(k);}")
    match = re.search(re.escape(start) + "(true|false)" + re.escape(middle)
                      + "(true|false)" + re.escape(end), walk)
    if not match:
        raise ValueError("unsupported conditional or strict let walk")
    return match.groups()


def module(table, bounds, fuel, ordered, thresholds, polarities):
    rows = [
        "/- Generated from Ukehi recursive call and guard decisions by recursive_descent.py. -/",
        "namespace NativeProof.Descent",
        "",
        "inductive Relation | le | lt | ge | gt | equal | unequal",
        "  deriving Repr, DecidableEq",
        "",
        "/-- The second component records whether the checker exchanged the endpoints. -/",
        "def normalize : Relation → Bool → Relation × Bool",
    ]
    for (op, truth), (result, swap) in sorted(table.items()):
        rows.append(f"  | .{op}, {truth} => (.{result}, {str(swap).lower()})")
    rows.extend([
        "", "inductive BoundAction | weak | strict | nonzero | skip", "",
        "def boundAction : Relation → BoundAction",
    ])
    for name in sorted(OPS.values()):
        rows.append(f"  | .{name} => .{bounds.get(name, 'skip')}")
    forward, reverse = ordered
    rows.extend(["", "def ordersForward : Relation → Bool"])
    for op in sorted(OPS.values()):
        rows.append(f"  | .{op} => {str(op in forward).lower()}")
    rows.extend(["", f"def orderReverse : Relation := .{reverse}", "", f"def moveLimit : Nat := {fuel}"])
    for name, n in thresholds.items():
        rows.append(f"def {name} : Int := {n}")
    left, right = polarities
    rows.extend(["", f"def trueScope : Bool := {left}", f"def falseScope : Bool := {right}"])
    return "\n".join([*rows, "", "end NativeProof.Descent", ""])


def extract(source):
    return module(comparison_table(source), bounds_table(source), move_limit(source),
                  ordered_table(source), call_thresholds(source), walk_polarities(source))


def proof_mutations(source):
    cases = [
        ("(Op::Lt, true) | (Op::Ge, false) => (Op::Lt, a, b)",
         "(Op::Lt, true) | (Op::Ge, false) => (Op::Lt, b, a)", "Descent"),
        ("Op::Le | Op::Eq => c,", "Op::Le | Op::Eq => c.saturating_add(1),", "DescentBounds"),
        ("if !self.at_least(m, 1)", "if !self.at_least(m, 0)", "DescentCall"),
        ("self.scoped(guard, false, b, depth)?", "self.scoped(guard, true, b, depth)?", "DescentWalk"),
    ]
    modules = ["DescentSource", "Descent", "DescentBounds", "DescentMove", "DescentCall",
               "DescentSymbols", "DescentWalk"]
    check_mutations(source, extract, OUTPUT.name, modules, cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true", help="kernel-check three altered production decisions")
    args = parser.parse_args()
    source = SOURCE.read_text()
    expected = extract(source)
    if args.write:
        OUTPUT.write_text(expected)
    elif expected != OUTPUT.read_text():
        raise SystemExit("DescentSource.lean differs from the production call checker")
    if args.mutations:
        proof_mutations(source)


if __name__ == "__main__":
    main()
