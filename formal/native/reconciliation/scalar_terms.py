"""Construct closed, range-indexed Lean programs from matched operand DAGs."""
import re
from scalar_inputs import CONSTANTS, check


def expand(a, fields, sail, local=None):
    op,*xs = a
    if op == "id":
        k, = xs
        if k in fields:
            return ("field",*fields[k])
        if k in CONSTANTS:
            return CONSTANTS[k]
        return expand(sail.expression(k),fields,sail,k)
    if op == "undefined_enum":
        check(xs == ["zundefined_MemOp"],"unrecognized choice")
        return ("init","MemOp_LOAD")
    if op == "writes":
        check(local is not None and len(xs)>1,"ambiguous selection")
        return ("pick",local,*(expand(u,fields,sail) for u in xs))
    return (op,*(expand(x,fields,sail) if isinstance(x,(tuple,list)) else x for x in xs))


def walk(e):
    yield e
    for n in e[1:]:
        if isinstance(n,tuple):
            yield from walk(n)


def gate(e):
    dependencies = set()
    for n in walk(e):
        if n[0] == "highest":
            check(n[1] == ("field",19,4),"highest bit")
            dependencies.add("immh")
        elif n[0] == "lowest":
            check(n[1] == ("field",16,5),"lowest bit")
            dependencies.add("imm5")
        elif n[0] == "div" and ("field",19,3) in set(walk(n[2])):
            dependencies.add("imm3H")
    check(len(dependencies) <= 1,"unsupported compound guard")
    return next(iter(dependencies),"any")


def render(e, typ, carrier):
    """Failures of inferred width, bounds or result type fail elaboration."""
    def addr(x, expected=None):
        got,term = term_of(x)
        check(not expected or got == expected, "wrong source kind "+repr((got,expected,x)))
        return "("+term+")"

    def num(x):
        return addr(x,"n")

    def word(x):
        return addr(x,"w")

    def flag(x):
        return addr(x,"b")

    def literal(x):
        check(x[0] == "lit" and x[1].isdecimal(), "nonliteral size")
        return int(x[1])

    guard = gate(e)
    def term_of(tree):
        op,*xs = tree
        if op == "field":
            start,width = xs
            return "w",f"field e {start} {width} (by decide)"
        if op == "lit":
            s, = xs
            if s.startswith("0b"):
                return "w",f"bits {len(s)-2} {int(s,2)} (by decide)"
            return "n","num "+str(literal(tree))
        if op == "bits_zero":
            return "w",f"bits {xs[0]} 0 (by decide)"
        if op == "bool":
            check(xs[0] in ("false","true"), "not Boolean")
            return "b","literal "+xs[0]
        if op == "mem":
            return "n","num "+str(xs[0])
        if op == "init":
            check(xs == ["MemOp_LOAD"], "wrong enum choice")
            return "n","num 0"
        if op == "pick":
            name,*values = xs
            n = len(values)-1
            kind,_ = term_of(values[-1])
            result = addr(values[-1])
            check(re.fullmatch(r"\w+",name) and n > 0,"bad choice")
            branch = "select" if kind == "n" else "choose"
            for i in reversed(range(n)):
                result = (f'({branch} ((e.active "{name}" {n}).val == {i}) '
                          f'{addr(values[i],kind)} {result})')
            return kind,result
        if op in ("highest","lowest"):
            return "n",op+" e allowed"
        if op == "unsigned":
            x, = xs
            if guard == "imm3H" and x == ("field",19,3):
                return "n","positive3 e allowed"
            if x[0] == "slice" and x[3][0] != "lit":
                return "n",f"subrange {word(x[1])} {literal(x[2])} {num(x[3])} (by decide)"
            return "n",f"unsigned {word(x)} (by decide)"
        if op == "slice":
            x,y,z = xs
            start,width = literal(z),literal(y)-literal(z)+1
            check(width > 0, "slice length")
            return "w",f"cut {word(x)} {start} {width} (by decide)"
        if op == "bit":
            return "w",f"cut {word(xs[0])} {xs[1]} 1 (by decide)"
        if op == "dynamic_bit":
            return "w",f"bitAt {word(xs[0])} {num(xs[1])} (by decide)"
        if op == "concat":
            return "w",f"join {word(xs[0])} {word(xs[1])} (by decide)"
        if op in ("sign_extend","zero_extend"):
            fn = "sign" if op == "sign_extend" else "extend"
            return "w",f"{fn} {word(xs[0])} {literal(xs[1])} (by decide)"
        if op == "xor":
            return "w",f"bitXor {word(xs[0])} {word(xs[1])}"
        if op == "add_bits":
            return "w",f"bitAdd {word(xs[0])} {literal(xs[1])} (by decide)"
        if op == "not_vec":
            return "w",f"compl {word(xs[0])}"
        if op == "lsl":
            return "w",f"logical {word(xs[0])} {num(xs[1])} (by decide)"
        if op in ("add","mul","shl","mod","div"):
            fn = dict(add="plus",mul="product",shl="scale",mod="remainder",div="quotient")[op]
            return "n",f"{fn} {num(xs[0])} {num(xs[1])} (by decide)"
        if op in ("eq","ne"):
            left,right = xs
            t, = {term_of(x)[0] for x in xs}
            check(t in ("w","n"), "unsupported comparison")
            def operand(x):
                return num(x) if t == "n" else f"(unsigned {word(x)} (by decide))"
            return "b",f"compareNat {str(op == 'eq').lower()} {operand(left)} {operand(right)}"
        if op == "not":
            return "b",f"negate {flag(xs[0])}"
        if op in ("and","or"):
            fn = "conj" if op == "and" else "disj"
            return "b",f"{fn} {flag(xs[0])} {flag(xs[1])}"
        if op == "in_it":
            return "b","inIT e"
        if op == "repeat" and xs[1] == ("lit","2"):
            return "w",f"twice {word(xs[0])}"
        if op == "simd_imm":
            return "w","simdRead e "+" ".join(map(word,xs))
        raise ValueError("unhandled expression "+repr(tree))

    op,*xs = e
    if carrier in ("int64_t","sail_int"):
        if op == "sub":
            result = f"difference {num(xs[0])} {num(xs[1])} (by decide)"
        elif op == "mul" and xs[0] == ("lit","-1"):
            result = f"opposite {num(xs[1])} (by decide)"
        else:
            result = f"number {num(e)} (by decide)"
    elif carrier == "bool":
        result = "flag "+flag(e)
    elif carrier == "uint64_t":
        width = re.fullmatch(r"bits\((\d+)\)",typ)
        check(width and int(width[1]) <= 64, "wrong signature word")
        result = f"packWord (w := {width[1]}) {word(e)}"
    elif carrier == "sbits":
        check(typ == "bits('datasize)" and op == "zero_extend" and
              xs[1][:2] == ("pick","datasize"),"dynamic fill")
        result = f"fill {word(xs[0])} {num(xs[1])} (by decide)"
    else:
        check(carrier == "lbits" and typ == "bits('datasize)" and op == "repeat" and
              xs[1][0] == "div" and xs[1][1][:2] == ("pick","datasize"),
              "dynamic replication")
        result = f"copies {word(xs[0])} {num(xs[1])} (by decide)"
    return f"⟨.{guard}, fun e allowed => {result}⟩"


def source(shapes):
    lines = ["import ScalarScan","namespace NiuePay.Scalar.Corpus",
             "set_option autoImplicit false","set_option linter.unusedVariables false",
             "set_option maxRecDepth 16384","set_option maxHeartbeats 8000000"]
    for n,(expr,typ,carrier) in enumerate(shapes):
        lines.append(f"def shape{n} : Shape := {render(expr,typ,carrier)}")
    lines += ["def program : List Shape := ["+",".join("shape"+str(i) for i in range(len(shapes)))+"]",
              f"theorem count : program.length = {len(shapes)} := by rfl",
              "theorem every (s : Shape) (_ : s ∈ program) (e : Inputs) (ok : admissible e s.guard) :",
              "    (s.run e ok).dst = some (s.run e ok).src := exact_value s e ok",
              "#print axioms count","#print axioms every","end NiuePay.Scalar.Corpus",""]
    return "\n".join(lines)
