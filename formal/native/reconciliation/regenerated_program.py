"""Emit first-order data for the Lean branch statement interpreter."""
import re

if __package__:
    from . import branch_project as bp
    from .sail_preflight import check
else:
    import branch_project as bp
    from sail_preflight import check

CALLS = {
    "UsingAArch32": "a32", "HaveBRBExt": "brbe", "HaveStatisticalProfiling": "spe",
    "Hint_Branch": "hint", "AArch64_BranchAddr": "address", "BRBEBranch": "record",
    "SPEBranch": "sample", "sail_branch_announce": "announce",
}
SAIL = CALLS | {"not_bool": "neg", "ZeroExtend": "extend", "assert": "assertion", "__UNKNOWN_bits": "bits"}
C = {"z"+key: op for key, op in CALLS.items()} | {
    "eq_zBranchType": "same", "eq_int": "same", "not": "neg", "sail_assert": "assertion",
    "UINT64_C": "integer", "INT64_C": "integer", "RECREATE:sail_int": "reset",
    "RECREATE:lbits": "reset", "length_lbits": "length", "vector_subrange_lbits": "project",
    "CONVERT_OF:sail_int:mach_int": "convert", "CONVERT_OF:fbits:lbits": "narrow",
    "CONVERT_OF:sbits:fbits": "narrow", "CONVERT_OF:lbits:fbits": "wide", "zero_extend": "extend",
}


def seq(items):
    return "["+",".join(items)+"]"


def program(name, body, c):
    params, steps = bp.parse(name, body, c)
    prefix = "z" if c else ""
    constants = {"true": "(.bit true)", "false": "(.bit false)",
                 prefix+"PSTATE."+prefix+"EL": ".el",
                 **{prefix+k: f"(.kind {tag})" for k, tag in bp.KINDS.items()}}
    constants.update({"UNIT": ".unit"} if c else {"N": "(.number 64)"})
    slots = {prefix+("branch_type" if name == "BranchTo" else "branchtype"): 0,
             prefix+"branch_conditional": 1}
    if name == "BranchTo":
        slots[prefix+"target"] = 2
    check(set(slots) == {prefix+p for p in params}, "wrong branch parameters")
    labels = {prefix+"_PC": ".pc", prefix+"__BranchTaken": ".taken"}

    def bind(key):
        check(key not in constants and key not in labels and key not in slots,
              "shadowed branch name "+key)
        slots[key] = len(slots)
        return slots[key]

    def expr(e):
        kind, *args = e
        if kind == "lit":
            val = int(args[0], 0)
            check(0 <= val <= 2**64-1, "oversized literal")
            return f".lit (.number {val})"
        if kind == "string":
            check(c and re.fullmatch(r'"src/v8_base\.sail:\d+\.\d+-\d+\.\d+"', args[0]),
                  "unexpected assertion location")
            return ".lit .text"
        if kind == "var":
            key, = args
            if key in constants:
                return ".lit "+constants[key]
            check(key in slots, "unknown read "+key)
            return ".read "+str(slots[key])
        if kind == "ref":
            key, = args
            check(c and re.fullmatch(r"zghz3[0-9]+", key) and key in slots, "unknown scratch")
            return f".lit (.ref {slots[key]})"
        if kind == "call":
            func, args = args
            if c and func in ("RECREATE:lbits", "RECREATE:sail_int"):
                check(len(args) == 1 and args[0][0] == "ref", "unexpected recreation")
                bind(args[0][1])
            op = (C if c else SAIL).get(func)
        else:
            op = {"==": "same", "&": "both", "|": "either", "slice": "subrange"}.get(kind)
        check(op is not None, "unrecognized operation "+str(e[:2]))
        return ".apply ."+op+" "+seq(expr(a) for a in args)

    for i, (op, *xs) in enumerate(steps):
        if op == "declare":
            key, ty = xs
            check(c and ty in ("unit", "bool", "uint64_t", "sbits"), "wrong declaration")
            yield ".decl "+str(bind(key))
        elif op == "assign":
            key, e, new = xs
            term = expr(e)
            if new:
                check(not c, "unexpected C binding")
                bind(key)
            if key in labels:
                dest = labels[key]
            else:
                check(key in slots, "undeclared local "+key)
                dest = f"(.temp {slots[key]})"
            yield ".put "+dest+" ("+term+")"
        elif op == "return":
            yield ".done ("+expr(xs[0])+")"
        elif op == "eval":
            if xs[0] == ("call", "return", ()):
                yield ".done (.lit .unit)"
            else:
                yield ".put .discard ("+expr(xs[0])+")"
        else:
            check(op in ("test", "jump") and i+1 <= xs[-1] < len(steps), "unexpected edge")
            skip = str(xs[-1]-i-1)
            yield ".jump "+skip if op == "jump" else ".test ("+expr(xs[0])+") "+skip


def statements(parts, c):
    return [list(program(key, parts[key], c)) for key in ("BranchTo", "BranchNotTaken")]


def render(pair):
    check(len(pair) == 2 and all(1 <= len(xs) <= 200 for xs in pair), "bad program length")
    for xs in pair:
        for row in xs:
            check(len(row) <= 1024 and re.fullmatch(r"(?:\.[a-zA-Z][a-zA-Z0-9]*|true|false|[ ,()\[\]0-9])+", row),
                  "invalid instruction spelling")
    return "⟨"+",\n".join("[\n  "+",\n  ".join(terms)+"]" for terms in pair)+"⟩"


def controls(programs):
    def rewrite(xs, key, update):
        [i] = [i for i, line in enumerate(xs) if key in line]
        return xs[:i]+[update(xs[i])]+xs[i+1:]

    def altered(target, fall, side):
        changed = rewrite(target, ".apply .hint ", lambda line: line.replace(".read 0", ".lit (.kind 130)"))
        early = list(target)
        [a] = [i for i, row in enumerate(early) if ".apply .announce " in row]
        [b] = [i for i, row in enumerate(early) if ".put .pc " in row and i > a]
        early[a], early[b] = early[b], early[a]
        wrong = rewrite(target[b:], ".put .pc ", lambda _: ".put .pc (.read 2)")
        miss = rewrite(fall, ".apply .sample ", lambda line: line.replace(".read 1", ".lit (.bit true)"))
        for key, pair, arg in [("Kind", (changed,fall), "(some 128)"),
                               ("Order", (early,fall), "(some 129)"),
                               ("Target", (target[:b]+wrong,fall), "(some 130)"),
                               ("Flag", (target,miss), "none")]:
            check(list(pair) != [target,fall], "ineffective control")
            yield (f"theorem {side}{key} :\n    execute {render(pair)} {arg} ≠ "
                   f"some (expected {arg}) := by decide +kernel\n#print axioms {side}{key}\n")
    return "\n".join(text for pair,side in zip(programs, ("source", "target"), strict=True)
                     for text in altered(*pair, side))


def witness(source, target):
    return """import BranchProgram
namespace NiuePay.BranchCode
open BranchProgram
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def sail : Programs := """+render(source)+"""
def generated : Programs := """+render(target)+"""

theorem src : covers sail = true := by decide +kernel
theorem tgt : covers generated = true := by decide +kernel

#print axioms src
#print axioms tgt
"""+controls((source,target))+"end NiuePay.BranchCode\n"
