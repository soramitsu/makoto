"""Check the scoped recursive word reader against its released Core bytes and signed definition."""
import argparse
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile

import receipt_identity as identity
from recursive_domains import inventory, run_module

HERE = Path(__file__).resolve().parent
SEQ = {"Seq": {"Int": "U8"}}
MATH = "MathInt"
U64 = {"Int": "U64"}
U32 = {"Int": "U32"}
U8 = {"Int": "U8"}
ITEM = {"module": "frame", "name": "word"}
GOAL = "frame::word#d.termination.1"


def require(cond, explanation):
    if not cond:
        raise ValueError(explanation)


def application(op, *xs):
    return "(." + op + " " + " ".join(map(str, xs)) + ")"


class Reader:
    """Decode each Core node in its lexical scope and retain the call's enclosing lets."""

    def __init__(self, index, decl, signature=(SEQ, MATH, MATH), result=U64):
        require(decl["recursive"] and decl["ret"] == result and len(decl["params"]) == len(signature),
                "unexpected recursive declaration signature")
        self.index = index
        self.signature = signature
        self.result = result
        self.locals = {}
        positions = (".count",) if len(signature) == 1 else (".data", ".offset", ".count")
        for slot, ty, expr in zip(decl["params"], signature, positions, strict=True):
            require(type(slot) is int and 0 <= slot < len(decl["locals"]) and
                    decl["locals"][slot]["ty"] == ty and slot not in self.locals, "wrong parameter types or slots")
            self.locals[slot] = (ty, expr)
        self.sites = []

    def read(self, node, want, scope=()):
        require(node["ty"] == want and len(node["kind"]) == 1, "wrong Core node type or tag")
        op, payload = next(iter(node["kind"].items()))
        def child(n, ty):
            return self.read(n, ty, scope)
        if op == "Local":
            require(type(payload) is int and payload in self.locals, "unknown Core parameter")
            ty, expr = self.locals[payload]
            require(ty == want, "local has different declared type")
            return expr
        if op == "Bound":
            require(type(payload) is int and any(i == payload for i, _ in scope) and want == MATH,
                    "out-of-scope Core binder")
            return application("bound", payload)
        if op == "Int":
            n = int(payload)
            require(payload == str(n) and (want == MATH or (want == U64 and 0 <= n < 2**64)),
                    "wrong Core integer literal")
            return application("literal", f"({n})")
        if op == "Binary":
            name, left, right = payload
            key, a, b = {"And": ("both", "Bool", "Bool"), "Eq": ("equal", MATH, "Bool"),
                         "Le": ("le", MATH, "Bool"), "Add": ("plus", MATH, MATH),
                         "Sub": ("minus", MATH, MATH), "Mul": ("times", MATH, MATH),
                         "Div": ("div", MATH, MATH), "Mod": ("mod", MATH, MATH),
                         "Lt": ("lt", MATH, "Bool"), "Ge": ("le", MATH, "Bool")}[name]
            require(want == b, "wrong arithmetic result type")
            x, y = child(left, a), child(right, a)
            return application(key, y, x) if name == "Ge" else application(key, x, y)
        if op == "Let":
            binder, rhs, body = payload
            i = binder["id"]
            require(type(i) is int and i >= 0 and binder["ty"] == MATH and binder["range"] is None,
                    "unsupported local binder")
            value = child(rhs, MATH)
            return application("letv", i, value, self.read(body, want, (*scope, (i, value))))
        if op == "If":
            g, x, y = payload
            return application("ite", child(g, "Bool"), child(x, want), child(y, want))
        if op == "SeqLen":
            require(want == MATH, "wrong length result")
            return application("length", child(payload, SEQ))
        if op == "SeqIndex":
            require(want == U8, "wrong element type")
            xs, i = payload
            return application("get", child(xs, SEQ), child(i, MATH))
        if op == "Lift":
            require(want == MATH, "wrong lift result")
            return application("lift", child(payload, U8))
        if op == "Machine":
            name, word, args = payload
            require(want == {"Int": word} and word in ("U32", "U64"), "unexpected machine width")
            w = int(word[1:])
            if name == "Cast":
                x, = args
                return application("cast", w, child(x, MATH))
            x, y = args
            key = {"BitOr": "bor", "BitAnd": "band", "ShlWrap": "shlWrap"}[name]
            return application(key, w, child(x, want), child(y, U32 if name == "ShlWrap" else want))
        if op == "Call":
            callee, args = payload
            require(type(callee) is int and callee == self.index and want == self.result, "expected a direct self-call")
            actuals = [child(arg, ty) for arg, ty in zip(args, self.signature, strict=True)]
            operand = actuals[-1]
            for binder, value in reversed(scope):
                operand = application("letv", binder, value, operand)
            self.sites.append(operand)
            key = "scalarCall" if len(self.signature) == 1 else "predCall" if want == "Bool" else "call"
            return application(key, callee, *actuals)
        raise ValueError(f"unsupported Core expression {op}")


def declarations(core):
    (index, decl), = [(i, d) for i, d in enumerate(core["spec_fns"]) if d["name"] == ITEM]
    r = Reader(index, decl)
    req, = decl["requires"]
    measure, = decl["decreases"]
    pre = r.read(req["prop"], "Bool")
    rank = r.read(measure, MATH)
    require(not r.sites, "calls in the domain or measure")
    body = r.read(decl["body"], U64)
    operand, = r.sites
    return {"INDEX": str(index), "PRE": pre, "MEASURE": rank, "BODY": body, "OPERAND": operand}


def emitted_fields(definitions):
    decl, = [d for d in inventory(definitions) if d.name == "m_frame.sf_word"]
    (xs, _), (offset, _), (count, _) = decl.params
    return {"DOMAIN": decl.domain, "RANK": decl.rank, "XS": xs, "OFFSET": offset, "COUNT": count,
            "BINDERS": " ".join(f"({v} : {t})" for v, t in decl.params)}


def source(fields, statement):
    template = HERE.joinpath("ScopedWordRelease.lean.in").read_text()
    for key, value in {**fields, "STATEMENT": statement}.items():
        template = template.replace("@" + key + "@", value)
    return template


def qualify_release(args, check):
    archive = args.archive.resolve(strict=True)
    manifest = json.loads(archive.read_bytes())
    artifact = archive.with_suffix("")
    data = artifact.read_bytes()
    require(manifest["artifact"] == {"name": artifact.name, "size": len(data), "digest": identity.tagged("artifact", data)}
            and manifest["core"] == identity.tagged("core", data), "released Core does not match the Ofuda")
    core = json.loads(data)
    require(identity.canonical(core) == data, "noncanonical released Core")
    lean_bin = args.lean_bin or Path(subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=identity.dag.FORMAL, text=True).strip()).parent
    harness = (args.harness or identity.dag.lib_test_harness()).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-scoped-word-") as tmp:
        work = Path(tmp).resolve()
        output = work / "original.json"
        env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)),
                   MAKOTO_AUDIT_TRACE=str(output))
        for option in ("MAKOTO_AUDIT_GOAL", "MAKOTO_AUDIT_GOALS", "MAKOTO_AUDIT_SELECTOR"):
            env.pop(option, None)
        subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], check=True, env=env)
        observed = json.loads(output.read_bytes())
        count = identity.check(manifest, observed, lambda k: (archive.with_suffix(".evidence") / k).read_bytes())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(args.lean_path.resolve(strict=True)),
                                                         str(identity.dag.FORMAL / ".lake/build/lib/lean")]))
        run_module(lean_bin, env, work, "SignedDefs", observed["definitions"], library=True)
        check(core, observed, count, lean_bin, env, work)


def check_word(core, observed, count, lean_bin, env, work):
    fields = dict(declarations(core), **emitted_fields(observed["definitions"]))
    statement = dict(observed["statements"])[GOAL]
    run_module(lean_bin, env, work, "ScopedWordRelease", source(fields, statement))
    controls(core, lean_bin, env, work)
    print(f"{count} ordered signed goals, {GOAL}, Core self index {fields['INDEX']}. "
          "Checked source domain, scoped operand, reached call and primitive safety, measure, complete "
          "return equation, and signed termination statement. Four false edits have checked concrete "
          "counterexamples. An unbound recursive operand was refused.")


def controls(core, lean_bin, env, work):
    """Mutate typed Core nodes, preserving the released original for each comparison."""
    index, = [i for i, d in enumerate(core["spec_fns"]) if d["name"] == ITEM]

    def changed(which):
        decl = copy.deepcopy(core["spec_fns"][index])
        _, _, recurse = decl["body"]["kind"]["If"]
        binding, _, combination = recurse["kind"]["Let"]
        op = combination["kind"]["Machine"]
        call = op[2][0]["kind"]["Call"]
        if which == "domain":
            # The third chained comparison binder carries the upper limit.
            chain = decl["requires"][0]["prop"]["kind"]["Binary"][1]["kind"]["Binary"][2]
            for _ in range(2):
                chain = chain["kind"]["Let"][2]
            literal = chain["kind"]["Let"][1]["kind"]
            require(literal == {"Int": "8"}, "missing original maximum")
            literal["Int"] = "7"
        elif which == "operand":
            call[1][2]["kind"] = {"Local": decl["params"][2]}
        elif which == "return":
            require(op[0] == "BitOr", "missing original bitwise OR")
            op[0] = "BitAnd"
        elif which == "measure":
            decl["decreases"][0]["kind"] = {"Local": decl["params"][1]}
        elif which == "scope":
            call[1][2]["kind"] = {"Bound": binding["id"] + 1}
        else:
            raise ValueError("unknown control")
        declarations_copy = core["spec_fns"].copy()
        declarations_copy[index] = decl
        return declarations(dict(core, spec_fns=declarations_copy))

    try:
        changed("scope")
    except ValueError as err:
        require(str(err) == "out-of-scope Core binder", "unrelated scope refusal")
    else:
        raise ValueError("an unbound recursive operand was accepted")
    counterexamples = f"""
import ScopedWordRelease
open NativeProof.ScopedWordCore SignedWord

def zeroCalls : Calls := fun _ _ => 0
def emptyEnv : Locals := fun _ => 0
def oneByte : Args := ⟨[1],0,1⟩
def eightBytes : Args := ⟨List.replicate 8 0,0,8⟩

theorem tightened :
    eval zeroCalls eightBytes emptyEnv pre ∧
    ¬ eval zeroCalls eightBytes emptyEnv {changed("domain")["PRE"]} := by
  simp [eightBytes, pre, eval, assign, Makoto.Seq.len]

theorem unchangedCount :
    eval zeroCalls oneByte emptyEnv operand = 0 ∧
    eval zeroCalls oneByte emptyEnv {changed("operand")["OPERAND"]} = 1 := by decide

theorem wrongMeasure :
    eval zeroCalls oneByte emptyEnv measure = 1 ∧
    eval zeroCalls oneByte emptyEnv {changed("measure")["MEASURE"]} = 0 := by decide

theorem wrongWord :
    eval zeroCalls oneByte emptyEnv body = 1 ∧
    eval zeroCalls oneByte emptyEnv {changed("return")["BODY"]} = 0 := by
  simp [oneByte, body, eval, assign, zeroCalls]
  decide
"""
    run_module(lean_bin, env, work, "ScopedWordEdits", counterexamples)


def arguments(description):
    cli = argparse.ArgumentParser(description=description)
    cli.add_argument("--package", type=Path, required=True)
    cli.add_argument("--archive", type=Path, required=True)
    cli.add_argument("--harness", type=Path)
    cli.add_argument("--lean-bin", type=Path)
    cli.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL / ".lake/build/lib/lean")
    return cli.parse_args()


if __name__ == "__main__":
    qualify_release(arguments(__doc__), check_word)
