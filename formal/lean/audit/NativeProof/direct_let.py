"""Compare scoped Ukehi terms, errors and retained lowering state with DirectLet.run."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from boolean_traversal import lean_node
from norito_radix import compile_adapter

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"


def bind(i, kind, value, body):
    return ("let", i, kind, value, body)


# IDs 0..5 are declared parameters, 6 is an existing local, and 7 and 8
# can be bound by fresh lets. Each scenario starts from the same empty cache.
NESTED = bind(7, "ints", 2, bind(8, "ints", 7, 8))
BODY_FAIL = bind(7, "int", 0, bind(8, "ints", 2, "unsupported"))
EQUAL = ("eq", bind(7, "int", 5, 7), bind(7, "int", 0, 7))
SCENARIOS = {
    "nested": [NESTED, 7, 8, bind(7, "int", 6, 7)],
    "shared": [bind(7, "ints", 2, bind(8, "ints", 2, 7))],
    "prop": [("hyp", bind(7, "prop", 4, 7))],
    "bool": [bind(7, "bool", 3, 7), ("hyp", bind(7, "bool", 3, 7))],
    "bad_carrier": [bind(7, "int", 1, 2), 1, 7],
    "element": [bind(7, "bools", 1, 7)],
    "bool_prop": [bind(7, "bool", 4, 7)],
    "local_collision": [bind(6, "ints", 1, 2), 6],
    "bound_collision": [bind(0, "ints", 1, 2), 0],
    "nested_collision": [bind(7, "int", 0, bind(7, "ints", 1, 7)), 7],
    "self_reference": [bind(7, "int", 7, 2), 7],
    "rhs_failure": [bind(7, "ints", bind(8, "ints", 1, "unsupported"), 2), 8, 7],
    "invalid_body": [bind(7, "int", 0, 8), 7],
    "failed_hypothesis": [("hyp", BODY_FAIL), 7, 8, bind(7, "ints", 2, 7)],
    "sibling_equality": [EQUAL, ("hyp", EQUAL), 7],
    "mixed_operands": [("eq", bind(7, "ints", 1, 7), bind(7, "int", 5, 7)),
                       ("eq", bind(7, "ints", 1, 7), bind(7, "int", 0, "unsupported")), 7],
}
KINDS = {
    "int": ("Carrier::Int", ".int"), "bool": ("Carrier::Bool", ".bool"),
    "prop": ("Carrier::Prop", ".prop"), "ints": ("Carrier::List(Box::new(Carrier::Int))", "(.list 0)"),
    "bools": ("Carrier::List(Box::new(Carrier::Bool))", "(.list 1)"),
}

# Each negative control has a specific distinguishing fixture.
MUTATIONS = {
    "carrier": ("!value.has_carrier(carrier)", "(!value.has_carrier(carrier) && false)", "bad_carrier"),
    "element": ("if element == t.as_ref()", "if { let _ = (element, t); true }", "element"),
    "local": ("|| self.locals.contains_key(&binder.id)", "", "local_collision"),
    "bound": ("|| self.bound.contains_key(&binder.id)", "", "bound_collision"),
    "early_guard": ("let value = self.term(value, child)?;",
                    "if self.bound.contains_key(&binder.id) { return Err(TYPE.into()); } "
                    "let value = self.term(value, child)?;", "bound_collision"),
    "wrong_value": ("self.locals.insert(binder.id, value);",
                    "self.locals.insert(binder.id, Value::Int(self.constant(0)));", "nested"),
    "cleanup": ("self.locals.remove(&binder.id);",
                "if result.is_ok() { self.locals.remove(&binder.id); }", "failed_hypothesis"),
    "rollback": ("let result = self.term(body, child);",
                 "let roots = self.length_facts.len(); let result = self.term(body, child); "
                 "if result.is_err() { self.length_facts.truncate(roots); }", "failed_hypothesis"),
    "wrong_error": ("let result = self.term(body, child);",
                    "let result = self.term(body, child).map_err(|_| LowerError::InvalidOrLimit(TYPE));",
                    "rhs_failure"),
    "visit_right_first": ("let a = self.term(left, child)?;\n                let b = self.term(right, child)?;",
                          "let b = self.term(right, child)?; let a = self.term(left, child)?;", "sibling_equality"),
    "early_type_error": ("let a = self.term(left, child)?;",
                         "let a = self.term(left, child)?; "
                         "if *op == Op::Eq && !matches!(&a, Value::Int(_)) { return Err(TYPE.into()); }",
                         "mixed_operands"),
}


def expression(e):
    if isinstance(e, int):
        return f"ids[{e}].var()", f"(.var {e})"
    if e == "unsupported":
        return "Term::NoneLit(Carrier::Int)", ".unsupported"
    _, i, tag, value, body = e
    rust_value, lean_value = expression(value)
    rust_body, lean_body = expression(body)
    rust_kind, lean_kind = KINDS[tag]
    return (f"let_expr(&ids[{i}], {rust_kind}, {rust_value}, {rust_body})",
            f"(.letE {i} {lean_kind} {lean_value} {lean_body})")


def step(e):
    hyp = isinstance(e, tuple) and e[0] == "hyp"
    if hyp:
        e = e[1]
    if isinstance(e, tuple) and e[0] == "eq":
        a, p = expression(e[1])
        b, q = expression(e[2])
        rust, lean = f"ukehi::term::infix(Op::Eq, {a}, {b})", f"(.eq {p} {q})"
    else:
        rust, lean = expression(e)
        lean = f"(.value {lean})"
    flag = str(hyp).lower()
    return f"({flag}, {rust})", f"({flag}, {lean})"


def observed(work, mutations):
    complete = LOWER.read_text()
    source = complete.split("fn directions(", 1)[0].replace("//!", "//")
    observer = (HERE / "direct_let.rs").read_text()
    generated = ["#![allow(unused_imports, dead_code)]"]
    calls = []
    versions = {"original": source}
    if mutations:
        for name, (old, new, _) in MUTATIONS.items():
            if source.count(old) != 1:
                raise ValueError(f"expected one production mutation site for {name}")
            versions[name] = source.replace(old, new)
    for name, body in versions.items():
        tests = []
        for key, scenario in SCENARIOS.items():
            steps = ", ".join(step(e)[0] for e in scenario)
            tests.append(f'println!("{{}}", observe(|ids| vec![{steps}]));')
        generated.append(f"mod {name} {{\n{body}\n{observer}\npub fn run() {{\n" +
                         "\n".join(tests) + "\n}\n}")
        calls.append(f"{name}::run();")
    for module in ("lower", "lower_prefix", "search"):
        text = complete if module == "lower" else LOWER.with_name(module + ".rs").read_text()
        (work / (module + ".rs")).write_text(text)
        generated.append(f"mod {module};")
    (work / "matrices.rs").symlink_to(HERE / "direct_let_matrices.rs")
    generated.append("mod matrices;")
    calls.append('println!("{}", matrices::observe());')
    main = work / "main.rs"
    main.write_text("\n".join([*generated, "fn main() {", *calls, "}"]))
    binary = compile_adapter(work, main, "direct-let")
    lines = iter(subprocess.check_output([binary], text=True).splitlines())
    output = {name: {key: json.loads(next(lines)) for key in SCENARIOS} for name in versions}
    matrices = json.loads(next(lines))
    if next(lines, None) is not None:
        raise ValueError("unexpected output after scoped-let fixtures")
    return output, matrices


def lean_value(v):
    tag, *args = v
    return "(" + " ".join([f".{tag}", *map(str, args)]) + ")"


def lean_snapshot(s):
    result, used, cache, locals_, lengths, graph = s
    status = f"(.ok {lean_value(result[1])})" if result[0] == "ok" else f".{result[0]}"
    def slots(items):
        return "[" + ", ".join("none" if v is None else f"some {lean_value(v)}" for v in items) + "]"
    return (f"⟨{status}, {used}, {slots(cache)}, {slots(locals_)}, {lengths}, "
            f"[{', '.join(map(lean_node, graph))}]⟩")


LEAN = """import audit.NativeProof.MutableScopedEquality
import audit.NativeProof.ScopedPremises
open NativeProof BinderRead DirectLet

def bound : Nat → Option (Nat × Kind)
  | 0 => some (0,.int) | 1 => some (1,.list 0) | 2 => some (2,.list 0)
  | 3 => some (3,.bool) | 4 => some (4,.prop) | 5 => some (5,.int) | _ => none
def locals (i : Nat) : Option Val := if i = 6 then some (.int [9,0,0,0,0,0,0]) else none
inductive Input where | value (e : Expr) | eq (p q : Expr)
def lowerInput (l : Locals) (s : State) : Input → Locals × State × Except DirectLet.Error Val
  | .value e => runMutable bound 64 l s e
  | .eq p q => MutableScopedEquality.compare bound 64 l s p q
inductive Status where | ok (v : Val) | invalid | unsupported deriving DecidableEq
def status (premise : Bool) : Except DirectLet.Error Val → Status
  | .ok (.prop i) => .ok (.prop i)
  | .ok v => if premise then .invalid else .ok v
  | .error .invalid => .invalid
  | .error .unsupported => .unsupported
structure Snapshot where
  result : Status
  used : List Nat
  cached : List (Option Val)
  localValues : List (Option Val)
  roots : List Nat
  graph : List (ScalarNodes.Node (List Int))
  deriving DecidableEq
def trace (l : Locals) (s : State) : List (Bool × Input) → List Snapshot
  | [] => []
  | (hyp,e)::more =>
      let (nextLocals,next,r) := lowerInput l s e
      ⟨status hyp r, next.used, (List.range 6).map next.cache, (List.range 9).map nextLocals,
        next.lengths, next.arena.nodes⟩ :: trace nextLocals next more
"""


def check(work, data, matrices):
    proof = [LEAN]
    for key, scenario in SCENARIOS.items():
        seq = ", ".join(step(e)[1] for e in scenario)
        proof.append(f"def case_{key} := trace locals (BinderTrace.initial 6 64) [{seq}]")
    for name, scenarios in data.items():
        for key, trace in scenarios.items():
            if name != "original" and key != MUTATIONS[name][2]:
                continue
            relation = "=" if name == "original" else "≠"
            want = ", ".join(map(lean_snapshot, trace))
            proof.append(f"theorem {name}_{key} : case_{key} {relation} [{want}] := by decide +kernel")
    # Evaluate the two signed Rust rows under declaration assignments in both
    # orders. The emitted conjunction must distinguish unequal integers.
    (result, used, _, _, _, nodes) = data["original"]["sibling_equality"][0]
    if used != [5, 0] or result[0] != "ok" or result[1][0] != "prop":
        raise ValueError("sibling lets did not produce a proposition in first-use order")
    for x, y in [(8, 8), (13, -4), (-4, 13)]:
        values = []
        for kind, *args in nodes:
            if kind == "atom":
                row, = args
                values.append(sum(a*b for a,b in zip(row, [1,y,x,0,0,0,0], strict=True)) >= 0)
            elif kind == "conj":
                a, b = args
                values.append(values[a] and values[b])
            else:
                raise ValueError("unexpected sibling comparison node")
        if values[result[1][1]] != (x == y):
            raise ValueError("wrong truth value at sibling comparison root")
    # Compare complete serialized branches, including retained length facts
    # and the reordering from first-use to declaration order.
    goals = ["[opaqueBody (.list 0), .var 30]", "[opaqueBody (.list 0)]", "[opaqueBody .int, .var 30]"]
    proof.append("open ScopedPremises.Cases")
    for goal, rows in zip(goals, matrices, strict=True):
        expected = "none" if rows is None else f"some {rows}"
        proof.append(f"example : (observe {goal}).map (fun t => t.2.2) = {expected} := by cbv")
    unit = work / "Checked.lean"
    unit.write_text("\n".join(proof) + "\n")
    def lake(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=FORMAL, text=True).strip()
    libraries = [str(work), os.environ.get("LEAN_PATH"), lake("printenv", "LEAN_PATH")]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(p for p in libraries if p)}
    subprocess.run([lake("which","lean"), "-DwarningAsError=true", "-o", "Checked.olean", unit.name],
                   cwd=work, env=env, check=True)
    subprocess.run([lake("which","leanchecker"), "Checked"], cwd=work, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-direct-let-") as directory:
        work = Path(directory)
        data, matrices = observed(work, opts.mutations)
        check(work, data, matrices)
    steps = sum(map(len, SCENARIOS.values()))
    print(f"Lean matched {steps} calls in {len(SCENARIOS)} scoped-let scenarios and three complete "
          f"goal translations, and distinguished {len(data)-1} compiled mutations.")
