#!/usr/bin/env python3
"""Check concrete runs of the actual embedded kernel against Core and limb semantics."""
import argparse
import core_types
import core_decode_audit
import core_memory
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parents[2]
ROOT = FORMAL.parent.parent
TARGETS = {
    "add_at": ["RefMut", "Value", "Value"],
    "add_product": ["RefMut", "Value", "Value", "Value"],
    "greater": ["Ref", "Ref"],
    "contradiction": ["Ref", "Ref", "Value"],
}
OPS = {"Add": "add", "Sub": "sub", "Mul": "mul", "Div": "div", "BitAnd": "mask",
       "Shr": "shr", "Eq": "eq", "Ne": "ne", "Lt": "lt", "Le": "le", "Gt": "gt"}


def only(obj):
    (item,) = obj.items()
    return item


def fields(obj, *keys):
    if set(obj) != set(keys):
        raise ValueError(f"unsupported fields {obj.keys()}, expected {keys}")
    return [obj[k] for k in keys]


def seq(xs):
    return "[" + ", ".join(xs) + "]"


def natural(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected unsigned number")
    return str(n)


def boolstr(b):
    if type(b) is not bool:
        raise ValueError("expected bool")
    return str(b).lower()


def operand(obj, typed=False):
    tag, v = only(obj)
    if tag == "Copy":
        return "(.copy " + natural(v) + ")"
    if tag == "Const":
        head, x = only(v)
        if head == "Bool":
            return f"(.bool {boolstr(x)})" if typed else f"(.const (.flag {boolstr(x)}))"
        if head == "Int":
            ty, num = fields(x, "ty", "value")
            widths = {"U32": 32, "U64": 64, "Usize": 64}
            if ty in widths and int(num) < 2**widths[ty]:
                value = natural(int(num))
                return (f"(.number {core_types.TAGS[ty]} {value})" if typed
                        else f"(.const (.word {value}))")
    raise ValueError(f"unsupported operand {obj}")


def place(obj):
    var, projections = fields(obj, "local", "proj")
    if not projections:
        return f"⟨{natural(var)}, none⟩"
    if len(projections) == 1 and set(projections[0]) == {"Index"}:
        return f"⟨{natural(var)}, some {natural(projections[0]['Index'])}⟩"
    raise ValueError(f"unsupported projection {projections}")


def expr(obj, typed=False):
    def atom(x):
        return operand(x, typed)

    tag, x = only(obj)
    if tag == "Use":
        return f"(.use {atom(x)})"
    if tag in ("Len", "Load"):
        return f"(.{tag.lower()} {place(x)})"
    if tag == "Binary":
        op, left, right = fields(x, "op", "lhs", "rhs")
        return f"(.binary .{OPS[op]} {atom(left)} {atom(right)})"
    if tag == "Unary":
        op, a = fields(x, "op", "arg")
        if op == "Not":
            return f"(.neg {atom(a)})"
    if tag == "Array":
        return "(.array " + seq(map(atom, x)) + ")"
    if tag == "Repeat":
        elem, n = fields(x, "elem", "len")
        return f"(.repeat {atom(elem)} {natural(n)})"
    raise ValueError(f"unsupported expression {obj}")


def block(stmts, program, typed=False):
    def atom(x):
        return operand(x, typed)

    def translate(node):
        kind, _, _ = fields(node, "kind", "span", "site")
        tag, x = only(kind)
        if tag == "Let":
            dst, v = fields(x, "dst", "rv")
            return f"(.letv {natural(dst)} {expr(v, typed)})"
        if tag == "Assign":
            p, a = fields(x, "place", "src")
            return f"(.assign {place(p)} {atom(a)})"
        if tag == "BoundsCheck":
            d, i, p = fields(x, "dst", "index", "place")
            return f"(.bounds {natural(d)} {atom(i)} {place(p)})"
        if tag == "If":
            c, a, b = fields(x, "cond", "then_block", "else_block")
            return f"(.branch {atom(c)} {block(a, program, typed)} {block(b, program, typed)})"
        if tag == "While":
            hd, c, body, _, _ = fields(x, "head", "cond", "body", "invariants", "decreases")
            return f"(.loop {block(hd, program, typed)} {atom(c)} {block(body, program, typed)})"
        if tag == "Return":
            v, = fields(x, "value")
            return f"(.ret {atom(v)})"
        if tag == "Call":
            d, callee, args, ghosts = fields(x, "dst", "callee", "args", "ghost_args")
            fn, = fields(callee, "Fn")
            name = program[fn]["name"]["name"]
            if name not in TARGETS or ghosts or len(args) != len(TARGETS[name]):
                raise ValueError("unrecognized callee signature")
            operands = []
            for argument, mode in zip(args, TARGETS[name], strict=True):
                kind, a = only(argument)
                if kind == "Value" and mode == "Value":
                    operands.append("(.value " + atom(a) + ")")
                elif (kind, mode) in (("Shared", "Ref"), ("Mut", "RefMut")):
                    var, proj = fields(a, "local", "proj")
                    if proj:
                        raise ValueError("reference to a projection")
                    lean = "shared" if kind == "Shared" else "mutable"
                    operands.append(f"(.{lean} {natural(var)})")
                else:
                    raise ValueError("argument mode mismatch")
            return f"(.call {natural(d)} {natural(fn)} {seq(operands)})"
        raise ValueError(f"unsupported executable statement {tag}")
    return seq(map(translate, stmts))


def declaration(program):
    decl = ["def actual : Nat → Option Fn"]
    ids = {}
    types = ["Bool", {"Int": "U64"}, {"Int": "Usize"}, {"Slice": {"Int": "U64"}},
             {"Array": [{"Int": "U64"}, 4]}, {"Array": [{"Int": "U64"}, 7]}]
    for i, f in enumerate(program):
        name = f["name"]["name"]
        if f["name"]["module"] != "main" or name not in TARGETS:
            continue
        if f["intrinsic"] or f["effects"] or f["ret"] != "Bool" or name in ids:
            raise ValueError("unexpected kernel function")
        if f["params"] != [{"local": n, "mode": mode} for n, mode in enumerate(TARGETS[name])]:
            raise ValueError("noncanonical parameter frame")
        if any(local["ty"] not in types or local["ghost"] for local in f["locals"]):
            raise ValueError("unknown kernel local")
        ids[name] = i
        decl.append(f"| {i} => some ⟨{len(f['locals'])}, {block(f['body'], program)}⟩")
    if set(ids) != set(TARGETS):
        raise ValueError("missing kernel function")
    return "\n".join(decl + ["| _ => none", core_types.prepare(program, ids, block)]), ids


def words(xs):
    return "(.words " + seq(map(natural, xs)) + ")"


def vectors():
    base = 2**32
    digits = [base-1]*7
    cases = []
    for i in range(7):
        for carry in (0, 1, 2**64 - 1):
            cases.append(dict(op="add_at", digits=digits, offset=i, value=carry))
        for old, new in ((0, 1), (1, 0)):
            a = [base-1]*i + [old] + [0]*(6-i)
            b = [0]*i + [new] + [0]*(6-i)
            cases.append(dict(op="greater", left=a, right=b))
    cases.append(dict(op="greater", left=digits, right=digits))
    for lo, hi, weight in ((1, 0, 1), (2**64-1, 2**63-1, 1), (2**64-1, 2**63, 2**63-1)):
        for start in (digits, [0]*7):
            cases.append(dict(op="add_product", digits=start, lo=lo, hi=hi, weight=weight))
    return cases


def matrix(rows, weights):
    if not rows or not rows[0] or len(rows) != len(weights) or any(len(r) != len(rows[0]) for r in rows):
        raise ValueError("expected a nonempty rectangular matrix with one weight per row")
    if len(rows)*len(rows[0]) > 65536 or any(type(w) is not int or not 0 <= w < 2**63 for w in weights):
        raise ValueError("matrix exceeds native evidence bounds")
    cells, selected, wire = [], [], []
    for row, w in zip(rows, weights, strict=True):
        if any(type(x) is not int or not -(2**127) <= x < 2**127 for x in row):
            raise ValueError("coefficient outside i128")
        if w == 0:
            continue
        selected.append(w)
        encoded = []
        for x in row:
            lo, hi = abs(x) % 2**64, abs(x) // 2**64
            cells += [int(x < 0),lo,hi]
            encoded.append(f"⟨{boolstr(x<0)}, {lo}, {hi}⟩")
        wire.append(f"({w}, fun j => ({seq(encoded)} : List Cell)[j]?.getD ⟨false,0,0⟩)")
    case = dict(op="contradiction", weights=selected, columns=len(rows[0]), cells=cells)
    # The production entry additionally rejects an empty selection.
    return case, f"(!({seq(wire)} : Wire).isEmpty && limbCheck {seq(wire)} {len(rows[0])-1})"


# A direct closure with 64 projected variables and the constant column
# takes 4577 guarded Core steps. This limit only applies to the Lean
# audit evaluator. Production replay and proof search set their own bounds.
MATRIX_PATH_FUEL = 8192


def matrix_observation(case, ids):
    args = [words(case["cells"]), words(case["weights"]), f"(.word {natural(case['columns'])})"]
    return f"observe actual {MATRIX_PATH_FUEL} {ids['contradiction']} {seq(args)} none"


def direct_width_control(ids):
    # Exercise the row produced by lower.rs when every branch closes and
    # all MAX_VARS columns survive. This is an execution regression only.
    result = []
    for width in (62, 64):
        row = [-1] + [0] * width
        call, _ = matrix([row], [1])
        result.append(f"""#eval show IO Unit from do
  unless decide ({matrix_observation(call, ids)} = some (.flag true, none)) do
    throw (IO.userError "direct closure failed at {width} projected variables")
""")
    return "\n".join(result)


def proof(case, observed, ids, model=None):
    ok = boolstr(observed["ok"])
    name = case["op"]
    if name == "contradiction":
        return f"{matrix_observation(case, ids)} = some (.flag {ok}, none)", f"({model}) = {ok}"
    if name in ("add_at", "add_product"):
        args = [words(case["digits"])]
        fields_ = ("offset", "value") if name == "add_at" else ("lo", "hi", "weight")
        args += ["(.word " + natural(case[k]) + ")" for k in fields_]
        actual = f"some (.flag {ok}, some {words(observed['digits'])})"
        d = seq(map(natural, case["digits"]))
        model = (f"addAt {d} {case['offset']} {case['value']}" if name == "add_at"
                 else f"applyTerms {d} (productTerms {case['lo']} {case['hi']} {case['weight']})")
        reference = f"({model}) = " + (f"some {seq(map(natural, observed['digits']))}" if observed["ok"] else "none")
        mutable = "(some 0)"
    else:
        actual = f"some (.flag {ok}, none)"
        mutable = "none"
        if name != "greater":
            raise ValueError(f"unexpected observation {name}")
        args = [words(case[k]) for k in ("left", "right")]
        model = f"greater {seq(map(natural,reversed(case['left'])))} {seq(map(natural,reversed(case['right'])))}"
        reference = f"({model}) = {ok}"
    return f"observe actual 4096 {ids[name]} {seq(args)} {mutable} = {actual}", reference


def runtime_observation(case, observed, ids):
    name = case["op"]
    if name == "contradiction":
        params = [words(case["cells"]), words(case["weights"]), f"(.number .size {natural(case['columns'])})"]
    elif name == "greater":
        params = [words(case[k]) for k in ("left", "right")]
    elif name == "add_at":
        params = [words(case["digits"]), f"(.number .size {natural(case['offset'])})",
                  f"(.number .word {natural(case['value'])})"]
    else:
        params = [words(case["digits"])] + [f"(.number .word {natural(case[k])})" for k in ("lo","hi","weight")]
    steps = int(natural(observed["steps"]))
    watched = "(some 0)" if name in ("add_at", "add_product") else "none"
    referent = "none" if observed["digits"] is None else "some " + words(observed["digits"])
    run = f"RuntimeMachine.invoke actualTyped {2*steps+4}"
    call = f"{ids[name]} {seq(params)} {watched}"
    yield f"{run} RuntimeEntry.maxDepth {steps} {call} = some ⟨{boolstr(observed['ok'])}, {referent}, {steps}⟩"
    # The single-cell case fixes the exact step boundary. The product
    # invokes add_at and additionally requires a second call frame.
    if name == "contradiction" and case["cells"] == [1,1,0] and case["weights"] == [1] and case["columns"] == 1:
        yield f"{run} RuntimeEntry.maxDepth {steps-1} {call} = none"
    if name == "add_product" and case["lo"] == 1 and case["weight"] == 1 and case["digits"] == [0]*7:
        yield f"{run} 1 {steps} {call} = none"


def control_paths(ids):
    # Each theorem quantifies over the input portions that can vary on this
    # path. A solver-free cbv proof reduces the actual lifted instructions.
    at, product = ids["add_at"], ids["add_product"]
    gt, check = ids["greater"], ids["contradiction"]
    paths = [
        ("emptyWeights", "(cells : List Nat) (cols : Nat)", 160, check,
         "[.words cells, .words [], .word cols]", "none", ".flag false, none"),
        ("zeroCols", "(cells : List Nat) (a b : Nat)", 160, check,
         "[.words cells, .words [a,b], .word 0]", "none", ".flag false, none"),
        ("oversizedColumnCount", "(cells : List Nat) (w : Nat)", 160, check,
         "[.words cells, .words [w], .word 65537]", "none", ".flag false, none"),
        ("badSize", "(a b w : Nat)", 160, check,
         "[.words [a,b], .words [w], .word 1]", "none", ".flag false, none"),
        ("zeroWeight", "(a b c : Nat)", 180, check,
         "[.words [a,b,c], .words [0], .word 1]", "none", ".flag false, none"),
        ("skippedCell", "(a b c : Nat)", 260, check,
         "[.words [a,b,c,1,1,0], .words [0,1], .word 1]", "none", ".flag true, none"),
        ("zeroCarry", "(ds : List Nat) (j : Nat)", 160, at,
         "[.words ds, .word j, .word 0]", "(some 0)", ".flag true, some (.words ds)"),
        ("pastEnd", "(ds : List Nat) (v : Nat)", 90, at,
         "[.words ds, .word 7, .word (v+1)]", "(some 0)", ".flag false, some (.words ds)"),
        ("oversizedDigit", "(a b c d e f : Nat)", 64, at,
         "[.words [4294967296,a,b,c,d,e,f], .word 0, .word 1]", "(some 0)",
         ".flag false, some (.words [4294967296,a,b,c,d,e,f])"),
        ("zeroProduct", "(ds : List Nat)", 320, product,
         "[.words ds, .word 0, .word 0, .word 2]", "(some 0)", ".flag true, some (.words ds)"),
        ("highest", "(a b c d e f g h i j k l : Nat)", 160, gt,
         "[.words [a,b,c,d,e,f,1], .words [g,h,i,j,k,l,0]]", "none", ".flag true, none"),
        ("highPositive", "(a b c d e f g h i j k l v : Nat)", 100, gt,
         "[.words [a,b,c,d,e,f,v+1], .words [g,h,i,j,k,l,0]]", "none", ".flag true, none"),
    ]
    theorems = []
    for name, args, fuel, fn, values, ref, result in paths:
        theorems.extend([
            f"theorem {name} {args} : observe actual {fuel} {fn} {values} {ref} = some ({result}) := by cbv",
            f"run_cmd checkNativeProofAxioms `{name}",
        ])
    return theorems


def comparison_proof(function):
    return f"""
theorem exactComparator : actual {function} = some Comparison.compiled := by rfl
theorem comparatorAll (x y : Comparison.Digits) (extra : Nat) :
    observe actual (extra+107) {function} [.words x.words, .words y.words] none =
      some (.flag (greater x.words.reverse y.words.reverse), none) :=
  Comparison.all_digits actual {function} exactComparator x y extra
theorem comparatorOrder (x y : Comparison.Digits) (extra : Nat) (nx : Normal x.words) (ny : Normal y.words) :
    observe actual (extra+107) {function} [.words x.words, .words y.words] none =
      some (.flag (eval y.words < eval x.words), none) :=
  Comparison.word_order actual {function} exactComparator x y extra nx ny
run_cmd checkNativeProofAxioms `exactComparator
run_cmd checkNativeProofAxioms `comparatorAll
run_cmd checkNativeProofAxioms `comparatorOrder
"""


def addition_proof(function):
    return f"""
theorem exactAdder : actual {function} = some Addition.compiled := by rfl
theorem adderAll (x : Comparison.Digits) (k v extra : Nat) (fit : v < 2^64) :
    observe actual (extra+24*(7-k)+10) {function} [.words (Addition.normalized x), .word k, .word v] (some 0) =
      some (.flag ((Addition.model (7-k) x k v).1 = 0),
        some (.words (Addition.normalized (Addition.model (7-k) x k v).2))) :=
  Addition.all_digits actual {function} exactAdder x k v extra fit
theorem adderValue (x : Comparison.Digits) (k v extra : Nat) (nx : Normal x.words) (fit : v < 2^64) (within : k ≤ 7) :
    let total := eval x.words + base^k*v
    ∃ out, observe actual (extra+24*(7-k)+10) {function} [.words x.words, .word k, .word v] (some 0) =
      some (.flag (total < base^7), some (.words out)) ∧ Normal out ∧ eval out = total % base^7 :=
  Addition.observed_value actual {function} exactAdder x k v extra nx fit within
run_cmd checkNativeProofAxioms `exactAdder
run_cmd checkNativeProofAxioms `adderAll
run_cmd checkNativeProofAxioms `adderValue
"""


def product_proof(function, adder):
    return f"""
theorem exactProduct : actual {function} = some (Product.compiled {adder}) := by rfl
theorem productAll (x : Comparison.Digits) (lo hi w extra : Nat)
    (lowWord : lo < 2^64) (highWord : hi < 2^64) (weight : w < 2^64) :
    observe actual (extra+298) {function} [.words (Addition.normalized x), .word lo, .word hi, .word w] (some 0) =
      ProductLoop.observation (ProductLoop.expected x lo hi w) :=
  ProductLoop.all_words actual {function} {adder} exactProduct exactAdder x lo hi w extra lowWord highWord weight
theorem productArithmetic (x : Comparison.Digits) (lo hi w extra : Nat)
    (lowWord : lo < 2^64) (highWord : hi < 2^64) (weight : w < 2^64) (out : List Nat)
    (ok : observe actual (extra+298) {function} [.words (Addition.normalized x), .word lo, .word hi, .word w] (some 0) =
      some (.flag true,some (.words out))) :
    Normal out ∧ eval out = eval (Addition.normalized x) + (lo + 2^64 * hi) * w :=
  ProductLoop.arithmetic actual {function} {adder} exactProduct exactAdder x lo hi w extra lowWord highWord weight out ok
run_cmd checkNativeProofAxioms `exactProduct
run_cmd checkNativeProofAxioms `productAll
run_cmd checkNativeProofAxioms `productArithmetic
"""


def matrix_template(ids):
    return f"""
theorem exactMatrix : actual {ids['contradiction']} =
    some (Matrix.compiled {ids['add_at']} {ids['add_product']} {ids['greater']}) := by rfl
theorem matrixArithmetic (m : MatrixWire.Input) (xs : List Int) (width : xs.length+1=MatrixWire.columns m) (fuel : Nat)
    (ok : observe actual fuel {ids['contradiction']} [.words (MatrixWire.cells m), .words (MatrixWire.multipliers m),
      .word (MatrixWire.columns m)] none = some (.flag true,none)) :
    ¬ (∀ r ∈ decoded (MatrixWire.full m), 0 ≤ value r.2 xs) :=
  MatrixDriver.sound actual {ids['contradiction']} {ids['add_at']} {ids['add_product']} {ids['greater']}
    exactMatrix exactAdder exactProduct exactComparator m xs width fuel ok
run_cmd checkNativeProofAxioms `exactMatrix
run_cmd checkNativeProofAxioms `matrixArithmetic

theorem fromTypedExecution (m : MatrixWire.Input) (xs : List Int) (width : xs.length+1=MatrixWire.columns m)
    (out : RuntimeFrame.Slots)
    (path : RuntimeTrace.Block actualTyped typed{ids['contradiction']}.body (RuntimeFrame.setup typed{ids['contradiction']}.locals.length
      [TypeErasure.Value.words (MatrixWire.cells m), .words (MatrixWire.multipliers m), .number .size (MatrixWire.columns m)])
      (.returned (.flag true) out)) : ¬ (∀ r ∈ decoded (MatrixWire.full m), 0 ≤ value r.2 xs) := by
  obtain ⟨fuel, ok⟩ := RuntimeTrace.acceptance actualTyped {ids['contradiction']} typed{ids['contradiction']}
    [TypeErasure.Value.words (MatrixWire.cells m), .words (MatrixWire.multipliers m), .number .size (MatrixWire.columns m)]
    out rfl (by change 3 ≤ typed{ids['contradiction']}.locals.length; decide) path
  rw [programErasure] at ok
  exact matrixArithmetic m xs width fuel ok
run_cmd checkNativeProofAxioms `fromTypedExecution

theorem fromRustArguments (rows : List (List HostMatrixSource.Coeff)) (weights : List HostMatrixSource.Weight)
    (xs : List Int) (height depth gas : Nat) (width : ∀ r ∈ rows, r.length=xs.length+1)
    (accepted : RuntimeVerdict.check actualTyped height depth gas {ids['contradiction']} rows weights = some true) :
    ¬ (∀ r ∈ rows, 0 ≤ value (HostMatrix.sourceRow r) xs) := by
  apply RuntimeVerdict.sound actualTyped height depth gas {ids['contradiction']} {ids['add_at']}
    {ids['add_product']} {ids['greater']} (by rw [programErasure]; exact exactMatrix) (by rw [programErasure]; exact exactAdder)
    (by rw [programErasure]; exact exactProduct) (by rw [programErasure]; exact exactComparator) rows weights xs width accepted
run_cmd checkNativeProofAxioms `fromRustArguments

theorem defaultInvocation (rows : List (List HostMatrixSource.Coeff)) (ws : List HostMatrixSource.Weight)
    (xs : List Int) (width : ∀ r ∈ rows, r.length=xs.length+1)
    (accepted : RuntimeVerdict.defaultCheck actualTyped {ids['contradiction']} rows ws = some true) :
    ¬ (∀ r ∈ rows, 0 ≤ value (HostMatrix.sourceRow r) xs) :=
  fromRustArguments rows ws xs _ _ _ width accepted
run_cmd checkNativeProofAxioms `defaultInvocation
"""


def core_bytes(binary, candidate=False):
    # println! adds exactly one framing LF outside the canonical JSON.
    record = subprocess.check_output([binary, "--core"])
    raw = record.removesuffix(b"\n")
    if raw == record or raw.endswith(b"\n"):
        raise ValueError("unexpected framing of canonical Core")
    check_core_pin(raw, candidate)
    return raw


def check_core_pin(raw, candidate=False):
    digest = hashlib.sha256(b"makoto.core.v1\0" + raw).hexdigest()
    host = (ROOT / "crates/kamotsu/src/native_proof/kernel.rs").read_text()
    pin = re.findall(r'const\s+AUDITED_CORE_DIGEST\s*:\s*&str\s*=\s*"([0-9a-f]{64})"\s*;', host)
    if len(pin) != 1:
        raise ValueError("missing unambiguous production AUDITED_CORE_DIGEST")
    if digest != pin[0] and not candidate:
        raise ValueError(f"Core {digest} differs from production {pin[0]}; use --candidate-core to qualify a new body")
    print(f"{'Candidate' if candidate else 'Production-pinned'} canonical Core sha256:{digest} ({len(raw)} bytes).", flush=True)



def audit(binary, where, matrices, candidate=False):
    raw = core_bytes(binary, candidate)
    program = json.loads(raw)["fns"]
    decl, ids = declaration(program)
    cases = [(c, None) for c in vectors()] + [matrix(rows, weights) for rows, weights in matrices]
    results = subprocess.check_output([binary], input="".join(json.dumps(c)+"\n" for c, _ in cases), text=True)
    report = [json.loads(line) for line in results.splitlines()]
    assertions = []
    for (c, model), observed in zip(cases, report, strict=True):
        assertions.extend(proof(c, observed, ids, model))
        assertions.extend(runtime_observation(c, observed, ids))
        if c["op"] == "contradiction" and c["cells"] == [1,1,0] and c["columns"] == 1 and c["weights"] == [1]:
            limit_args, failure = ["--max-steps", str(observed["steps"]-1)], "ResourceLimit(Steps("
        elif c["op"] == "add_product" and c["lo"] == 1 and c["weight"] == 1 and c["digits"] == [0]*7:
            limit_args, failure = ["--max-depth","1"], "ResourceLimit(CallDepth("
        else:
            continue
        control = subprocess.run([binary,*limit_args],input=json.dumps(c)+"\n",text=True,capture_output=True)
        if not control.returncode or failure not in control.stderr:
            raise ValueError(f"production resource control failed: {control}")

    intro = """import audit.NativeProof.CoreExec
import audit.NativeProof.RuntimeVerdict
import audit.NativeProof.Axioms
open NativeProof NativeProof.Limbs NativeProof.CoreExec
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
    text = [intro, decl, direct_width_control(ids)]
    for i, a in enumerate(assertions):
        text += [f"theorem case{i} : {a} := by decide +kernel", f"run_cmd checkNativeProofAxioms `case{i}"]
    (where / "Observed.lean").write_text("\n".join(text))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(where), str(FORMAL / ".lake/build/lib/lean")]))
    controls = control_paths(ids)
    (where / "Control.lean").write_text(
        "import Observed\nimport audit.NativeProof.MatrixDriver\n" + intro
        + "\n".join(controls) + "\n" + comparison_proof(ids["greater"]) + addition_proof(ids["add_at"])
        + product_proof(ids["add_product"], ids["add_at"]) + matrix_template(ids)
    )
    lean, checker = [subprocess.check_output(["lake", "env", "which", tool], cwd=FORMAL, text=True).strip()
                     for tool in ("lean", "leanchecker")]
    for module in ("Observed", "Control"):
        subprocess.run([lean, "-DwarningAsError=true", "-o", module+".olean", module+".lean"],
                       cwd=where, env=env, check=True)
        subprocess.run([checker, module], cwd=where, env=env, check=True)
    core_decode_audit.check(where, raw, ids, lean, checker, env)
    if not candidate:
        core_memory.check(where, ids, lean, checker, env)
    print(f"Checked {len(cases)} actual verdicts, mutable values and step counts against typed execution, extracted Core and limbs, "
          f"{len(controls)//2} symbolic paths, and universal comparison, carry addition, product accumulation and matrix contradiction.")


def runner(prebuilt=None):
    if prebuilt:
        return prebuilt.resolve(strict=True)
    build = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "kamotsu", "--example", "native_kernel_audit",
         "--message-format=json-render-diagnostics"], cwd=ROOT, text=True,
    )
    exe, = [record["executable"] for record in map(json.loads, build.splitlines())
            if record.get("executable") and record["target"]["name"] == "native_kernel_audit"]
    return Path(exe)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, help="prebuilt native_kernel_audit executable")
    parser.add_argument("--candidate-core", action="store_true",
                        help="qualify a new runner-emitted Core without enforcing the current production digest")
    parser.add_argument("--matrix", type=Path, action="append", default=[], help="additional JSON {rows, weights} matrix")
    args = parser.parse_args()
    exe = runner(args.runner)
    huge = 2**127-1
    matrices = [([[-1]], [1]), ([[1]], [0]), ([[-1, 1], [0, -1]], [1, 1]),
                ([[-1, 1], [0, 0]], [1, 1]), ([[-2**127, huge], [huge, -huge]], [2**63-1]*2)]
    for source in args.matrix:
        m = json.loads(source.read_bytes())
        matrices.append((m["rows"], m["weights"]))
    with tempfile.TemporaryDirectory(prefix="makoto-extracted-core-") as tmp:
        audit(exe, Path(tmp).resolve(), matrices, args.candidate_core)
