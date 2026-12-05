"""Independently project all recursive bodies in a released Core program into typed Lean expressions."""
import copy
from dataclasses import dataclass
from pathlib import Path

import recursive_domains as domains
from recursive_core_types import Types, conjunction, identifier, limits, split_type
from scoped_word import arguments, qualify_release, require

INT = "MathInt"
BOOL = "Bool"


def slot(seq, n):
    require(type(n) is int and 0 <= n < len(seq), f"invalid Core slot {n!r}")
    return seq[n]


def spec_name(decl):
    q = decl["name"]
    return f"m_{identifier(q['module'])}.sf_{identifier(q['name'])}"


def number(n):
    return f"({n} : Int)"


def operands(args, arity):
    require(isinstance(args, list) and len(args) == arity, f"expected {arity} Core operands")
    return args


def tuple_args(values):
    return "⟨" + ",".join(values) + "⟩"


@dataclass
class Site:
    arguments: list
    path: tuple


class Core:
    def __init__(self, program, index):
        self.table = program["spec_fns"]
        self.types = Types(program)
        self.index = index
        self.decl = slot(self.table, index)
        self.name = spec_name(self.decl)
        self.params = {}
        for position, key in enumerate(self.decl["params"]):
            require(key not in self.params, "duplicate Core parameter")
            self.params[key] = (slot(self.decl["locals"], key)["ty"], f"p{position}")
        self.sites = []

    def expr(self, node, want, env, path, rec):
        require(node["ty"] == want and type(node["kind"]) is dict and len(node["kind"]) == 1,
                f"invalid Core node for {want}")
        self.types.lean(want)
        op, p = next(iter(node["kind"].items()))

        def read(n, t, route=path):
            return self.expr(n, t, env, route, rec)

        def typed(n):
            return read(n, n["ty"])

        if op in ("Local", "Bound"):
            table = self.params if op == "Local" else env
            require(type(p) is int and p in table and table[p][0] == want, f"unknown or mistyped {op} {p}")
            require(want != BOOL, "unsupported stored Boolean")
            return table[p][1]
        if op == "Int":
            n = int(p)
            require(str(n) == p, "noncanonical integer literal")
            if want != INT:
                kind, word = split_type(want)
                require(kind == "Int" and limits(word)[0] <= n <= limits(word)[1], "out-of-range Core literal")
            return number(n)
        if op == "Bool":
            require(want == BOOL and type(p) is bool, "invalid Boolean")
            return "True" if p else "False"
        if op == "Binary":
            operator, a, b = operands(p, 3)
            logic = {"And": "∧", "Or": "∨"}
            cmp = {"Eq": "=", "Ne": "≠", "Lt": "<", "Le": "≤", "Gt": ">", "Ge": "≥"}
            arith = {"Add": "+", "Sub": "-", "Mul": "*", "Div": "/", "Mod": "%"}
            if operator in logic:
                require(want == BOOL, "mistyped connective")
                left = read(a, BOOL)
                test = left if operator == "And" else f"¬ ({left})"
                right = read(b, BOOL, path + (("guard", test),))
                if rec:
                    return f"(if {left} then {right} else False)" if operator == "And" else f"(if {left} then True else {right})"
                return f"({left} {logic[operator]} {right})"
            if operator in cmp:
                ty = a["ty"]
                require(want == BOOL and (ty == INT or split_type(ty)[0] == "Int"), "mistyped comparison")
                return f"({read(a,ty)} {cmp[operator]} {read(b,ty)})"
            require(operator in arith and want == INT, "unsupported Core arithmetic")
            return f"({read(a, INT)} {arith[operator]} {read(b, INT)})"
        if op == "If":
            g, a, b = operands(p, 3)
            c = read(g, BOOL)
            yes = read(a, want, path + (("guard", c),))
            no = read(b, want, path + (("guard", f"¬ ({c})"),))
            return f"(if {c} then {yes} else {no})"
        if op in ("Let", "Forall"):
            if op == "Forall":
                binders, body = operands(p, 2)
                b, = operands(binders, 1)
                require(want == BOOL and b["ty"] == INT, "unsupported quantified binder")
            else:
                b, rhs, body = operands(p, 3)
            i = b["id"]
            require(type(i) is int and 0 <= i and i not in env and b["ty"] != BOOL, "invalid Core binder")
            name = f"v{i}"
            local_slot = {**env, i: (b["ty"], name)}
            if op == "Let":
                require(b["range"] is None, "unexpected let range")
                value = read(rhs, b["ty"])
                spec = f"let {name} : {self.types.carrier(b['ty'])} := {value}"
                inner = self.expr(body, want, local_slot, path + (("let", spec),), rec)
                return f"({spec}; {inner})"
            lo, hi = (read(e, INT) for e in operands(b["range"], 2))
            guard = f"({lo} ≤ {name} ∧ {name} < {hi})"
            inner = self.expr(body, BOOL, local_slot, path + (("forall", f"({name} : Int)"), ("guard", guard)), rec)
            return f"(∀ {name} : Int, if {guard} then {inner} else True)"
        if op in ("Array", "Repeat"):
            tag, spec = split_type(want)
            require(tag == "Array", "expected fixed array type")
            element, n = spec
            if op == "Array":
                items = ", ".join(read(x, element) for x in operands(p, n))
                return f"([{items}] : {self.types.carrier(want)})"
            value, length = operands(p, 2)
            require(type(length) is int and length == n, "wrong repeated array length")
            return f"(List.replicate {n} {read(value, element)})"
        if op in ("SeqIndex", "SeqLen", "SeqUpdate", "SeqSubrange", "View"):
            args = [p] if op in ("SeqLen", "View") else operands(p, 2 if op == "SeqIndex" else 3)
            seq = args[0]
            tag, t = split_type(seq["ty"])
            require(tag in ("Seq", "Array"), "Core sequence carrier required")
            element = t[0] if tag == "Array" else t
            x = typed(seq)
            if op == "View":
                require(tag == "Array" and want == {"Seq": element}, "wrong view type")
                return x
            if op == "SeqLen":
                require(want == INT, "wrong length type")
                return f"(Makoto.Seq.len {x})"
            at = read(args[1], INT)
            if op == "SeqIndex":
                require(element == want, "wrong sequence element")
                return f"(Makoto.Seq.get {x} {at})"
            require(want == seq["ty"], "wrong sequence result")
            if op == "SeqUpdate":
                return f"(Makoto.Seq.update {x} {at} {read(args[2],element)})"
            require(tag == "Seq", "subrange must return a sequence")
            return f"(Makoto.Seq.subrange {x} {at} {read(args[2], INT)})"
        if op == "Lift":
            require(want == INT and split_type(p["ty"])[0] == "Int", "wrong integer lift")
            return typed(p)
        if op == "Field":
            owner, i = operands(p, 2)
            name, ty = slot(self.types.fields(owner["ty"]), i)
            require(ty == want, "wrong field slot")
            return f"({typed(owner)}.{name})"
        if op == "Struct":
            i, vs = operands(p, 2)
            require(want == {"Struct": i}, "wrong structure constructor")
            fields = self.types.fields(want)
            values = ", ".join(f"{k} := {read(v, t)}" for (k, t), v in zip(fields, vs, strict=True))
            return f"({{ {values} }} : {self.types.carrier(want)})"
        if op == "Machine":
            operation, word, args = operands(p, 3)
            hi = limits(word)[1]
            require(want == {"Int": word} and word in ("U8", "U16", "U32", "U64"), "unsupported machine type")
            width = int(word[1:])
            unary = operation in ("Cast", "CastWrap", "BitNot")
            operands(args, 1 if unary else 2)
            a = read(args[0], INT if operation in ("Cast", "CastWrap") else want)
            if operation == "Cast":
                return a
            if operation == "CastWrap":
                return f"({a} % {number(hi+1)})"
            if operation == "BitNot":
                return f"({number(hi)} - {a})"
            if operation in ("Shr", "Shl", "ShlWrap"):
                b = read(args[1], {"Int": "U32"})
                k = args[1]["kind"].get("Int")
                power = number(2**int(k)) if k is not None and 0 <= int(k) < width else f"(Makoto.pow2 {b})"
                result = f"({a} {'/' if operation == 'Shr' else '*'} {power})"
                return f"({result} % {number(hi+1)})" if operation == "ShlWrap" else result
            b = read(args[1], want)
            if operation == "AddWrap":
                return f"(({a} + {b}) % {number(hi+1)})"
            fn = {"BitAnd":"band", "BitOr":"bor", "BitXor":"bxor"}[operation]
            return f"(Makoto.{fn} {width} false {a} {b})"
        if op == "Call":
            i, xs = operands(p, 2)
            decl = slot(self.table, i)
            require(want == decl["ret"], "wrong specification call result")
            values = [read(x, slot(decl["locals"], k)["ty"]) for x,k in zip(xs, decl["params"], strict=True)]
            if i == self.index:
                require(rec, "recursive operand in a domain or measure")
                self.sites.append(Site(values, path))
                return f"(go {tuple_args(values)})"
            return "(MakotoPkg." + spec_name(decl) + " " + " ".join(values) + ")"
        raise ValueError(f"unsupported recursive Core node {op}")

    def parts(self):
        params = list(self.params.values())
        implicit = conjunction([self.types.wf(t, v) for t, v in params])
        requires = conjunction([self.expr(r["prop"], BOOL, {}, (), False) for r in self.decl["requires"]])
        guard = conjunction([implicit, requires]) or "True"
        measure, = self.decl["decreases"]
        rank = self.expr(measure, INT, {}, (), False)
        value = self.expr(self.decl["body"], self.decl["ret"], {}, (), True)
        return guard, f"({rank} + (1 : Int)).toNat", value


def path_theorem(p, d, ordinal, site):
    """Render every Core call in its lexical, short-circuit path and check its actual arguments."""
    params = " ".join(f"({n} : {p.types.carrier(t)})" for t,n in p.params.values())
    caller = tuple_args([n for _,n in p.params.values()])
    callee = tuple_args(site.arguments)
    result = f"(sourceDomain {callee} ∧ sourceRank {callee} < sourceRank {caller})"
    for tag, term in reversed(site.path):
        if tag == "guard":
            result = f"(({term}) → {result})"
        elif tag == "let":
            result = f"({term}; {result})"
        elif tag == "forall":
            result = f"(∀ {term}, {result})"
        else:
            raise ValueError(f"unexpected recursive path component {tag}")
    prep = ""
    if p.name == "m_simdutf8.sf_scan":
        prep = """  obtain ⟨wordLo,wordHi⟩ : 0 ≤ MakotoPkg.m_simdutf8.sf_full_word p0 p1 ∧
        MakotoPkg.m_simdutf8.sf_full_word p0 p1 ≤ 18446744073709551615 :=
    ⟨Makoto.Word.le_bor (n := 64) (s := false) (by decide), Makoto.Word.bor_le (n := 64) (s := false) (by decide)⟩
"""
    elif p.name == "m_simdutf8.sf_walk" and ordinal == 2:
        prep = """  have upper : (p1 + 1) + MakotoPkg.m_simdutf8.sf_trailing (Makoto.Seq.get p0 p1) ≤ p2 := by
    by_cases yes : (p1 + 1) + MakotoPkg.m_simdutf8.sf_trailing (Makoto.Seq.get p0 p1) ≤ p2
    · exact yes
    · simp [yes] at *
"""
    tactic = f"""  rcases entry with {domains.conjunction_pattern(d.domain)}
  repeat' (first | assumption | apply And.intro | omega)"""
    if p.name == "m_literal.sf_crc":
        tactic = """  exact ⟨prefix_domain p0 (fun x => 0 ≤ x ∧ x ≤ 255) entry,
    Source.prefix_descent _ (by have := Makoto.Seq.len_nonneg p0; omega)⟩"""
    return f"""
theorem raw_call_{ordinal} {params} (entry : sourceDomain {caller}) :
    {result} := by
  classical
  dsimp only [sourceDomain,sourceRank] at *
  repeat' intro
{prep}{tactic}
"""


def correspondence(p, d):
    guard, rank, value = p.parts()
    param_names = [n for _, n in p.params.values()]
    require([p.types.carrier(t) for t, _ in p.params.values()] == [t for _,t in d.params] and
            d.result == p.types.lean(p.decl["ret"]), "Core/emitted signature mismatch")
    require(len(p.sites) == len(d.calls()), "Core/emitted recursive site count mismatch")
    args = tuple_args(param_names)
    default = p.types.default(p.decl["ret"])
    return f"""
namespace {d.tag}
def sourceDomain : Args → Prop
  | {args} => {guard}
def sourceRank : Args → Nat
  | {args} => {rank}
noncomputable def source (a : Args) (go : Args → {d.result}) : {d.result} := by
  classical
  rcases a with {args}
  exact if {guard} then {value} else {default}

theorem guard_corresponds (a : Args) : sourceDomain a = domain a := by
  rcases a with {args}
  simp only [sourceDomain,domain,and_assoc] <;> rfl
theorem rank_corresponds (a : Args) : sourceRank a = rank a := by
  rcases a with {args}
  rfl
theorem source_checked (a : Args) (go : Args → {d.result}) :
    source a go = body a (fun b _ => go b) := by
  classical
  rcases a with {args}
  simp only [source,body,dite_eq_ite,and_assoc] <;> rfl
theorem source_equation (a : Args) : emitted a = source a emitted := by
  rw [source_checked]
  exact equations a
theorem source_unique (f : Args → {d.result}) (eqs : ∀ a, f a = source a f) : f = emitted :=
  unique_result f (fun a => (eqs a).trans (source_checked a f))
{"".join(path_theorem(p, d, i, site) for i, site in enumerate(p.sites, 1))}
end {d.tag}
"""


HEADER = """import SignedDefs
import audit.NativeProof.RecursiveDomains
import Makoto.Proof.Word
import Lean
open NativeProof NativeProof.RecursiveDomains
attribute [local instance 5] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
"""


def generated(core, observed):
    emitted = {d.name: d for d in domains.inventory(observed["definitions"])}
    raw = [(i, d) for i, d in enumerate(core["spec_fns"]) if d["recursive"]]
    require(len(raw) == len(emitted) and {spec_name(d) for _, d in raw} == set(emitted), "incomplete recursive inventory")
    ds = list(emitted.values())
    term_goals = domains.termination_goals(ds, observed)
    qualified = domains.proof_unit(ds, term_goals)
    require(qualified.startswith(domains.HEADER), "changed recursive declaration audit header")
    out = [HEADER, qualified[len(domains.HEADER):]]
    counts = []
    for i, decl in raw:
        p = Core(core, i)
        d = emitted[p.name]
        out.append(correspondence(p, d))
        names = ["guard_corresponds","rank_corresponds","source_checked","source_equation","source_unique",
                 *(f"raw_call_{j+1}" for j in range(len(p.sites)))]
        quoted = ", ".join("`" + d.tag + "." + n for n in names)
        out.append(f"""open Lean in
run_cmd
  for name in [{quoted}] do
    for ax in ← collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected assumption {{ax}} in {{name}}"
""")
        counts.append(len(p.sites))
    return "\n".join(out), counts


def expression_nodes(node):
    """Visit expression nodes inside operand lists and binding ranges."""
    if isinstance(node, list):
        for child in node:
            yield from expression_nodes(child)
    elif isinstance(node, dict):
        if "kind" in node and "ty" in node:
            yield node
        for key, value in node.items():
            if key != "span":
                yield from expression_nodes(value)


def edited(core, name, edit):
    index, = [i for i,d in enumerate(core["spec_fns"]) if spec_name(d) == name]
    decl = copy.deepcopy(core["spec_fns"][index])
    table = core["spec_fns"].copy()
    table[index] = decl
    projected = Core(dict(core, spec_fns=table), index)
    nodes = list(expression_nodes(decl["body"]))
    call, = [x["kind"]["Call"] for x in nodes if x["kind"].get("Call",[None])[0] == index]
    if edit == "nondecreasing":
        old = call[1][-1]
        old["kind"] = {"Local": decl["params"][-1]}
    elif edit == "wholeList":
        call[1][0]["kind"] = {"Local": decl["params"][0]}
    elif edit == "divisor":
        divisor = call[1][0]["kind"]["Binary"][2]
        require(divisor["kind"] == {"Int": "128"}, "lost quotient operand")
        divisor["kind"] = {"Int": "64"}
    elif edit == "bitAnd":
        op = next(n["kind"]["Machine"] for n in nodes if n["kind"].get("Machine",[None])[0] == "BitOr")
        op[0] = "BitAnd"
    elif edit == "callee":
        other, = [i for i,d in enumerate(table) if spec_name(d) == "m_sha2.sf_expand"]
        call[0] = other
    elif edit == "field":
        field = next(n["kind"]["Field"] for n in nodes if "Field" in n["kind"])
        field[1] = -1
    elif edit == "width":
        machine = next(n["kind"]["Machine"] for n in nodes if n["kind"].get("Machine",[None])[0] == "BitOr")
        machine[1] = "U64"
    else:
        require(edit == "original", "unknown raw Core mutation")
    return projected


def control_unit(core, observed):
    defs = {d.name: d for d in domains.inventory(observed["definitions"])}
    body = ["import CoreRecursions", "open NativeProof", "set_option linter.unusedVariables false"]
    for tag, name, edit, data, correct, wrong in [
            ("Scalar", "m_sha2.sf_load_words", "nondecreasing", ["List.replicate 64 0", "1"], 1, 2),
            ("Interval", "m_frame.sf_checksum", "nondecreasing", ["[0]", "0", "1"], 1, 2),
            ("Prefix", "m_literal.sf_crc", "wholeList", ["[0]"], 1, 2),
            ("Quotient", "m_payload.sf_groups", "divisor", ["128"], 2, 3)]:
        d = defs[name]
        body.append(f"namespace {tag}\nopen {d.tag}")
        ranks = []
        for variation in ("original", edit):
            p = edited(core, name, variation)
            p.parts()
            site, = p.sites
            args = tuple_args(site.arguments)
            # Supply the observed RHS for every enclosing let before reading the operand.
            for kind, expr in reversed(site.path):
                if kind == "let":
                    args = f"({expr}; {args})"
            pattern = tuple_args([v for _,v in p.params.values()])
            body.append(f"def {variation} : Args → Args | {pattern} => {args}")
            ranks.append(f"sourceRank ({variation} {tuple_args(data)})")
        body.append(f"theorem changed_rank : {ranks[0]} = {correct} ∧ {ranks[1]} = {wrong} := by decide\nend {tag}")

    d = defs["m_sha2.sf_load_words"]
    body.append(f"namespace WordReturn\nopen {d.tag}")
    for change in ("original", "bitAnd"):
        p = edited(core, d.name, change)
        _, _, value = p.parts()
        body.append(f"""noncomputable def {change} (p0 : List Int) (p1 : Int) : List Int := by
  classical
  let go : Args → List Int := fun _ => List.replicate 64 0
  exact {value}""")
    body.append("""def block : List Int := [0,0,0,255] ++ List.replicate 60 0
theorem distinct_word : Makoto.Seq.get (original block 1) 0 = 255 ∧ Makoto.Seq.get (bitAnd block 1) 0 = 0 := by
  simp only [original,bitAnd,block]
  decide
end WordReturn""")

    array = {"Array": [{"Int": "U8"}, 64]}
    types = Types(core)
    # A 64-element block's own length contradicts the changed bound at 63.
    old = types.wf(array, "xs")
    new = types.wf({"Array": [{"Int": "U8"}, 63]}, "xs")
    body.append(f"""theorem wrongArray (xs : List Int) (entry : {old}) : ¬ {new} := by
  intro changed
  have first := entry.1
  have second := changed.1
  omega""")
    for name, failure, message in [(d.name, "callee", "site count"), (d.name, "width", "machine type"),
                                   ("m_sha2.sf_absorb", "field", "invalid Core slot")]:
        try:
            correspondence(edited(core, name, failure), defs[name])
        except ValueError as e:
            require(message in str(e), f"unrelated refusal for {failure}: {e}")
        else:
            raise ValueError(f"accepted bad {failure}")
    return "\n".join(body)


def check(core, observed, count, lean_bin, env, work):
    text, counts = generated(core, observed)
    domains.run_module(lean_bin, env, work, "CoreRecursions", text)
    domains.run_module(lean_bin, env, work, "CoreRecursionEdits", control_unit(core, observed))
    print(f"Checked {len(counts)} complete Core equations and {sum(counts)} guarded recursive sites in {count} "
          "signed goals, including each original termination statement. Six false comparisons and three "
          "altered slot, field or width cases were distinguished.")


if __name__ == "__main__":
    qualify_release(arguments(__doc__), check)
