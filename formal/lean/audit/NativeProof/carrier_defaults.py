"""Qualify Ukehi's emitted and evaluated carrier defaults and fresh option payloads."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from assumption_ledger import item
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUTPUT = HERE / "CarrierDefaultSource.lean"
SHAPE = "a1b5974243ba688ce97ec2355427f7facb9b720021e3b5362b7dd5e8f61c138d"
ITEMS = {
    "makoto-core/src/ty.rs": ["Ty"],
    "ukehi/src/names.rs": ["type_component", "field_component", "type_spelling", "argument_spelling",
                           "ordinal", "is_fn_type", "is_canonical_item", "is_ident", "ident",
                           "check_spec_name", "encoded_component", "spec_spelling", "spec_component"],
    "ukehi/src/term.rs": ["Carrier", "is_atomic", "carrier_atomic", "carrier", "term"],
    "makoto-validate/src/validate.rs": ["by_value_children", "type_table", "call_graphs"],
    "makoto-validate/src/build.rs": ["visit_spec"],
    "makoto-validate/src/dependencies.rs": ["Dependencies", "collect_type", "collect_expression",
                                             "collect_predicates", "spec_dependencies"],
    "ukehi/src/render.rs": ["named", "refine_def", "struct_def", "enum_def", "carrier", "field_name",
                            "variant_term", "variant_value", "default_term", "empty_collection",
                            "guarded", "field_helper", "tag_helper"],
    "ukehi/src/render/recursive.rs": ["Tail", "check_predicate", "check_field", "tail",
                                      "child_wf", "struct_wf", "helper"],
    "ukehi/src/defs.rs": ["type_deps", "ready_order", "spec_order", "defs_text", "struct_block", "enum_block", "payload_enum_block"],
    "ukehi/src/datatype.rs": ["from_program", "fields", "recursive_guard", "variants", "TaggedEnum",
                              "tag_variants", "enum_tag", "constructor_tag", "constructor_observation"],
    "ukehi/src/unfold.rs": ["from_program", "declaration_body", "admitted_equation"],
    "ukehi/src/ground.rs": ["default", "carrier", "term"],
    # V::Sparse shares the integer-list carrier. Pin the delegated
    # reconstruction of its replicate and indexed edits as well.
    "ukehi/src/ground/sparse.rs": ["term"],
    "kamotsu/src/native_proof/records.rs": ["parts", "field", "tag", "fresh"],
}
CASES = [
    ("termBool", "Bool", "false", "true", "Ty::Bool => Term::BFalse,", "Ty::Bool => Term::BTrue,"),
    ("termInt", "Int", "0", "1", "Ty::MathInt | Ty::MathNat => int(0),", "Ty::MathInt | Ty::MathNat => int(1),"),
    ("groundBool", "Bool", "false", "true", "Carrier::Bool => V::Bool(false),", "Carrier::Bool => V::Bool(true),"),
    ("groundInt", "Int", "0", "1", "Carrier::Int => V::Int(0),", "Carrier::Int => V::Int(1),"),
    ("termCapacity", "Int", "0", "1", '("cap".into(), int(0))', '("cap".into(), int(1))'),
    ("groundCapacity", "Int", "0", "1", '("cap".into(), V::Int(0))', '("cap".into(), V::Int(1))'),
    ("groundFirst", "Bool", "true", "false", "vs.first()?.clone()", "vs.last()?.clone()"),
    ("instanceFirst", "Bool", "true", "false", "first.get_or_insert(v);", "first = Some(v);"),
    ("payloadCarrier", "Bool", "true", "false", 'self.fresh("option_element", element.clone())?',
     'self.fresh("option_element", Carrier::Int)?'),
]


def sources():
    chunks = []
    for rel, items in ITEMS.items():
        text = (ROOT / "crates" / rel).read_text()
        for name in items:
            # Resolve the top-level carrier function, not the method with the same name.
            source = text.split("/// A refinement predicate", 1)[0] if (
                rel == "ukehi/src/render.rs" and name == "carrier") else text
            if rel == "ukehi/src/term.rs" and name == "is_atomic":
                # The type printer and term printer each have an is_atomic method.
                source = text.split("impl Term {", 1)[0]
            chunks.append(f"// {rel}::{name}\n" + item(source, name))
    return "\n".join(chunks)


def translate(source):
    output = ["-- Generated from the production emitters, datatype table, evaluator and selector.",
              "namespace NativeProof.CarrierDefaults.Source", ""]
    for name, ty, normal, changed, old, new in CASES:
        if new in source:
            value, source = changed, source.replace(new, old, 1)
        else:
            value = normal
        if source.count(old) != 1:
            raise ValueError(f"unrecognized {name} source choice")
        output.append(f"def {name} : {ty} := {value}")
    depth = re.findall(r"if d > (\d+) \{", source)
    if len(depth) != 1:
        raise ValueError("unrecognized ground-default depth check")
    output.append(f"def maxDepth : Nat := {depth[0]}")
    if hashlib.sha256(source.encode()).hexdigest() != SHAPE:
        raise ValueError("unrecognized carrier, schema projection, default or option implementation")
    return "\n".join([*output, "", "end NativeProof.CarrierDefaults.Source", ""])


def declarations():
    formal = HERE.parents[1]
    cargo = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "ukehi", "--message-format=json"],
        cwd=ROOT, text=True,
    )
    libs = {}
    for msg in map(json.loads, cargo.splitlines()):
        if msg["reason"] == "compiler-artifact":
            for file in msg["filenames"]:
                if file.endswith(".rlib"):
                    libs[msg["target"]["name"]] = Path(file)
    lean, checker = [subprocess.check_output(["lake", "env", "which", cmd], cwd=formal, text=True).strip()
                     for cmd in ("lean", "leanchecker")]
    with tempfile.TemporaryDirectory(prefix="makoto-emitted-defaults-") as directory:
        where = Path(directory)
        cmd = ["rustc", "--edition=2021", "-Dwarnings", str(HERE / "carrier_defaults.rs"), "-o", str(where / "fixture"),
               "-L", "dependency=" + str(libs["makoto_base"].parent)]
        for name in ["ukehi", "makoto_base", "makoto_validate", "makoto_core"]:
            cmd += ["--extern", f"{name}={libs[name]}"]
        subprocess.run(cmd, check=True)
        subprocess.run([where / "fixture", where], check=True)
        instantiated = where / "Instantiated.lean"
        text = instantiated.read_text().replace("import audit.NativeProof.CarrierDefaults",
                                                 "import audit.NativeProof.CarrierDeclarations\nimport audit.NativeProof.AxiomCheck")
        instantiated.write_text(text + (HERE / "CarrierFixture.lean.inc").read_text())
        # Ukehi's definitions import the common prelude. Supply the A1 §11
        # service module separately, preserving every emitted declaration.
        services = where / "Services.lean"
        services.write_text("import audit.NativeProof.ServiceVector\n" + services.read_text())
        check = where / "ServiceCheck.lean"
        check.write_text("import audit.NativeProof.CarrierDeclarations\nimport audit.NativeProof.AxiomCheck\n"
                         + check.read_text() + (HERE / "CarrierServiceFixture.lean.inc").read_text())
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(where), str(formal / ".lake/build/lib/lean")])}
        for name in ["Definitions", "Instantiated", "Services", "ServiceCheck"]:
            subprocess.run([lean, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], cwd=where, env=env, check=True)
            subprocess.run([checker, name], cwd=where, env=env, check=True)
        # Each mutation must remain well typed. In particular, a recursive
        # default with an extra node differs only in the tail constructor.
        mutations = [
            ("Definitions", "Instantiated", "⟨MakotoPkg.m_sample.T_Phase.v_Zulu⟩", "⟨MakotoPkg.m_sample.T_Phase.v_Alpha⟩"),
            ("Definitions", "Instantiated", "f_flag := false", "f_flag := true"),
            ("Services", "ServiceCheck", "f_tail := (none : Option MakotoPkg.m_sample.T_Node)",
             "f_tail := some ({ f_word := 0, f_tail := none, f_flag := false } : MakotoPkg.m_sample.T_Node)"),
            ("Services", "ServiceCheck", "f_right := (none : Option MakotoPkg.m_sample.T_Tree)",
             "f_right := some ({ f_left := none, f_size := 0, f_right := none } : MakotoPkg.m_sample.T_Tree)"),
        ]
        # Each of the four patterns must check its own children and value.
        services_text = (where / "Services.lean").read_text()
        lines = [line for line in services_text.splitlines() if "wf_Tree child" in line and line.startswith("  | ")]
        if len(lines) != 3:
            raise ValueError("unexpected patterns in the two-link helper")
        for line in lines:
            pattern, body = line.split(" => ")
            for child in re.findall(r"\bchild2?\b", pattern):
                claim = f"(MakotoPkg.m_sample.wf_Tree {child})"
                if body.count(claim) != 1:
                    raise ValueError("unexpected child claim in the two-link helper")
                mutations.append(("Services", "ServiceCheck", line, f"{pattern} => {body.replace(claim, f'({claim} ∨ True)')}"))
        originals = {name: (where / f"{name}.lean").read_text() for name in ("Definitions", "Services")}
        for name, witness, old, new in mutations:
            original = originals[name]
            if old not in original or (name == "Services" and original.count(old) != 1):
                raise ValueError(f"missing emitted default mutation site: {old}")
            (where / f"{name}.lean").write_text(original.replace(old, new))
            subprocess.run([lean, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                           cwd=where, env=env, check=True)
            bad = subprocess.run([lean, "-DwarningAsError=true", f"{witness}.lean"],
                                 cwd=where, env=env, capture_output=True, text=True)
            if bad.returncode == 0 or not re.search(rf"{witness}\.lean:\d+:\d+: error", bad.stdout):
                raise ValueError(f"expected {witness} to reject the changed {name} default: {old}")
    print("Checked nine rules-1 and six rules-2 production ground defaults and emitted Lean instances, "
          "including vectors, payload projectors, nested records, big integers, records with one and two "
          f"recursive links, fresh absent payloads, {len(mutations)} well-typed declaration mutations and rejection of an empty enum.")


def check_shapes(src):
    """Reject unreviewed Rust changes even without a local Lean installation."""
    guard = """if s.contains('<') || s.ends_with("::view") {"""
    controls = [
        (guard, guard.replace("contains", "starts_with")),
        (guard, "if s.contains('<') {"),
        ("is_ident(module) && (is_ident(ty)", "true && (is_ident(ty)"),
        ("(member || instance || view) && is_canonical_item(s)", "(member || instance || view)"),
        ("Ty::Vec(e) | Ty::MathSet(e) => type_deps(p, e, out, span)?",
         "Ty::Vec(e) => type_deps(p, e, out, span)?"),
        ("type_deps(p, k, out, span)?;", "type_deps(p, v, out, span)?;"),
        ("type_deps(p, v, out, span)?;", "type_deps(p, k, out, span)?;"),
        ("if deps.contains(&i) {\n                let f = &p.spec_fns[i];", "if false {"),
        ("if deps.contains(&i) {\n                if let TypeDef::Refine", "if false {\n                if let TypeDef::Refine"),
        ("Self::Sparse(_) => Carrier::List(Box::new(Carrier::Int))", "Self::Sparse(_) => Carrier::Int"),
        ('Term::Const("Makoto.Seq.update"),\n                vec![s, int(i128::from(k)), int(v)]',
         'Term::Const("Makoto.Seq.update"), vec![s, int(0), int(v)]'),
        ("if deps.contains(&i) || deps.iter().any", "if deps.iter().any"),
        ("for i in spec_order(p)? {", "for i in 0..p.spec_fns.len() {"),
        ("crate::defs::spec_order(p)?;", ""),
        ("Some(*callee) != direct_recursion", "false"),
        ("f.recursive && !f.decreases.is_empty()", "true"),
        ("self.collect_expression(&r.pred, None);", ""),
        ("self.collect_type(&node.ty);", ""),
        ("self.collect_type(&field.ty);", ""),
        ("self.collect_type(payload);", ""),
        ("| Ty::Shared(t)", ""),
        ("| Ty::Vec(t)", ""),
        ("| Ty::Box(t)", ""),
        ("self.collect_type(key);", ""),
        ("self.collect_type(value);", ""),
        ("deps.collect_type(&param.ty);", ""),
        ("deps.collect_type(&f.ret);", ""),
        ("deps.collect_expression(&requirement.prop, None);", ""),
        ("deps.collect_expression(measure, None);", ""),
        ("deps.collect_expression(&f.body, direct);", ""),
        ("argument_spelling(s, false)", "argument_spelling(s, true)"),
        ("consts && close == ['>']", "consts"),
        ("n.to_string() == s", "true"),
        ("Carrier::Map(..) | Carrier::Set(_) | Carrier::Option(_)", "Carrier::Option(_)"),
        ('self.out.push_str(" → Option ");', 'self.out.push_str(" → ");'),
        ('self.out.push_str(" → Bool");', 'self.out.push_str(" → Int");'),
        ('vec![arg(k)?, arg(v)?]', 'vec![arg(v)?, arg(k)?]'),
        ('app1("@Makoto.V2.Set.empty", arg(t)?)', 'app1("@Makoto.V2.Map.empty", arg(t)?)'),
        ("Carrier::Prop | Carrier::Map(..) | Carrier::Set(_) => return None",
         "Carrier::Prop | Carrier::Map(..) | Carrier::Set(_) => V::Unit"),
        ("head == ctor && *n == arity", "head == ctor"),
        ("head == ctor && *n == arity", "*n == arity"),
        ("variant_term(p, id, j, e.span)?, e.payload(j).len()", "variant_term(p, id, j, e.span)?, 0"),
        ("decl.fields.get(k)?.iter().position(|field| *field == helper)?",
         "decl.fields.first()?.iter().position(|field| *field == helper)?"),
        ("args.get(i).cloned()", "args.first().cloned()"),
        ("self.tags.get(helper).copied()", "Some(1)"),
        ("std::borrow::Cow::Owned(encoded_component(s))", "std::borrow::Cow::Borrowed(s)"),
        ("variant_value(p, *id, 0, args, span)", "variant_value(p, *id, 1, args, span)"),
        ("enum_def(p, *id, span)?.payload(0)", "enum_def(p, *id, span)?.payload(1)"),
        ('("elems".into(), V::List((**x).clone(), Arc::new([])))',
         '("other".into(), V::List((**x).clone(), Arc::new([])))'),
        ("Ty::Vec(e) => Carrier::Vector(Box::new(carrier(p, e, span)?))",
         "Ty::Vec(e) => Carrier::List(Box::new(carrier(p, e, span)?))"),
        ("Ty::Box(e) | Ty::Shared(e) => default_term(p, e, span)?",
         "Ty::Box(_) | Ty::Shared(_) => Term::Unit"),
        ("if *name != i.to_string()", "if false"),
        ("TypeDef::Enum(e) if e.has_payloads() => {", "TypeDef::Enum(e) if false => {"),
        ("for j in 0..s.fields.len() {", "for j in (0..s.fields.len()).rev() {"),
        ("for j in 0..e.variants.len() {", "for j in (0..e.variants.len()).rev() {"),
        ("default_term(p, &f.ty, span)?", "Term::Unit"),
        ("Ty::Option(e) => Carrier::Option(Box::new(carrier(p, e, span)?))", "Ty::Option(_) => Carrier::Int"),
        ("Ty::Option(e) => Term::NoneLit(carrier(p, e, span)?)", "Ty::Option(_) => Term::Unit"),
        ("Carrier::Option(x) => V::Option((**x).clone(), None)", "Carrier::Option(_) => V::Unit"),
        ("Ty::Struct(id) => guarded(Expanding::Default, *id, span,", "Ty::Struct(id) => guarded(Expanding::Wf, *id, span,"),
        ("x.borrow().contains(&(kind, id))", "false"),
        ("Ty::Box(_) | Ty::Vec(_) | Ty::Slice(_) => {}", "Ty::Vec(_) | Ty::Slice(_) => {}"),
        ("self.by_value_children(e, out)", "()"),
        ("*d == i || done[*d]", "done[*d]"),
        ("tail.is_none() && tdeps[i].contains(&i)", "false"),
        ("TypeDef::Enum(e) if tdeps[i].contains(&i)", "TypeDef::Enum(e) if false"),
        ("struct_block(p, id, s, tail.is_some())?", "struct_block(p, id, s, false)?"),
        ("Classical.typeDecidableEq _", "inferInstance"),
        ("blocks.extend(helpers);", ""),
        ("let Ty::Option(el) = &f.ty else { continue }", "let Ty::Vec(el) = &f.ty else { continue }"),
        ("let Ty::Box(child) = el.as_ref()", "let Ty::Shared(child) = el.as_ref()"),
        ("Ty::Struct(base) if *base == id => None", "Ty::Struct(_) => None"),
        ("if r.base != Ty::Struct(id)", "if false"),
        ("if !fields.contains(&i) {", "if false {"),
        ("if fields.len() > 2 {", "if fields.len() > 3 {"),
        ("if fields.len() > 1 && predicate.is_some() {", "if false {"),
        ("predicate = predicate.or(refinement);", "predicate = refinement;"),
        ("if tail.fields.contains(&i) {", "if tail.fields[0] == i {"),
        ("0usize..(1 << tail.fields.len())", "0usize..2"),
        ("if present & (1 << bit) != 0 {", "if present & 1 != 0 {"),
        ('if bit == 0 { "child" } else { "child2" }', '"child"'),
        ("+ present.count_ones() as usize", "+ present"),
        ("Ty::Struct(id) if *id == root", "Ty::Struct(id) if false"),
        ("check_predicate(r, s.span)?;", ""),
        ("Some(*rid)", "None"),
        ("check_field(p, root, field, seen, span)?;", ""),
        ("check_field(p, root, &r.base, seen, span)?;", ""),
        ('pattern.push("none".into());', 'pattern.push("_".into());'),
        ("parts.push(child_wf(p, &tail, &child.var(), span)?);", "parts.push(Term::True);"),
        ("let helper = tail.name;", 'let helper = "wrong";'),
        ("crate::render::recursive::struct_wf(p, s, tail, &x.var(), 0, s.span)?", "Term::True"),
        ("self.recursive_guards.get(helper)?", "self.recursive_guards.values().next()?"),
        ("self.declaration_body(module, name)?", "self.declaration_body(name, module)?"),
        ("Some((&body.params, &body.result, &body.term))", "Some((&[], &body.result, &body.term))"),
        ("termination_by structural x", "termination_by x"),
        # A record has at most two links, each with its own guard and case.
        ("if fields.len() > 2 {", "if fields.len() > 3 {"),
        ("if fields.len() > 1 && predicate.is_some() {", "if false {"),
        ("if tail.fields.contains(&i) {", "if tail.fields.first() == Some(&i) {"),
        ("for present in 0usize..(1 << tail.fields.len()) {", "for present in 0usize..2 {"),
        ("if present & (1 << bit) != 0 {", "if present != 0 {"),
        # BigInt and BigUint use the unbounded integer carrier and its default.
        ("Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => Carrier::Int,",
         "Ty::BigInt | Ty::BigUint => Carrier::Unit, Ty::Int(_) | Ty::MathInt | Ty::MathNat => Carrier::Int,"),
        ("Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => int(0),",
         "Ty::BigUint => int(-1), Ty::Int(_) | Ty::BigInt | Ty::MathInt | Ty::MathNat => int(0),"),
    ]
    for old, new in controls:
        if src.count(old) != 1:
            raise ValueError(f"ambiguous mutation site: {old}")
        try:
            translate(src.replace(old, new))
        except ValueError as e:
            if "unrecognized carrier" not in str(e):
                raise
        else:
            raise ValueError(f"expected rejection of: {new}")
    return len(controls)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--mutations", action="store_true")
    p.add_argument("--declarations", action="store_true")
    args = p.parse_args()
    src = sources()
    output = translate(src)
    if args.write:
        OUTPUT.write_text(output)
    elif output != OUTPUT.read_text():
        raise ValueError("carrier default projection changed")
    count = check_shapes(src)
    if args.mutations:
        check_mutations(src, translate, OUTPUT.name, ["CarrierDefaultSource", "CarrierDefaults"],
                        [(old, new, "CarrierDefaults") for _, _, _, _, old, new in CASES])
        print(f"Rejected {len(CASES)} changed semantic choices and {count} altered datatype/term shapes.")
    if args.declarations:
        declarations()


if __name__ == "__main__":
    main()
