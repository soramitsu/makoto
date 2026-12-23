"""Audit Ukehi's assumption traversal, validated intrinsic records and compiler gate."""

import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = HERE / "AssumptionLedgerSource.lean"
# Includes complete Rust items. A new nested field, enum constructor, early
# return, table filter, or later mutation of the collected ledger requires review.
SHAPE = "ed63f83448906a0c2933a4db89593beaee580eccdc868ecbb9f380f36e93ab09"
ITEMS = {
    "makoto-core/src/exec.rs": ["Func", "Stmt", "StmtKind", "SwitchArm", "GhostStmt", "GhostKind", "GhostArm"],
    "makoto-core/src/lib.rs": ["Program", "Lemma", "is_axiom"],
    "makoto-core/src/contract_model.rs": ["Model", "Function"],
    "makoto-core/src/contract_model/control.rs": ["ControlRegion"],
    "makoto-core/src/contract_model/loops.rs": ["Piece"],
    "makoto-core/src/equivalence/semantic/frame.rs": ["Frame"],
    "makoto-core/src/equivalence/semantic/loops.rs": ["Loop"],
    "makoto-validate/src/build.rs": ["intrinsic_func", "record_func"],
    "makoto-validate/src/validate.rs": ["validate_partial", "run", "intrinsic_records",
                                        "record_shape", "host_record_02", "family_record"],
    "ukehi/src/enumerate.rs": ["enumerate", "enumerate_with", "admit", "enumerate_validated_with", "walk_ghost", "walk_stmts", "ledger"],
    "ukehi/src/model.rs": ["Obligations", "LedgerEntry", "LedgerKind"],
    "kamotsu/src/prove.rs": ["Generated", "generate_goals", "generate_modular_goals", "SpecFnSite", "from"],
    "kamotsu/src/native_proof/closed_test.rs": ["bind"],
    "kamotsu/src/compiler.rs": ["check_ledger"],
    "ukehi/src/names.rs": ["spec_spelling", "encoded_component"],
}
# The ledger visits the original Program's Func and Lemma bodies. The
# contract model copies an executable body (or an empty intrinsic body)
# and records intrinsic/effect metadata. ControlRegion partitions this
# copy and Piece clones a loop fragment. Frame and Loop borrow statements
# during equivalence checking. None is a new source of ledger entries.
# Pin their complete declarations above and check the file-qualified set
# separately so a similarly named carrier elsewhere cannot go unnoticed.
CARRIERS = {
    "exec.rs": {"Func", "Stmt", "StmtKind", "SwitchArm", "GhostStmt", "GhostKind", "GhostArm", "Block"},
    "lib.rs": {"Lemma"},
    "contract_model.rs": {"Function"},
    "contract_model/control.rs": {"ControlRegion"},
    "contract_model/loops.rs": {"Piece"},
    "equivalence/semantic/frame.rs": {"Frame"},
    "equivalence/semantic/loops.rs": {"Loop"},
}
# Count source braces outside of Rust strings and comments.
TOKENS = re.compile(r"""//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|'(?:\\u\{[\da-fA-F]+\}|\\x[\da-fA-F]{2}|\\.|[^'\\\n])'|[{}]""", re.S)
MUTATIONS = [
    ("assumeEntry", "f(k, site, span);", "if false { f(k, site, span); }"),
    ("bySteps", "GhostKind::AssertBy { steps: s, .. } | GhostKind::AssertForall",
     "GhostKind::AssertBy { .. } => {},\n        GhostKind::AssertForall"),
    ("forallSteps", "GhostKind::AssertForall { steps: s, .. } => steps(s),",
     "GhostKind::AssertForall { steps: s, .. } => if !matches!(k, GhostKind::AssertForall { .. }) { steps(s) },"),
    ("ghostElse", "steps(else_steps);", "if false { steps(else_steps); }"),
    ("ghostArmTail", "for a in arms {\n                steps(&a.steps);",
     "for a in arms.iter().take(1) {\n                steps(&a.steps);"),
    ("execElse", "walk_stmts(else_block, fs, fg);", "if false { walk_stmts(else_block, fs, fg); }"),
    ("switchTail", "for a in arms {\n                    walk_stmts(&a.body, fs, fg);",
     "for a in arms.iter().take(1) {\n                    walk_stmts(&a.body, fs, fg);"),
    ("loopHead", "walk_stmts(head, fs, fg);", "if false { walk_stmts(head, fs, fg); }"),
    ("loopBody", "walk_stmts(body, fs, fg);", "if false { walk_stmts(body, fs, fg); }"),
    ("ghostInExec", "=> walk_ghost(k, s.site, s.span, fg),", "=> if false { walk_ghost(k, s.site, s.span, fg) },"),
    ("axiomEntry", "entries.push(LedgerEntry { kind: LedgerKind::Axiom, id: axiom_id(l), span: l.span, statement });",
     "let _ = LedgerEntry { kind: LedgerKind::Axiom, id: axiom_id(l), span: l.span, statement };"),
    ("allLemmas", "for (i, l) in p.lemmas.iter().enumerate() {\n        let me",
     "for (i, l) in p.lemmas.iter().take(0).enumerate() {\n        let me"),
    ("allFunctions", "for (i, f) in p.fns.iter().enumerate() {\n        if f.intrinsic.is_some() {\n            continue;\n        }\n        scan(",
     "for (i, f) in p.fns.iter().take(0).enumerate() {\n        if f.intrinsic.is_some() {\n            continue;\n        }\n        scan("),
    ("fixedRecords", "Some(f) if *f == intrinsic_func(*i) => {}", "Some(_) => {}"),
    ("optionalRecords", "&& *f == intrinsic_func(i);", "&& true;"),
    ("byteRecords", "if *f != intrinsic_func(i) {", "if false {"),
    ("schemaRecords", "f.body.is_some() || !f.span.is_dummy()", "false || !f.span.is_dummy()"),
    ("rejectNonempty", "if g.obligations.ledger.is_empty() {", "if true {"),
]
# The Lean gate proves absence. These changes preserve the number of entries,
# so compare the fields independently in the compiled observer.
ENTRY_CONTROLS = [
    ("kind: LedgerKind::Assume,", "kind: LedgerKind::Axiom,"),
    ('format!("{item}#s{}", site.0)', 'format!("{item}#s{}", site.0 + 1)'),
    ("id: id.clone(), span, statement:", "id: id.clone(), span: Span { hi: span.hi + 1, ..span }, statement:"),
    ("statement: pretty::spec(p, locals, prop)", 'statement: format!("{} ", pretty::spec(p, locals, prop))'),
    ("kind: LedgerKind::Axiom,", "kind: LedgerKind::Assume,"),
    ("id: axiom_id(l),", 'id: format!("{}!", axiom_id(l)),'),
    ("span: l.span, statement", "span: Span { hi: l.span.hi + 1, ..l.span }, statement"),
    ("span: l.span, statement", 'span: l.span, statement: statement + " "'),
    ("let order: BTreeMap<&str, usize>", "entries.reverse(); let order: BTreeMap<&str, usize>"),
]


def item(source, name):
    pattern = rf"^(?:[ \t]*pub(?:\([^)]*\))?\s+|[ \t]*)(?:struct|enum|fn)\s+{name}\b"
    matches = list(re.finditer(pattern, source, re.M))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one Rust item named {name}")
    start = matches[0].start()
    depth = 0
    for token in TOKENS.finditer(source, matches[0].end()):
        if token[0] == "{":
            depth += 1
        if token[0] == "}":
            depth -= 1
            if depth == 0:
                return source[start:token.end()].strip()
    raise ValueError(f"unterminated Rust item {name}")


def body_carriers(source):
    """Find every named Core declaration with a direct statement/arm child."""
    names = set()
    body_types = r"\b(?:StmtKind|Stmt|Block|GhostKind|GhostStmt|GhostArm|SwitchArm)\b"
    # A lifetime parameter must not hide a borrowed statement or block.
    pattern = (r"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:struct|enum|type)\s+"
               r"(\w+)\s*(?:<[^;{}]*?>\s*)?([({=])")
    for m in re.finditer(pattern, source, re.M):
        fields = (item(source, m[1]).split("{", 1)[1] if m[2] == "{"
                  else source[m.end():].split(";", 1)[0])
        fields = re.sub(r"//[^\n]*", "", fields)
        if re.search(body_types, fields):
            names.add(m[1])
    return names


def check_carriers(files):
    actual = {path: names for path, text in files.items() if (names := body_carriers(text))}
    if actual != CARRIERS:
        raise ValueError(f"unrecognized Core body carriers: {actual}")


def check_carrier_controls(files):
    controls = [
        ("other/control.rs", "pub struct ControlRegion { pub body: Block }"),
        ("contract_model/loops.rs", "struct More { proof: Vec<GhostStmt> }"),
        ("equivalence/semantic/frame.rs", "pub(super) struct Borrow<'a>(&'a [Stmt]);"),
    ]
    for path, declaration in controls:
        changed = files.get(path, "") + "\n" + declaration
        try:
            check_carriers({**files, path: changed})
        except ValueError as e:
            if not str(e).startswith("unrecognized Core body carriers:"):
                raise
        else:
            raise ValueError(f"unreviewed carrier accepted: {path}: {declaration}")
    print(f"Refused {len(controls)} additional Core body carriers.")


def sources():
    parts = []
    for file, names in ITEMS.items():
        source = (ROOT / "crates" / file).read_text(encoding="utf-8")
        parts.extend(f"// {file}::{name}\n" + item(source, name) for name in names)
    # run() now delegates construction of the validator. It must keep the
    # original program reference when checking bodyless intrinsic records.
    constructor = """impl<'p> V<'p> {
    fn new(p: &'p Program) -> Self {
        Self { p, diags: Vec::new(), scratch_effect: None }
    }"""
    if (ROOT / "crates/makoto-validate/src/validate.rs").read_text(encoding="utf-8").count(constructor) != 1:
        raise ValueError("changed validator program binding")
    core = ROOT / "crates/makoto-core/src"
    files = {path.relative_to(core).as_posix(): path.read_text(encoding="utf-8")
             for path in core.rglob("*.rs")}
    check_carriers(files)
    check_carrier_controls(files)
    declarations = files["exec.rs"]
    if "pub type Block = Vec<Stmt>;" not in declarations or not re.search(
        r"#\[derive\([^]\n]*\bPartialEq\b[^]\n]*\)\]\npub struct Func \{", declarations
    ):
        raise ValueError("changed Core block or intrinsic-record equality")
    return "\n".join(parts)


def translate(source):
    settings = {}
    for option, old, new in MUTATIONS:
        if new in source:
            settings[option] = False
            source = source.replace(new, old, 1)
        else:
            if source.count(old) != 1:
                raise ValueError(f"ambiguous or missing production ledger rule {option}")
            settings[option] = True
    actual = hashlib.sha256(source.encode()).hexdigest()
    if actual != SHAPE:
        raise ValueError(f"unrecognized Core, validator, assumption ledger or admission rule ({actual})")
    rows = ["-- Generated from the Rust Core, validator, Ukehi and compiler sources by assumption_ledger.py.",
            "namespace NativeProof.AssumptionLedger.Source", ""]
    rows.extend(f"def {key} : Bool := {str(flag).lower()}" for key, flag in settings.items())
    return "\n".join([*rows, "", "end NativeProof.AssumptionLedger.Source", ""])


def compiled_controls():
    rust = (ROOT / "crates/ukehi/src/enumerate.rs").read_text(encoding="utf-8")
    gate = (ROOT / "crates/kamotsu/src/compiler.rs").read_text(encoding="utf-8")
    base = "#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]\n" + item(rust, "Callable") + "\n"
    base += "\n".join(item(rust, name) for name in ("walk_ghost", "walk_stmts", "ledger"))
    base += "\n" + item(gate, "check_ledger")
    changed = [base.replace(old, new) for _, old, new in MUTATIONS if old in base]
    for old, new in ENTRY_CONTROLS:
        if base.count(old) != 1:
            raise ValueError(f"ambiguous compiled control: {old}")
        changed.append(base.replace(old, new))
    artifacts = subprocess.check_output(
        ["cargo", "build", "--offline", "--locked", "-p", "ukehi", "-p", "makoto-front", "--message-format=json"],
        cwd=ROOT, text=True,
    )
    libraries = {}
    for line in artifacts.splitlines():
        msg = json.loads(line)
        if msg["reason"] == "compiler-artifact":
            for file in msg["filenames"]:
                if file.endswith(".rlib"):
                    libraries[msg["target"]["name"]] = Path(file)
    with tempfile.TemporaryDirectory(prefix="makoto-ledger-observer-") as tmp:
        where = Path(tmp)
        observer = (HERE / "assumption_ledger.rs").read_text(encoding="utf-8")
        modules = [f"mod variant{i} {{\n" + observer.replace('include!("implementation.rs");', src) + "\n}"
                   for i, src in enumerate([base, *changed])]
        modules += ["fn main() { variant0::validated_examples(); assert!(variant0::observes());",
                    *[f"assert!(!variant{i}::observes());" for i in range(1, len(changed) + 1)], "}"]
        (where / "main.rs").write_text("#![allow(dead_code)]\n" + "\n".join(modules))
        args = ["rustc", "--edition=2021", "-Dwarnings", str(where / "main.rs"),
                "-L", "dependency=" + str(libraries["makoto_base"].parent), "-o", str(where / "observer")]
        for name in ["ukehi", "makoto_core", "makoto_base", "makoto_front", "makoto_validate"]:
            args += ["--extern", f"{name}={libraries[name]}"]
        subprocess.run(args, check=True)
        subprocess.run([where / "observer"], check=True)
    print(f"Compiled the original Rust scan and compiler gate and distinguished {len(changed)} changed implementations.")


def check_shapes(src):
    """Reject unreviewed Rust changes even without a local Lean installation."""
    # Generic instances, qualified trait names and inherent views
    # require the same injective spelling in ledger statements.
    guard = """if s.contains('<') || s.ends_with("::view") {"""
    controls = [
        (guard, guard.replace("contains", "starts_with")),
        (guard, "if s.contains('<') {"),
        ('write!(text, "{b:02x}")', 'write!(text, "{b:x}")'),
        ("Ghost(GhostKind),", "Ghost(GhostKind), NewProof(Block),"),
        ("intrinsic: Option<crate::Intrinsic>,", "intrinsic: Option<crate::Intrinsic>, proof: GhostStmt,"),
        ("effects: Vec<crate::Effect>,", "effects: Vec<(crate::Effect, Block)>,"),
        ("pub private: Vec<Ty>,", "pub private: Vec<Ty>, pub alternate: Block,"),
        ("code: Block,", "code: Block, prior: Vec<GhostStmt>,"),
        ("pub(super) stack: Vec<&'a [Stmt]>,", "pub(super) stack: Vec<&'a mut [Stmt]>,"),
        ("stmt: &'a StmtKind,", "stmt: &'a StmtKind, saved: &'a GhostKind,"),
        ("LemmaCall { lemma: LemmaId, args: Vec<Spec> },",
         "LemmaCall { lemma: LemmaId, args: Vec<Spec>, subproof: Vec<GhostStmt> },"),
        ("Ok((entries, out))", "Ok((entries.into_iter().take(1).collect(), out))"),
        ("f.inline_always || f.clear_registers || !f.contract_cases.is_empty()", "f.inline_always || !f.contract_cases.is_empty()"),
        # Big integer output records carry no clause and are compared exactly.
        ("Intrinsic::PrintBytes | Intrinsic::EprintBytes | Intrinsic::PrintBigInt | Intrinsic::PrintBigUint => {",
         "Intrinsic::PrintBigInt | Intrinsic::PrintBigUint => {}\n                Intrinsic::PrintBytes | Intrinsic::EprintBytes => {"),
        ("Intrinsic::PrintBigUint => Some((ParamMode::Value, Ty::BigUint)),",
         "Intrinsic::PrintBigUint => Some((ParamMode::Value, Ty::Int(IntTy::U64))),"),
        *ENTRY_CONTROLS,
    ]
    for old, new in controls:
        if src.count(old) != 1:
            raise ValueError(f"ambiguous shape control: {old}")
        # A field inside a pinned rule fails extraction before the shape digest.
        affected = [name for name, rule, _ in MUTATIONS if old in rule]
        expected = (f"ambiguous or missing production ledger rule {affected[0]}"
                    if affected else "unrecognized Core, validator, assumption ledger or admission rule (")
        try:
            translate(src.replace(old, new))
        except ValueError as e:
            if not str(e).startswith(expected):
                raise
        else:
            raise ValueError(f"shape control accepted: {new}")
    print(f"Refused {len(controls)} unexpected Core, ledger or spelling changes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--compiled", action="store_true")
    args = parser.parse_args()
    src = sources()
    output = translate(src)
    if args.write:
        TARGET.write_text(output, encoding="utf-8")
    elif TARGET.read_text(encoding="utf-8") != output:
        raise ValueError("assumption ledger source projection changed")
    check_shapes(src)
    if args.mutations:
        check_mutations(src, translate, TARGET.name, ["AssumptionLedgerSource", "AssumptionLedger"],
                        [(old, new, "AssumptionLedger") for _, old, new in MUTATIONS])
        print(f"Checked {len(MUTATIONS)} altered traversal, validation and admission rules.")
    if args.compiled:
        compiled_controls()


if __name__ == "__main__":
    main()
