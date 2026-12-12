"""Lift the raw-syntax encoding of the statement observer into Lean.

`crates/kamotsu/src/native_proof/audit/statement_syntax.rs` exports each Ukehi binder,
carrier, pattern and term as JSON for the independent printer. The generated module gives
the same encoding over the Lean model of the Rust syntax, so the correspondence theorem
and the released-statement replay use one representation.

Each encoder function starts at a unique header line ending with its opening brace and must
be brace-balanced to its closing brace; lines are searched outside comments and literals, as
`rust_lexical.lex` reads them, and whitespace is collapsed outside string literals only.
Each encoder must be one match on its exact parameter (`&b.spelling`, `k`, `p`, `t`). The
complete `export` function, which writes each goal's ordered declarations, premises, claim and
released statement, and `original_statement` in `audit.rs`, which prints that statement with
the Rust printer, must equal the reviewed token sequences. A lexical screen checks that both
modules have exactly the reviewed imports and no trait, macro definition or unreviewed
top-level attribute, and that the kamotsu crate defines no macro they use. The meaning of
`json!`, `format!`, `Debug` for `Op`, `BigInt` decimal display and the std methods is assumed
and modeled by the reviewed Lean definitions.
"""
import argparse
import json
from pathlib import Path
import re

from rust_lexical import code_only, crate_files, crate_screen, lex, module_screen, tokens
from source_mutations import check_mutations
from statement_terms import SOURCE as TERM_SOURCE, rust_variants

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/audit/statement_syntax.rs"
AUDIT = HERE.parents[3] / "crates/kamotsu/src/native_proof/audit.rs"
CRATE = HERE.parents[3] / "crates/kamotsu/src"
IMPORTS = ["use serde_json::{json, Value};", "use std::{fs::File, io::{BufWriter, Write}, path::PathBuf,};",
           "use ukehi::term::{Bv, Carrier, Pat, Spelling, Term};"]
AUDIT_IMPORTS = ["use super::{lower::Formula, Branches};", "use serde_json::{json, Value};",
                 "use std::{cell::RefCell, fs, path::PathBuf};",
                 "use ukehi::{term::{carrier_text, goal_statement, Op, Printer, Term}, Goal,};"]
PROTECTED = {"String", "Vec", "Option", "Result", "Ok", "Err", "Some", "None", "Box", "Default", "Clone",
             "Iterator", "IntoIterator", "ToString", "Value", "usize", "u32", "u64", "str", "bool", "char"}
# The reviewed export of each goal: ordered declarations, ordered premises, the claim, and the
# statement and names printed by the Rust printer.
EXPORT = """pub(super) fn export() {
    let package = PathBuf::from(std::env::var_os("MAKOTO_AUDIT_PACKAGE").unwrap());
    let output = PathBuf::from(std::env::var_os("MAKOTO_AUDIT_TRACE").unwrap());
    let pkg = crate::package::load(&package)
        .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let generated = crate::prove::generate_goals(&pkg).unwrap();
    let mut out = BufWriter::new(File::create(output).unwrap());
    out.write_all(br#"{"definitions":"#).unwrap();
    serde_json::to_writer(&mut out, &generated.bundle.defs).unwrap();
    out.write_all(br#","goals":["#).unwrap();
    for (i, ob) in generated.obligations.list.iter().enumerate() {
        if i > 0 {
            out.write_all(b",").unwrap();
        }
        let g = &ob.goal;
        let declarations: Vec<_> = g
            .binders
            .iter()
            .map(|b| json!([binder(&b.bv), carrier(&b.carrier)]))
            .collect();
        let hypotheses: Vec<_> = g.hyps.iter().map(|h| term(&h.term)).collect();
        let (statement, names) = super::original_statement(g);
        serde_json::to_writer(
            &mut out,
            &json!([
                ob.id,
                declarations,
                hypotheses,
                term(&g.claim),
                statement,
                names
            ]),
        )
        .unwrap();
    }
    out.write_all(b"]}").unwrap();
    out.flush().unwrap();
}"""
ORIGINAL = """fn original_statement(goal: &Goal) -> (String, Vec<String>) {
    let vars: Vec<_> = goal
        .binders
        .iter()
        .map(|b| (b.bv.clone(), b.carrier.clone()))
        .collect();
    let hyps: Vec<_> = goal.hyps.iter().map(|h| h.term.clone()).collect();
    goal_statement(&vars, &hyps, &goal.claim).expect("print regenerated goal")
}"""
OUTPUT = HERE / "StatementTermSyntax.lean"
STRING = r'"(?:[^"\\]|\\.)*"'
IDENT = r"[a-z_][a-z0-9_]*"
CARRIERS = {"Unit": "unit", "Bool": "bool", "Int": "int", "Prop": "prop", "List": "list",
            "Vector": "vector", "Map": "map", "Set": "set", "Option": "option", "Named": "named"}


def function(source, header):
    """The body of the unique top-level function whose header line is `header` followed by its
    opening brace, up to its brace-balanced closing brace, with comments and whitespace
    collapsed to single spaces outside literals. Lines are searched in code only."""
    code = code_only(source)
    found = list(re.finditer(r"^" + header + r"\{\n", code, re.M))
    if len(found) != 1:
        raise ValueError(f"expected one observer function {header!r}")
    end = re.search(r"^\}$", code[found[0].end():], re.M)
    if end is None:
        raise ValueError(f"unterminated observer function {header!r}")
    body = source[found[0].end():found[0].end() + end.start()]
    depth = 0
    for t in tokens(body):
        depth += (t == "{") - (t == "}")
        if depth < 0:
            break
    if depth:
        raise ValueError(f"the observer function {header!r} does not end at its closing brace")
    text = "".join(" " if kind in ("space", "comment") else body[i:j] for kind, i, j in lex(body))
    return re.sub(STRING + r"| +", lambda m: m[0] if m[0].startswith('"') else " ", text).strip()


def pinned(source, template, where):
    """The token sequence of `template` occurs exactly once, with no attribute before it."""
    toks, want = tokens(source), tokens(template)
    found = [i for i in range(len(toks) - len(want) + 1) if toks[i:i + len(want)] == want]
    if len(found) != 1 or (found[0] > 0 and toks[found[0] - 1] not in ("}", ";")):
        raise ValueError(f"{where} differs from the reviewed function")
    name = want[want.index("fn") + 1]
    if sum(toks[i:i + 2] == ["fn", name] for i in range(len(toks) - 1)) != 1:
        raise ValueError(f"{where} defines {name} more than once")


def screen(source, audit, crate):
    """Both modules have exactly the reviewed imports, no trait, macro definition or
    unreviewed attribute; the crate defines no macro they use."""
    module_screen("native_proof/audit/statement_syntax.rs", source, IMPORTS, PROTECTED, {"test", "ignore"})
    module_screen("native_proof/audit.rs", audit, AUDIT_IMPORTS, PROTECTED, {"test", "ignore", "derive"},
                  {"thread_local"})
    pinned(source, EXPORT, "the observer export")
    pinned(audit, ORIGINAL, "original_statement")
    macros = set()
    for text in (source, audit):
        toks = tokens(text)
        macros |= {toks[k - 1] for k in range(1, len(toks) - 1)
                   if toks[k] == "!" and re.fullmatch(r"[a-z_]\w*", toks[k - 1]) and toks[k + 1] in ("(", "[", "{")}
    crate_screen(crate, macros)


def split_top(text):
    parts, depth, current, quoted = [], 0, "", False
    for i, ch in enumerate(text):
        if ch == '"' and (i == 0 or text[i - 1] != "\\"):
            quoted = not quoted
        if not quoted:
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
        if ch == "," and depth == 0 and not quoted:
            parts.append(current.strip())
            current = ""
        else:
            current += ch
    if current.strip():
        parts.append(current.strip())
    return parts


def arms(body, prefix, scrutinee):
    """Split `match scrutinee { P => e, ... }` into (pattern, expression) pairs."""
    m = re.fullmatch(r"match " + re.escape(scrutinee) + r" \{ (.*) \}", body)
    if not m:
        raise ValueError(f"expected a single match on {scrutinee} in the {prefix} encoder")
    pieces = re.split(r"(?:^|,? )(?=" + prefix + r"::)", m[1])
    result = []
    for piece in pieces:
        piece = piece.strip().rstrip(",").strip()
        if not piece:
            continue
        pm = re.fullmatch(prefix + r"::(\w+)(?:\(([^)]*)\)| \{ ([^}]*) \})? => (.*)", piece)
        if not pm:
            raise ValueError(f"unrecognized {prefix} encoder arm {piece!r}")
        expr = pm[4].strip()
        if block := re.fullmatch(r"\{ (.*) \}", expr):
            expr = block[1].strip()
        binds = pm[2] if pm[2] is not None else pm[3]
        names = [] if binds is None else [b.strip().rstrip(",").strip() for b in binds.split(",") if b.strip()]
        result.append((pm[1], names, expr))
    return result


class Encoder:
    def __init__(self, env):
        self.env = env
        self.helpers = []

    def value(self, item):
        if re.fullmatch(STRING, item):
            return ".str " + json.dumps(json.loads(item), ensure_ascii=False)
        if re.fullmatch(IDENT, item):
            kind = self.env.get(item)
            if kind == "Bid":
                return f"toJson {item}"
            if kind in ("String", "&'static str"):
                return f".str {item}"
            raise ValueError(f"unencoded observer value {item!r}")
        if m := re.fullmatch(r"(" + IDENT + r")\.to_string\(\)", item):
            if self.env.get(m[1]) != "BigInt":
                raise ValueError("unrecognized decimal conversion")
            return f".str (toString {m[1]})"
        if m := re.fullmatch(r'format!\("\{(' + IDENT + r'):\?\}"\)', item):
            if self.env.get(m[1]) != "Op":
                raise ValueError("unrecognized debug formatting")
            return f".str (operatorTag {m[1]})"
        if m := re.fullmatch(r"(term|carrier|binder)\((" + IDENT + r")\)", item):
            expected = {"term": ("Box<Term>",), "carrier": ("Carrier",), "binder": ("Bv",)}[m[1]]
            if self.env.get(m[2]) not in expected:
                raise ValueError(f"wrong encoder argument {item!r}")
            return f"{m[1]} {m[2]}"
        if m := re.fullmatch(r"terms\((" + IDENT + r")\)", item):
            if self.env.get(m[1]) != "Vec<Term>":
                raise ValueError("unrecognized term list")
            return f".arr ⟨terms {m[1]}⟩"
        if m := re.fullmatch(r"(" + IDENT + r") \.iter\(\) \.map\(\|\((" + IDENT + r"), (" + IDENT +
                             r")\)\| json!\(\[(.*)\]\)\) \.collect::<Vec<_>>\(\)", item):
            kind = self.env.get(m[1])
            if kind == "Vec<(Pat, Term)>":
                local = {m[2]: "Pat", m[3]: "Term"}
            elif kind == "Vec<(String, Term)>":
                local = {m[2]: "String", m[3]: "Term"}
            else:
                raise ValueError("unrecognized mapped list")
            inner = Encoder(local)
            elements = []
            for part in split_top(m[4]):
                if pm := re.fullmatch(r"pattern\((" + IDENT + r")\)", part):
                    if local.get(pm[1]) != "Pat":
                        raise ValueError("pattern of a non-pattern")
                    elements.append(f"pattern {pm[1]}")
                elif pm := re.fullmatch(r"term\((" + IDENT + r")\)", part):
                    if local.get(pm[1]) != "Term":
                        raise ValueError("term of a non-term")
                    elements.append(f"term {pm[1]}")
                else:
                    elements.append(inner.value(part))
            name = "encodeArms" if kind == "Vec<(Pat, Term)>" else "encodeFields"
            element_type = "Pat × Term" if name == "encodeArms" else "String × Term"
            self.helpers.append((name, [
                f"def {name} (xs : List ({element_type})) : List Json := match xs with",
                "  | [] => []",
                f"  | ({m[2]}, {m[3]}) :: rest => .arr #[{', '.join(elements)}] :: {name} rest",
                "termination_by structural xs"]))
            return f".arr ⟨{name} {m[1]}⟩"
        raise ValueError(f"unrecognized observer encoding {item!r}")


def array(expr, env):
    m = re.fullmatch(r"json!\(\[(.*)\]\)", expr)
    if not m:
        raise ValueError(f"expected a JSON array, not {expr!r}")
    encoder = Encoder(env)
    return ".arr #[" + ", ".join(encoder.value(p) for p in split_top(m[1])) + "]", encoder.helpers


def extract(source, term_source=None, audit=None, crate=None):
    term_source = TERM_SOURCE.read_text() if term_source is None else term_source
    audit = AUDIT.read_text() if audit is None else audit
    crate = [(p, t) for p, t in crate_files(CRATE)] if crate is None else crate
    screen(source, audit, crate)
    variants = dict(rust_variants(term_source, "Term"))
    patterns = dict(rust_variants(term_source, "Pat"))
    out = ["-- Generated by statement_term_syntax.py from",
           "-- crates/kamotsu/src/native_proof/audit/statement_syntax.rs.",
           "import Lean.Data.Json.FromToJson.Basic", "import audit.NativeProof.StatementTermSource", "",
           "namespace NativeProof.StatementTermSyntax", "open StatementCarrierSource StatementTermSource",
           "open Lean (Json toJson)", ""]
    bm = re.fullmatch(r'let spelling = match &b\.spelling \{ Spelling::Fixed\(name\) => (json!\(\[.*?\]\)), '
                      r'Spelling::Witness => (json!\(\[.*?\]\)), Spelling::MatchLet => (json!\(\[.*?\]\)), \}; '
                      r'json!\(\[b\.id, spelling\]\)', function(source, r"fn binder\(b: &Bv\) -> Value "))
    if not bm:
        raise ValueError("unrecognized binder encoding")
    spellings = [array(bm[1], {"name": "String"})[0], array(bm[2], {})[0], array(bm[3], {})[0]]
    out += ["def binder (b : Bv) : Json :=", "  .arr #[toJson b.id, match b.spelling with",
            f"    | .Fixed name => {spellings[0]}", f"    | .Witness => {spellings[1]}",
            f"    | .MatchLet => {spellings[2]}]", ""]
    out.append("def carrier : Ty → Json")
    seen = []
    for name, binds, expr in arms(function(source, r"fn carrier\(k: &Carrier\) -> Value "), "Carrier", "k"):
        if name not in CARRIERS:
            raise ValueError(f"unknown carrier {name}")
        seen.append(name)
        env = {}
        if name == "Map":
            if len(binds) != 2 or binds[0] == binds[1]:
                raise ValueError("map key and value bindings")
            env = {key: "Carrier" for key in binds}
        elif name in ("List", "Vector", "Set", "Option"):
            if len(binds) != 1:
                raise ValueError("carrier element binding")
            env[binds[0]] = "Carrier"
        elif name == "Named":
            if binds != ["module", "name"]:
                raise ValueError("named carrier binding")
            env = {"module": "String", "name": "String"}
        elif binds:
            raise ValueError("unexpected carrier binding")
        encoded, _ = array(expr, env)
        out.append(f"  | .{CARRIERS[name]}" + "".join(" " + b for b in binds) + " => " + encoded)
    if sorted(seen) != sorted(CARRIERS):
        raise ValueError("carrier encoder does not cover each carrier once")
    out += ["", "def pattern : Pat → Json"]
    pm = arms(function(source, r"fn pattern\(p: &Pat\) -> Value "), "Pat", "p")
    if [p[0] for p in pm] != ["Some", "None", "Ctor", "Wild"]:
        raise ValueError("pattern encoder does not cover each pattern once")
    for name, binds, expr in pm:
        if name == "Some":
            m = re.fullmatch(r'json!\(\[(' + STRING + r'), b\.as_ref\(\)\.map\(binder\)\]\)', expr)
            if not m or binds != ["b"]:
                raise ValueError("unrecognized optional binder pattern")
            out.append(f"  | .Some b => .arr #[.str {json.dumps(json.loads(m[1]), ensure_ascii=False)}, "
                       "match b with | some b => binder b | none => .null]")
        else:
            declared = patterns[name]
            if declared and declared[0][0] is not None:
                if sorted(binds) != sorted(f for f, _ in declared):
                    raise ValueError(f"incomplete record pattern for {name}")
                binds = [f for f, _ in declared]
            elif len(binds) != len(declared):
                raise ValueError(f"arity mismatch for {name}")
            if any(t != "String" for _, t in declared):
                raise ValueError(f"unencoded field type of pattern {name}")
            env = {b: "String" for b in binds}
            out.append(f"  | .{name}" + "".join(" " + b for b in binds) + " => " + array(expr, env)[0])
    out += ["", "mutual", "def term (t : Term) : Json := match t with"]
    helpers, covered = {}, []
    for name, binds, expr in arms(function(source, r"fn term\(t: &Term\) -> Value "), "Term", "t"):
        if name not in variants:
            raise ValueError(f"unknown term variant {name}")
        declared = variants[name]
        if declared and declared[0][0] is not None:
            if sorted(binds) != sorted(f for f, _ in declared):
                raise ValueError(f"incomplete record pattern for {name}")
            env = {f: t for f, t in declared}
            binds = [f for f, _ in declared]
        else:
            if len(binds) != len(declared):
                raise ValueError(f"arity mismatch for {name}")
            env = {b: t for b, (_, t) in zip(binds, declared)}
        encoded, extra = array(expr, env)
        for helper, lines in extra:
            if helper in helpers and helpers[helper] != lines:
                raise ValueError(f"two encodings for {helper}")
            helpers[helper] = lines
        covered.append(name)
        out.append(f"  | .{name}" + "".join(" " + b for b in binds) + " => " + encoded)
    if sorted(covered) != sorted(variants) or len(covered) != len(set(covered)):
        raise ValueError("term encoder does not cover each variant once")
    out.append("termination_by structural t")
    tm = function(source, r"fn terms\(ts: &\[Term\]\) -> Vec<Value> ")
    if tm != "ts.iter().map(term).collect()":
        raise ValueError("unrecognized term list encoding")
    out += ["def terms (ts : List Term) : List Json := match ts with", "  | [] => []",
            "  | t :: rest => term t :: terms rest", "termination_by structural ts"]
    for name in sorted(helpers):
        out.extend(helpers[name])
    out += ["end", ""]
    out += ["/-- One ordered goal declaration as exported by the observer. -/",
            "def declaration (d : Bv × Ty) : Json := .arr #[binder d.1, carrier d.2]", "",
            "end NativeProof.StatementTermSyntax", ""]
    return "\n".join(out)


# Each changed observer encoding must break the named correspondence proof.
MUTATIONS = [
    ('json!(["Map", carrier(k), carrier(v)])', 'json!(["Map", carrier(v), carrier(k)])', "StatementTerms"),
    ('json!(["Set", carrier(e)])', 'json!(["List", carrier(e)])', "StatementTerms"),
    ('Carrier::Vector(elem) => json!(["Vector", carrier(elem)])',
     'Carrier::Vector(elem) => json!(["List", carrier(elem)])', "StatementTerms"),
    ("term(value), term(body)])", "term(body), term(value)])", "StatementTerms"),
    ('Term::Exists(b, k, body) => json!(["Exists",', 'Term::Exists(b, k, body) => json!(["Forall",', "StatementTerms"),
    ('Pat::Wild => json!(["Wild"])', 'Pat::Wild => json!(["None"])', "StatementTerms"),
    ('Term::Int(n) => json!(["Int", n.to_string()])', 'Term::Int(n) => json!(["Nat", n.to_string()])',
     "StatementTerms"),
    ('json!(["Dite", binder(w), term(p), term(a), term(b)])', 'json!(["Dite", binder(w), term(p), term(b), term(a)])',
     "StatementTerms"),
]


# The reviewed carrier encoder, for the commented-copy control below.
CARRIER = """fn carrier(k: &Carrier) -> Value {
    match k {
        Carrier::Unit => json!(["Unit"]),
        Carrier::Bool => json!(["Bool"]),
        Carrier::Int => json!(["Int"]),
        Carrier::Prop => json!(["Prop"]),
        Carrier::List(elem) => json!(["List", carrier(elem)]),
        Carrier::Vector(elem) => json!(["Vector", carrier(elem)]),
        Carrier::Map(k, v) => json!(["Map", carrier(k), carrier(v)]),
        Carrier::Set(e) => json!(["Set", carrier(e)]),
        Carrier::Option(elem) => json!(["Option", carrier(elem)]),
        Carrier::Named { module, name } => json!(["Named", module, name]),
    }
}
"""
# Each changed observer must stop extraction: the reviewer's three edits, code on a header
# line, a changed export or printed statement, and edits to the names the encoders rely on.
# Each entry names the file it edits: the observer or audit.rs.
REFUSALS = [
    ("observer", "fn term(t: &Term) -> Value {\n    match t {", "fn term(t: &Term) -> Value {\n    match &Term::True {",
     "wrong term scrutinee (reviewer)"),
    ("observer", "            .binders\n            .iter()\n            .map(|b| json!([binder(&b.bv)",
     "            .binders\n            .iter()\n            .rev()\n            .map(|b| json!([binder(&b.bv)",
     "declarations reversed (reviewer)"),
    ("observer", "let hypotheses: Vec<_> = g.hyps.iter().map(", "let hypotheses: Vec<_> = g.hyps.iter().take(0).map(",
     "premises truncated (reviewer)"),
    ("observer", "fn carrier(k: &Carrier) -> Value {\n    match k {", "fn carrier(k: &Carrier) -> Value {\n    match &Carrier::Int {",
     "wrong carrier scrutinee"),
    ("observer", "fn pattern(p: &Pat) -> Value {\n    match p {", "fn pattern(p: &Pat) -> Value {\n    match &Pat::Wild {",
     "wrong pattern scrutinee"),
    ("observer", "fn term(t: &Term) -> Value {\n", "fn term(t: &Term) -> Value { let t = &Term::True;\n",
     "statement on the header line"),
    ("observer", "                term(&g.claim),\n", "                term(&Term::True),\n", "claim replaced in the export"),
    ("observer", "use ukehi::term::{Bv, Carrier, Pat, Spelling, Term};",
     "use ukehi::term::{Bv, Carrier, Pat, Spelling, Term};\nuse crate::shadow::Maps;", "unreviewed import"),
    ("observer", "fn terms(ts: &[Term]) -> Vec<Value> {", "trait Maps { fn iter(self); }\n\nfn terms(ts: &[Term]) -> Vec<Value> {",
     "top-level trait item"),
    ("observer", "fn term(t: &Term) -> Value {\n", "#[cfg(any())]\nfn term(t: &Term) -> Value {\n",
     "conditionally compiled encoder"),
    ("audit", "let hyps: Vec<_> = goal.hyps.iter().map(|h| h.term.clone()).collect();",
     "let hyps: Vec<_> = goal.hyps.iter().skip(1).map(|h| h.term.clone()).collect();",
     "premises dropped from the printed statement"),
    ("audit", "use std::{cell::RefCell, fs, path::PathBuf};", "use std::{cell::RefCell, fs, path::PathBuf};\nuse crate::shadow::*;",
     "glob import in audit.rs"),
    ("observer", "fn terms(ts: &[Term]) -> Vec<Value> {",
     "const HIDE: &str = r\"\\\";\nmacro_rules! json { ($($t:tt)*) => { Value::Null }; }\nconst SHOW: char = '\"';\n\n"
     "fn terms(ts: &[Term]) -> Vec<Value> {", "macro_rules! hidden after a raw string"),
    ("observer", "fn carrier(k: &Carrier) -> Value {\n    match k {\n        Carrier::Unit => json!([\"Unit\"]),\n"
     "        Carrier::Bool => json!([\"Bool\"]),\n        Carrier::Int => json!([\"Int\"]),\n",
     "/*\n" + CARRIER + "*/\nfn carrier(k: &Carrier)\n    -> Value {\n    match k {\n        Carrier::Unit => json!([\"Unit\"]),\n"
     "        Carrier::Bool => json!([\"Bool\"]),\n        Carrier::Int => json!([\"Bool\"]),\n",
     "original encoder in a comment, changed encoder on a split header"),
]
CRATE_REFUSALS = [
    ("lib.rs", "#[macro_use]\nmod shadow;\n", "macro_use in the crate"),
    ("identity.rs", "macro_rules! json { ($($t:tt)*) => { serde_json::Value::Null }; }\n", "crate macro_rules! for json"),
]
# Edits that leave the encoding unchanged must give the same model.
INVARIANT = [
    ("        Pat::Ctor {\n            module,\n            ty,\n            variant,\n        } => json!",
     "        Pat::Ctor {\n            variant,\n            ty,\n            module,\n        } => json!",
     "constructor pattern fields bound in another order"),
]


def refusals(source):
    audit, crate, generated = AUDIT.read_text(), crate_files(CRATE), extract(source)
    for target, old, new, why in REFUSALS:
        text = source if target == "observer" else audit
        if text.count(old) != 1:
            raise ValueError(f"missing unique refusal site ({why}): {old!r}")
        changed = text.replace(old, new)
        try:
            extract(changed, None, audit, crate) if target == "observer" else extract(source, None, changed, crate)
        except ValueError as e:
            print(f"Extraction refused ({why}): {e}", flush=True)
        else:
            raise ValueError(f"expected extraction to refuse: {why}")
    for name, text, why in CRATE_REFUSALS:
        changed = [(path, body + "\n" + text if path == name else body) for path, body in crate]
        if changed == crate:
            raise ValueError(f"missing crate file {name}")
        try:
            extract(source, None, audit, changed)
        except ValueError as e:
            print(f"Extraction refused ({why}): {e}", flush=True)
        else:
            raise ValueError(f"expected extraction to refuse: {why}")
    for old, new, why in INVARIANT:
        if source.count(old) != 1:
            raise ValueError(f"missing unique invariance site ({why})")
        if extract(source.replace(old, new), None, audit, crate) != generated:
            raise ValueError(f"the model changed: {why}")
        print(f"Same model ({why})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    generated = extract(source)
    if args.write:
        OUTPUT.write_text(generated)
    elif OUTPUT.read_text() != generated:
        raise ValueError("statement observer encoding changed; regenerate and review")
    if args.mutations:
        refusals(source)
        check_mutations(source, extract, OUTPUT.name, [OUTPUT.stem, "StatementTerms", "StatementTermGoal"],
                        MUTATIONS)


if __name__ == "__main__":
    main()
