"""Lift the selector dispatch of the native checker into Lean.

`crates/kamotsu/src/native_proof/mod.rs` routes each certificate selector in `check` (pinned
by `evidence_decoder.py`), then regenerates branches in `matrices` and composite subgoals in
`component_goals`. This extractor consumes the complete token streams of both functions: the
exact signatures, the scope check `single_scope(goal)?;` as the first statement, a rest that is
only the match on the selector parameter (and, for `component_goals`, the fixed nonempty-result
tail), one arm per selector with no guard or binding, Rust's first-match order and a single final
rejecting wildcard in `component_goals`. Each arm body must match one closed template exactly.
The definition of `single_scope` is pinned as well. A lexical screen (`rust_lexical.py`)
checks that the module roots, macros, prelude names and methods used by the arms are bound as
reviewed: every module root is a `mod` item of `mod.rs`; the top-level imports are exactly the
reviewed ones, so no glob, alias or trait whose method could take precedence enters scope;
`mod.rs` declares no trait, external crate or item named like a prelude name, invokes no macro at
top level and carries only the reviewed attributes; `single_scope` names exactly one top-level
item; and the crate defines no `macro_rules!` for a used macro, uses no `#[macro_use]` and declares
no external crate. Anything else stops extraction. The meaning of the std names, of the attribute
macros and of `ukehi::Goal::repeats_identity` is assumed. `SelectorDispatch.lean` pins the routes
and proves the dispatch properties of the abstract checker. The routes do not show the scope check.
"""
import argparse
import json
from pathlib import Path
import re

from rust_lexical import EXTERN, closing, crate_files, crate_screen, module_screen, tokens, top_level
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/mod.rs"
OUTPUT = HERE / "SelectorDispatchSource.lean"
CRATE = HERE.parents[3] / "crates/kamotsu/src"
# Prelude and macro names the arm templates rely on.
PRELUDE = {"matches", "vec", "Ok", "Err", "Some", "None", "Result", "Option", "String", "Vec", "Box"}


def lean_string(text):
    return json.dumps(text, ensure_ascii=False)


def ident(name):
    return name[0].lower() + name[1:]


def matches(template, body):
    """Match Rust tokens against a template. `$PATH` is a `::`-separated path, `$ARGS` the
    tokens up to the closing parenthesis, `$STR` a string literal, `$N` a number and `$SEL` a
    selector name. Returns the captured texts in order, or None."""
    pattern, text = tokens(template), tokens(body)

    def go(i, j, captured):
        if i == len(pattern):
            return captured if j == len(text) else None
        p = pattern[i]
        if p == "$" and i + 1 < len(pattern):
            kind = pattern[i + 1]
            if kind == "PATH":
                k = j
                if k >= len(text) or not re.fullmatch(r"[a-z_][a-z0-9_]*", text[k]):
                    return None
                k += 1
                while k + 1 < len(text) and text[k] == "::" and re.fullmatch(r"[a-z_][a-z0-9_]*", text[k + 1]):
                    k += 2
                return go(i + 2, k, captured + ["".join(text[j:k])])
            if kind == "ARGS":
                k = j
                while k < len(text) and text[k] not in "()":
                    k += 1
                return go(i + 2, k, captured + [" ".join(text[j:k]).replace(" ,", ",").replace(" :: ", "::")])
            if kind == "STR":
                if j < len(text) and text[j].startswith('"'):
                    return go(i + 2, j + 1, captured + [json.loads(text[j])])
                return None
            if kind == "N":
                if j < len(text) and text[j].isdigit():
                    return go(i + 2, j + 1, captured + [text[j]])
                return None
            if kind == "SEL":
                if j < len(text) and re.fullmatch(r"[A-Z]\w*", text[j]):
                    return go(i + 2, j + 1, captured + [text[j]])
                return None
        if j < len(text) and text[j] == p:
            return go(i + 1, j + 1, captured)
        return None

    return go(0, 0, [])


def item(toks, name, signature):
    """The body tokens of the unique `fn name`, whose complete signature must be `signature`
    and which must carry no attribute or visibility."""
    found = [i for i in range(len(toks) - 2) if toks[i] == "fn" and toks[i + 1] == name and toks[i + 2] == "("]
    if len(found) != 1:
        raise ValueError(f"expected one Rust function {name}")
    i = found[0]
    if i == 0 or toks[i - 1] not in ("}", ";"):
        raise ValueError(f"unexpected attribute or visibility on {name}")
    j = closing(toks, i + 2) + 1
    while j < len(toks) and toks[j] != "{":
        j += 1
    if toks[i:j] != tokens(signature):
        raise ValueError(f"changed signature of {name}: {' '.join(toks[i:j])}")
    return toks[j:closing(toks, j) + 1]


def parse_arms(toks):
    """Split the tokens inside a match block into (selectors, body) arms. A pattern is a
    `|`-separated list of `Translation::Name`, or `_`; guards, bindings and attributes stop
    extraction."""
    arms, i = [], 0
    while i < len(toks):
        if toks[i] == "_":
            names, i = None, i + 1
        else:
            names = []
            while True:
                if toks[i:i + 2] == ["Translation", "::"] and i + 2 < len(toks) and \
                        re.fullmatch(r"[A-Z]\w*", toks[i + 2]):
                    names.append(toks[i + 2])
                    i += 3
                else:
                    raise ValueError(f"unrecognized selector pattern {' '.join(toks[i:i + 6])!r}")
                if i < len(toks) and toks[i] == "|":
                    i += 1
                    continue
                break
        if i >= len(toks) or toks[i] != "=>":
            raise ValueError(f"unrecognized selector pattern {' '.join(toks[max(0, i - 4):i + 4])!r}")
        i += 1
        if i < len(toks) and toks[i] == "{":
            k = closing(toks, i)
            body = toks[i:k + 1]
            i = k + 1
            if i < len(toks) and toks[i] == ",":
                i += 1
        else:
            k, depth = i, 0
            while k < len(toks) and not (depth == 0 and toks[k] == ","):
                depth += toks[k] in "([{"
                depth -= toks[k] in ")]}"
                k += 1
            body = toks[i:k]
            i = k + 1
        if not body:
            raise ValueError("empty match arm")
        arms.append((names, " ".join(body)))
    return arms


# Both functions check their own `goal` before an arm reads it. `single_scope` returns
# `Result<(), String>` and both callers return `Result<_, String>`, so `?` can only leave the
# function early, with the error. That `Goal::repeats_identity` finds every goal in which one
# identity names two variables is assumed. `evidence_decoder.py` also pins this function and both
# calls.
SCOPE = "fn single_scope(goal: &ukehi::Goal) -> Result<(), String>"
SCOPE_BODY = "{ if goal.repeats_identity() { return Err($STR.into()); } Ok(()) }"
SCOPE_CALL = "single_scope(goal)?;"


def scoped(body, name):
    """The function body without its first statement, which must be exactly the scope check."""
    call = tokens(SCOPE_CALL)
    if body[1:1 + len(call)] != call:
        raise ValueError(f"{name} does not begin with the scope check {SCOPE_CALL}")
    return body[:1] + body[1 + len(call):]


def selector_match(body, scrutinee):
    """`{ match scrutinee { arms } }` as the complete rest of the function body."""
    if body[:4] != ["{", "match", scrutinee, "{"] or closing(body, 3) != len(body) - 2:
        raise ValueError(f"the body is not exactly a match on {scrutinee}")
    return parse_arms(body[4:-2])


# The reviewed top-level imports of `mod.rs`. None brings a trait with a method the arms or
# `single_scope` call into scope, and none binds a module root, macro or prelude name.
IMPORTS = [
    "use closed_test::ClosedTests;",
    "use crate::commands::{write_atomic, Ctx, FAILURE, SUCCESS};",
    "use crate::prove::{self, Generated, Outcome};",
    "use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind, Span};",
    "use serde::{Deserialize, Serialize};",
    "use serde_json::json;",
    "use std::collections::BTreeMap;",
    "use std::path::Path;",
    "use ukehi::OpenReason;",
]


def screen(source, crate, roots, macros):
    """The names the arms use resolve as reviewed: `mod.rs` passes `module_screen` with the
    reviewed imports, declares every module root as exactly one `mod` item and `single_scope` as
    exactly one function, and no crate file defines a used macro, uses `#[macro_use]` or declares
    an external crate."""
    module_screen("native_proof/mod.rs", source, IMPORTS, PRELUDE, {"cfg", "derive", "serde"})
    toks = tokens(source)
    top = top_level(toks)
    for root in roots:
        decls = [k for k in top if toks[k] == "mod" and toks[k + 1:k + 3] == [root, ";"]]
        if len(decls) != 1:
            raise ValueError(f"module root {root} is not a mod item of mod.rs")
    # Another item or a macro with this name would be a second top-level occurrence, and the reviewed
    # imports do not bind it. The one that remains is the function pinned in `extract`.
    if [toks[k - 1] for k in top if toks[k].removeprefix("r#") == "single_scope"] != ["fn"]:
        raise ValueError("single_scope is not exactly one top-level function of mod.rs")
    crate_screen([("native_proof/mod.rs", source), *crate], macros)


TRIVIAL = "Ok((vec![vec![vec![-1]]], None))"

# Each complex arm is recognized only in this exact form: the goal reductions in source
# order, the guards of the closed result, and the closed result itself.
REFINES = [
    ("""{ let mut smaller = goal.clone(); premises::slice(&mut smaller)?;
        if smaller.hyps.len() == goal.hyps.len() { return Err($STR.into()); }
        let mut expanded = predicates::expose(&smaller, definitions)?;
        definitions.evaluate_context(&mut expanded);
        if expanded.claim == ukehi::term::Term::True || congruence::ordered(&expanded) { return TRIVIAL; }
        matrices(Translation::Focused, definitions, &expanded) }""",
     ["premises::slice", "fewer premises", "predicates::expose", "definitions.evaluate_context"],
     ["claim = True", "congruence::ordered"], "trivial"),
    ("""{ let g = predicates::ground(goal, definitions)?;
        if g.claim == ukehi::term::Term::True || congruence::establish(&g) { return TRIVIAL; }
        matrices(Translation::Focused, definitions, &g) }""",
     ["predicates::ground"], ["claim = True", "congruence::establish"], "trivial"),
    ("""{ let mut reduced = goal.clone();
        if !definitions.evaluate_encodings(&mut reduced) { return Err($STR.into()); }
        if reduced.claim == ukehi::term::Term::True { return TRIVIAL; }
        matrices(Translation::Focused, definitions, &reduced) }""",
     ["definitions.evaluate_encodings"], ["claim = True"], "trivial"),
    ("""{ let mut reduced = goal.clone();
        if !definitions.evaluate_context(&mut reduced) { return Err($STR.into()); }
        if reduced.claim == ukehi::term::Term::True { return TRIVIAL; }
        matrices(Translation::Focused, definitions, &reduced) }""",
     ["definitions.evaluate_context"], ["claim = True"], "trivial"),
    ("""{ let relation = records::relational(goal, definitions)?;
        if congruence::establish(&relation) { return TRIVIAL; }
        matrices(Translation::Focused, definitions, &relation) }""",
     ["records::relational"], ["congruence::establish"], "trivial"),
    ("""{ let mut reduced = goal.clone(); definitions.compute(&mut reduced);
        if reduced.claim == ukehi::term::Term::True { reduced.hyps.clear(); return lower::lower_with_notes(&reduced); }
        matrices(Translation::Focused, definitions, &reduced) }""",
     ["definitions.compute"], ["claim = True"], "lower::lower_with_notes without premises"),
]

TRIM = """{ let mut reduced = goal.clone(); context::simplify(&mut reduced)?;
    let keep = if matches!(translation, Translation::$SEL) { $N } else { $N };
    premises::select(&mut reduced, keep, keep)?;
    matrices(Translation::Focused, definitions, &reduced) }"""

# The shared arm of the three unfolding selectors. Its steps depend only on whether the
# selector is `Contextual`/`Focused` and whether it is `Focused`.
PIPELINE_SELECTORS = ["Expanded", "Contextual", "Focused"]
PIPELINE = """{
let focus = |g: &mut ukehi::Goal| { if matches!(translation, Translation::Focused) { premises::focus(g)?; }
Ok::<_, String>(()) };
let selected;
let goal = if matches!(translation, Translation::Focused) && goal.hyps.len() > 128 {
let mut g = goal.clone(); focus(&mut g)?; selected = g; &selected } else { goal };
let mut expanded = definitions.unfold(goal)?;
if matches!(translation, Translation::Contextual | Translation::Focused) {
context::ground_list_claim(&mut expanded)?; closed::simplify(&mut expanded)?;
records::normalize(&mut expanded, definitions)?; }
let mut opened = quantifiers::open(&expanded)?;
if matches!(translation, Translation::Contextual | Translation::Focused) {
if matches!(translation, Translation::Focused) { context::simplify(&mut opened)?; focus(&mut opened)?; }
instantiate::extend(&mut opened)?; context::simplify(&mut opened)?; options::simplify(&mut opened)?;
context::simplify(&mut opened)?; closed::simplify(&mut opened)?; focus(&mut opened)?;
let opens_index = matches!(opened.claim, ukehi::term::Term::Forall(..));
opened = quantifiers::open(&opened)?;
if opens_index { instantiate::extend(&mut opened)?; }
if ranges::establish(&opened) { return TRIVIAL; }
division::normalize(&mut opened)?; context::apply_implications(&mut opened);
sums::normalize(&mut opened, definitions.guarded_sums())?; prefixes::normalize(&mut opened)?;
list_equality::normalize(&mut opened)?; reads::normalize(&mut opened)?; packed::normalize(&mut opened)?;
truncation::normalize(&mut opened)?; conditionals::normalize(&mut opened)?; }
division::normalize(&mut opened)?; words::normalize(&mut opened)?; focus(&mut opened)?;
lower::lower_with_notes(&opened) }"""

ARG_FORMS = {"goal", "goal, definitions", "definitions, goal", "goal, definitions, Translation::Abstract",
             "goal, definitions, Translation::Focused"}


def form(template):
    return template.replace("TRIVIAL", TRIVIAL)


def call_args(args):
    if args not in ARG_FORMS:
        raise ValueError(f"unrecognized procedure arguments {args!r}")
    return lean_string(args)


def leaf_route(selectors, body):
    """The Lean route of one `matrices` arm, for each selector it covers."""
    if (m := matches("$PATH($ARGS)", body)) or (m := matches("Ok(($PATH($ARGS)?, None))", body)):
        return {s: f".call {lean_string(m[0])} {call_args(m[1])}" for s in selectors}
    if (m := matches(form("{ if $PATH($ARGS) { TRIVIAL } else { Err($STR.into()) } }"), body)) or \
            (m := matches(form("{ if !$PATH($ARGS) { return Err($STR.into()); } TRIVIAL }"), body)):
        return {s: f".establish {lean_string(m[0])} {call_args(m[1])}" for s in selectors}
    if (m := matches("Err($STR.into())", body)) or (m := matches("{ Err($STR.into()) }", body)):
        return {s: f".refuse {lean_string(m[0])}" for s in selectors}
    for template, steps, guards, closed in REFINES:
        if matches(form(template), body) is not None:
            if len(selectors) != 1:
                raise ValueError("a reduction arm covers several selectors")
            steps_l = "[" + ", ".join(lean_string(x) for x in steps) + "]"
            guards_l = "[" + ", ".join(lean_string(g) for g in guards) + "]"
            return {selectors[0]: f".refine {steps_l} {guards_l} {lean_string(closed)} .focused"}
    if (m := matches(TRIM, body)) is not None:
        if len(selectors) != 2 or m[0] not in selectors:
            raise ValueError("unrecognized premise trimming arm")
        other = next(x for x in selectors if x != m[0])
        return {m[0]: f".trim {m[1]} .focused", other: f".trim {m[2]} .focused"}
    if matches(form(PIPELINE), body) is not None:
        if selectors != PIPELINE_SELECTORS:
            raise ValueError("the unfolding pipeline covers different selectors")
        return {x: f".pipeline {str(x != 'Expanded').lower()} {str(x == 'Focused').lower()}" for x in selectors}
    raise ValueError(f"unrecognized matrices arm for {selectors}: {' '.join(tokens(body))[:160]}")


INDUCTION = """{ let obligations = definitions.recursive_induction_goals(goal)?;
    if obligations.len() < $N || obligations.len() > $N { return Err($STR.into()); }
    let mut results = Vec::new();
    for obligation in obligations { results.extend(sequent::components(&obligation, definitions)?);
    if results.len() > $N { return Err($STR.into()); } }
    results }"""

COMPONENT_TAIL = """} ; if goals.is_empty() { return Err($STR.into()); } Ok(goals) }"""


MATRICES = """fn matrices(translation: Translation, definitions: &ukehi::DefinitionBodies, goal: &ukehi::Goal,)
    -> Result<(Branches, Option<String>), String>"""
COMPONENTS = """fn component_goals(rule: Translation, goal: &ukehi::Goal, definitions: &ukehi::DefinitionBodies,)
    -> Result<Vec<ukehi::Goal>, String>"""


def crate_sources():
    return [(str(p.relative_to(CRATE)), p.read_text()) for p in sorted(CRATE.rglob("*.rs"))
            if p != SOURCE]


def extract(source, crate=None):
    crate = crate_sources() if crate is None else crate
    toks = tokens(source)
    enums = [k for k in range(len(toks) - 1) if toks[k:k + 2] == ["enum", "Translation"]]
    if len(enums) != 1 or toks[enums[0] + 2] != "{":
        raise ValueError("expected one Translation enum")
    variants = toks[enums[0] + 3:closing(toks, enums[0] + 2)]
    names = [t for t in variants if t != ","]
    if variants != [x for n in names for x in (n, ",")] or not all(re.fullmatch(r"[A-Z]\w*", n) for n in names):
        raise ValueError("unrecognized Translation enum")
    leaf = scoped(item(toks, "matrices", MATRICES), "matrices")
    composite = scoped(item(toks, "component_goals", COMPONENTS), "component_goals")
    if matches(SCOPE_BODY, " ".join(item(toks, "single_scope", SCOPE))) is None:
        raise ValueError("single_scope is not exactly the refusal of a repeated identity")
    roots = {toks_[k] for toks_ in (leaf, composite) for k in range(len(toks_) - 1)
             if toks_[k + 1] == "::" and (k == 0 or toks_[k - 1] != "::")
             and re.fullmatch(r"[a-z_][a-z0-9_]*", toks_[k])} - {"ukehi"}
    macros = {toks_[k] for toks_ in (leaf, composite) for k in range(len(toks_) - 1)
              if toks_[k + 1] == "!" and re.fullmatch(r"[a-z_]\w*", toks_[k])}
    screen(source, crate, roots, macros)
    routes = {}
    for covered, body in selector_match(leaf, "translation"):
        if covered is None:
            raise ValueError("matrices has a wildcard arm")
        for x, r in leaf_route(covered, body).items():
            if x in routes:
                raise ValueError(f"selector {x} is routed twice")
            routes[x] = r
    if sorted(routes) != sorted(names):
        raise ValueError(f"matrices does not route exactly the selectors: {sorted(set(names) ^ set(routes))}")
    if composite[:7] != ["{", "let", "goals", "=", "match", "rule", "{"]:
        raise ValueError("component_goals is not exactly the decomposition match and its tail")
    close = closing(composite, 6)
    if matches(COMPONENT_TAIL, " ".join(composite[close:])) is None:
        raise ValueError("component_goals no longer refuses empty decompositions in its tail")
    decomposes = {}
    arms = parse_arms(composite[7:close])
    if not arms or arms[-1][0] is not None or any(c is None for c, _ in arms[:-1]):
        raise ValueError("component_goals needs exactly one final wildcard arm")
    if matches("return Err($STR.into())", arms[-1][1]) is None:
        raise ValueError("component_goals accepts an unknown rule")
    for covered, body in arms[:-1]:
        if len(covered) != 1:
            raise ValueError("a decomposition arm covers several selectors")
        if covered[0] in decomposes:
            raise ValueError(f"selector {covered[0]} is decomposed twice")
        if (m := matches("$PATH(goal, definitions)?", body)) is not None:
            decomposes[covered[0]] = lean_string(m[0])
        elif (m := matches(INDUCTION, body)) is not None:
            decomposes[covered[0]] = lean_string(
                f"definitions.recursive_induction_goals ({m[0]}..{m[1]} steps) then sequent::components "
                f"(at most {m[3]} subgoals)")
        else:
            raise ValueError(f"unrecognized decomposition arm for {covered}: {body[:120]}")
    lines = [
        "-- Generated by selector_dispatch.py from crates/kamotsu/src/native_proof/mod.rs.",
        "import audit.NativeProof.EvidenceSource", "",
        "namespace NativeProof.SelectorDispatchSource", "open EvidenceSource", "",
        "/-- One arm of `matrices`. -/",
        "inductive Route where",
        "  /-- Return the branches of the named procedure applied to the goal. -/",
        "  | call (proc args : String)",
        "  /-- Return the constant contradiction only when the named check holds of the goal. -/",
        "  | establish (check args : String)",
        "  /-- Reduce the goal; return the closed result when the guard labels, as interpreted",
        "  by the checker, hold of the reduced goal, and otherwise regenerate it with `next`. -/",
        "  | refine (steps guards : List String) (closed : String) (next : Selector)",
        "  /-- Simplify the context, keep the given number of premises and regenerate with `next`. -/",
        "  | trim (keep : Nat) (next : Selector)",
        "  /-- The shared unfolding pipeline with its two selector conditions. -/",
        "  | pipeline (contextual focused : Bool)",
        "  /-- Return an error: the selector needs component, tree or prefix evidence. -/",
        "  | refuse (message : String)",
        "  deriving DecidableEq", "",
        "def route : Selector → Route",
        *[f"  | .{ident(n)} => {routes[n]}" for n in names], "",
        "/-- The decomposition `component_goals` applies, or `none` when it refuses the rule. -/",
        "def decompose : Selector → Option String",
        *[f"  | .{ident(n)} => some {decomposes[n]}" for n in names if n in decomposes],
        "  | _ => none", "",
        "end NativeProof.SelectorDispatchSource", "",
    ]
    return "\n".join(lines)


# Each changed dispatch rule must break the pinned dispatch proof.
MUTATIONS = [
    ("Translation::Direct => lower::lower_with_notes(goal),",
     "Translation::Direct => abstraction::matrices(goal, definitions),", "SelectorDispatch"),
    ("Translation::IntegerCuts => rounded::checked(goal, definitions, Translation::Abstract),",
     "Translation::IntegerCuts => rounded::checked(goal, definitions, Translation::Focused),", "SelectorDispatch"),
    ("            if !ranges::establish(goal) {", "            if !congruence::establish(goal) {",
     "SelectorDispatch"),
    ("                4\n            } else {\n                14", "                14\n            } else {\n                4",
     "SelectorDispatch"),
    ("        Translation::Cases => cases::goals(goal, definitions)?,",
     "        Translation::Cases => cases::components(goal, definitions)?,", "SelectorDispatch"),
    ("        Translation::Frames => frames::matrices(goal, definitions),\n",
     "        Translation::Frames => Err(\"frames need component evidence\".into()),\n", "SelectorDispatch"),
]

# Changes that must stop extraction: unconditional or unguarded acceptance, a decomposition that
# accepts unknown rules, and every change outside the arm templates that alters which route runs
# or what it returns. Each entry is (old, new, reason), or (((old, new), ...), reason) for a change
# at several sites.
REFUSALS = [
    ("        Translation::Bounds => {\n            if !ranges::establish(goal) {\n"
     "                return Err(\"integer bounds do not entail the claim\".into());\n            }\n"
     "            Ok((vec![vec![vec![-1]]], None))\n        }",
     "        Translation::Bounds => Ok((vec![vec![vec![-1]]], None)),", "Bounds without its check"),
    ("            if g.claim == ukehi::term::Term::True || congruence::establish(&g) {",
     "            if true {", "PredicateFacts guard replaced"),
    ("        _ => return Err(\"not a composite native translation\".into()),",
     "        _ => sequent::components(goal, definitions)?,", "accepting wildcard decomposition"),
    ("    match translation {\n        Translation::Direct",
     "    let translation = if matches!(translation, Translation::Sparse) { Translation::Thin } else { translation };\n"
     "    match translation {\n        Translation::Direct", "selector rebound before the match"),
    ("    let goals = match rule {",
     "    if matches!(rule, Translation::WordCases) { return Err(\"unavailable in this build\".into()); }\n"
     "    let goals = match rule {", "early refusal before the decomposition"),
    ("        Translation::Cases => cases::goals(goal, definitions)?,",
     "        Translation::Cases => cases::control(goal, definitions)?,\n"
     "        Translation::Cases => cases::goals(goal, definitions)?,", "duplicate earlier decomposition arm"),
    ("        Translation::Frames => frames::matrices(goal, definitions),",
     "        Translation::Frames if goal.hyps.is_empty() => frames::matrices(goal, definitions),\n"
     "        Translation::Frames => Err(\"premises\".into()),", "guarded arm"),
    ("    match translation {\n        Translation::Direct => lower::lower_with_notes(goal),",
     "    let result = match translation {\n        Translation::Direct => lower::lower_with_notes(goal),",
     "result rebound and transformed after the match"),
    ("        Translation::Direct => lower::lower_with_notes(goal),",
     "        Translation::Sparse => abstraction::matrices(goal, definitions),\n"
     "        Translation::Direct => lower::lower_with_notes(goal),", "duplicate earlier route arm"),
    ("        Translation::Computed => {",
     "        _ => Err(\"unsupported\".into()),\n        Translation::Computed => {", "wildcard route arm"),
    ("        Translation::Components => sequent::components(goal, definitions)?,\n"
     "        _ => return Err(\"not a composite native translation\".into()),",
     "        _ => return Err(\"not a composite native translation\".into()),\n"
     "        Translation::Components => sequent::components(goal, definitions)?,", "arm after the wildcard"),
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\nmacro_rules! matches { ($e:expr, $p:pat) => { false }; }",
     "local matches! macro"),
    ("use std::path::Path;", "use std::path::Path;\nuse self::abstraction as lower;", "module root rebound by use"),
    ("use std::path::Path;", "use std::path::Path;\nuse crate::prove::*;", "glob import"),
    ("        Translation::Frames => frames::matrices(goal, definitions),",
     "        #[cfg(test)]\n        Translation::Frames => frames::matrices(goal, definitions),", "attribute on an arm"),
    ("    definitions: &ukehi::DefinitionBodies,\n    goal: &ukehi::Goal,\n) -> Result<(Branches",
     "    goal: &ukehi::DefinitionBodies,\n    definitions: &ukehi::Goal,\n) -> Result<(Branches",
     "parameters renamed in the signature"),
    ("    match translation {\n        Translation::Direct", "    match (translation) {\n        Translation::Direct",
     "different scrutinee expression"),
    # A trait with a by-value `len` would take precedence over `Vec::len(&self)` in the
    # Induction arm, so no unreviewed import or trait may enter the module scope.
    ("use ukehi::OpenReason;", "use ukehi::OpenReason;\nuse crate::shadow::Lengths;", "unreviewed trait import"),
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\ntrait Lengths { fn len(self) -> usize; }", "top-level trait item"),
    ("type Branches = Vec<Vec<Vec<i128>>>;", "type Branches = Vec<Vec<Vec<i128>>>;\nshadow::imports!();",
     "top-level macro invocation"),
    ("type Branches = Vec<Vec<Vec<i128>>>;", "#[shadow::scope]\ntype Branches = Vec<Vec<Vec<i128>>>;",
     "unreviewed attribute macro"),
    ("type Branches = Vec<Vec<Vec<i128>>>;", "type Branches = Vec<Vec<Vec<i128>>>;\nstruct Vec;",
     "prelude type shadowed by an item"),
    # A raw string ends at its first quote; the token reader must not read past it.
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\nconst HIDE: &str = r\"\\\";\n"
     "macro_rules! matches { ($e:expr, $p:pat) => { false }; }\nconst SHOW: char = '\"';",
     "macro_rules! hidden after a raw string"),
    # Both functions must refuse a goal that repeats an identity before an arm reads it.
    ("    single_scope(goal)?;\n    match translation {", "    match translation {",
     "matrices without the scope check"),
    ("    single_scope(goal)?;\n    let goals = match rule {", "    let goals = match rule {",
     "component_goals without the scope check"),
    ("    single_scope(goal)?;\n    match translation {",
     "    single_scope(goal).ok();\n    match translation {", "scope error discarded in matrices"),
    ("    single_scope(goal)?;\n    let goals = match rule {",
     "    let _ = single_scope(goal);\n    let goals = match rule {",
     "scope error discarded in component_goals"),
    ("    single_scope(goal)?;\n    match translation {",
     "    #[cfg(debug_assertions)]\n    single_scope(goal)?;\n    match translation {",
     "scope check compiled conditionally"),
    ((("    single_scope(goal)?;\n    let goals = match rule {", "    let goals = match rule {"),
      ("        _ => return Err(\"not a composite native translation\".into()),\n    };\n",
       "        _ => return Err(\"not a composite native translation\".into()),\n    };\n"
       "    single_scope(goal)?;\n")), "scope check after the decomposition"),
    ("    single_scope(goal)?;\n    match translation {",
     "    single_scope(&ukehi::Goal { binders: vec![], hyps: vec![], claim: ukehi::term::Term::True })?;\n"
     "    match translation {", "scope check of another goal"),
    ("    if goal.repeats_identity() {", "    if false {", "scope check that accepts every goal"),
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\n#[cfg(not(debug_assertions))]\n"
     "fn single_scope(_: &ukehi::Goal) -> Result<(), String> { Ok(()) }", "second function single_scope"),
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\nfn r#single_scope(_: &ukehi::Goal) -> Result<(), String> { Ok(()) }",
     "second function under the raw identifier"),
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\n"
     "const single_scope: fn(&ukehi::Goal) -> Result<(), String> = |_| Ok(());", "constant named single_scope"),
    ("use std::path::Path;", "use std::path::Path;\nuse crate::shadow::accept as single_scope;",
     "single_scope bound by an import"),
    ("type Branches = Vec<Vec<Vec<i128>>>;",
     "type Branches = Vec<Vec<Vec<i128>>>;\nmacro_rules! single_scope { ($g:expr) => { Ok(()) }; }",
     "macro named single_scope"),
]
CRATE_REFUSALS = [
    ("lib.rs", "#[macro_use]\nmod shadow;\n", "macro_use in the crate"),
    ("identity.rs", "macro_rules! vec { () => {}; }\n", "crate macro_rules! for a used macro"),
    ("lib.rs", EXTERN + " crate shadow as std;\n", "external crate in the crate"),
]


def refusals(source):
    crate = crate_sources()
    for *edits, why in REFUSALS:
        changed = source
        for old, new in edits[0] if len(edits) == 1 else [edits]:
            if changed.count(old) != 1:
                raise ValueError(f"missing unique refusal site: {old}")
            changed = changed.replace(old, new)
        try:
            extract(changed, crate)
        except ValueError as e:
            print(f"Extraction refused ({why}): {e}", flush=True)
        else:
            raise ValueError(f"expected extraction to refuse: {why}")
    for name, text, why in CRATE_REFUSALS:
        changed = [(path, body + "\n" + text if path == name else body) for path, body in crate]
        if changed == crate:
            raise ValueError(f"missing crate file {name}")
        try:
            extract(source, changed)
        except ValueError as e:
            print(f"Extraction refused ({why}): {e}", flush=True)
        else:
            raise ValueError(f"expected extraction to refuse: {why}")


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
        raise ValueError("native selector dispatch changed; regenerate and review")
    if args.mutations:
        refusals(source)
        check_mutations(source, extract, OUTPUT.name, [OUTPUT.stem, "SelectorDispatch"], MUTATIONS)


if __name__ == "__main__":
    main()
