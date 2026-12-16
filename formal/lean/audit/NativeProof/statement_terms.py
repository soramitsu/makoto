"""Lift Ukehi's complete term printer, statement by statement, into an executable Lean model.

The generated module mirrors the Rust syntax types, the printer state, binder choice,
scope operations, the operand classifiers and every arm and loop of `Printer::term`. Inside
the arms, each recognized Rust statement is translated to operations on the modeled printer
state, and each loop to structural list recursion; the helpers (`new`, `choose`, `open`,
`close`, `lookup`, `atomic`) must match fixed templates whose literals and increments are
read. The translation recognizes a closed vocabulary and refuses every other statement it
reads, so a changed or added printer rule inside the extracted blocks either changes the
generated model or stops extraction. Each extracted block starts at a unique header line that ends with its
opening brace and must be brace-balanced up to the brace at the header's indentation; lines
are searched outside comments and literals, as `rust_lexical.lex` reads them. A
lexical screen (`screen`, `rust_lexical.py`) checks the names those blocks rely on: term.rs
has exactly the reviewed imports and no trait, macro definition, top-level macro invocation,
item named like a prelude or primitive name, conditional compilation other than its test
module, or attribute inside `impl Printer` and `impl Term`; no ukehi file defines a macro
term.rs uses, imports macros or declares an external crate. The meaning of the std, num_bigint
and macro names themselves is assumed and modeled by the reviewed Lean definitions.
"""
import argparse
import json
from pathlib import Path
import re

from rust_lexical import EXTERN, closing, code_only, crate_files, crate_screen, module_screen, tokens, top_level
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/ukehi/src/term.rs"
CRATE = HERE.parents[3] / "crates/ukehi/src"
# The reviewed top-level imports of term.rs. Neither brings a trait into scope.
IMPORTS = ["use num_bigint::BigInt;", "use std::sync::atomic::{AtomicU64, Ordering};"]
# Prelude, primitive and imported names the recognized statements rely on.
PROTECTED = {"String", "Vec", "Option", "Result", "Ok", "Err", "Some", "None", "Box", "Default", "Clone",
             "Iterator", "IntoIterator", "ToString", "PartialEq", "BigInt", "usize", "u32", "u64", "str",
             "bool", "char"}
OUTPUT = HERE / "StatementTermSource.lean"
STRING = r'"(?:[^"\\]|\\.)*"'
CHAR = r"'(?:[^'\\])'"
IDENT = r"[a-z_][a-z0-9_]*"

# Rust field types and their Lean models. A u32 counter is modeled as Nat; see the report.
TYPES = {
    "Bid": "Nat", "String": "String", "&'static str": "String", "BigInt": "Int",
    "Carrier": "Ty", "Box<Term>": "Term", "Vec<Term>": "List Term", "Bv": "Bv",
    "Op": "Operator", "Option<Bv>": "Option Bv", "Vec<(Pat, Term)>": "List (Pat × Term)",
    "Vec<(String, Term)>": "List (String × Term)", "Spelling": "Spelling",
    "Vec<(Bid, String)>": "List (Nat × String)", "u32": "Nat",
}


def lean_string(text):
    return json.dumps(text, ensure_ascii=False)


def rust_string(literal):
    if "\\u" in literal or "\\x" in literal:
        raise ValueError(f"unsupported Rust escape in {literal}")
    return json.loads(literal)


def camel(name):
    head, *rest = name.split("_")
    return head + "".join(part.capitalize() for part in rest)


def block(source, header):
    """Return the body following a unique header line that ends with its opening brace, up to
    the brace at its indentation. Lines are searched in code only (`code_only`), so a header or
    brace inside a comment or literal does not count. The body must be brace-balanced, so that
    brace is the one closing the header's block."""
    code = code_only(source)
    found = list(re.finditer(r"^([ \t]*)" + header + r"\{\n", code, re.M))
    if len(found) != 1:
        raise ValueError(f"expected exactly one Rust definition matching {header!r}")
    start = found[0]
    end = re.search(r"^" + start[1] + r"\}$", code[start.end():], re.M)
    if end is None:
        raise ValueError(f"unterminated Rust definition {header!r}")
    body = source[start.end():start.end() + end.start()]
    depth = 0
    for t in tokens(body):
        depth += (t == "{") - (t == "}")
        if depth < 0:
            break
    if depth:
        raise ValueError(f"the block of {header!r} does not end at the brace at its indentation")
    return body


def screen(source, crate):
    """The names the printer uses resolve as reviewed. term.rs passes `module_screen`; its
    only conditional compilation is `#[cfg(test)] mod tests`; the `impl Printer` and
    `impl Term` blocks are unique, top-level and carry no attribute on any method; and no
    ukehi file defines a macro term.rs uses, imports macros or declares an external crate."""
    module_screen("ukehi/src/term.rs", source, IMPORTS, PROTECTED, {"derive", "cfg"})
    toks = tokens(source)
    top = top_level(toks)
    for k in top:
        if toks[k:k + 3] == ["#", "[", "cfg"] and toks[k + 3:k + 9] != ["(", "test", ")", "]", "mod", "tests"]:
            raise ValueError("term.rs compiles an item conditionally")
    for name in ("Printer", "Term"):
        found = [k for k in top if toks[k:k + 3] == ["impl", name, "{"]]
        if len(found) != 1:
            raise ValueError(f"expected one top-level impl {name} block")
        if "#" in toks[found[0]:closing(toks, found[0] + 2)]:
            raise ValueError(f"an attribute in impl {name} changes a method")
    macros = {toks[k - 1] for k in range(1, len(toks) - 1)
              if toks[k] == "!" and re.fullmatch(r"[a-z_]\w*", toks[k - 1]) and toks[k + 1] in ("(", "[", "{")}
    crate_screen(crate, macros)


def split_types(text):
    parts, depth, current = [], 0, ""
    for ch in text:
        if ch in "<(":
            depth += 1
        elif ch in ">)":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(current.strip())
            current = ""
        else:
            current += ch
    if current.strip():
        parts.append(current.strip())
    return parts


def lean_type(rust):
    if rust not in TYPES:
        raise ValueError(f"unmodeled Rust field type {rust!r}")
    return TYPES[rust]


def enum(source, name):
    variants = []
    for line in block(source, rf"pub enum {name} ").splitlines():
        line = line.strip()
        if not line or line.startswith("//"):
            continue
        tuple_form = re.fullmatch(r"(\w+)\((.*)\),", line)
        record = re.fullmatch(r"(\w+) \{ (.*) \},", line)
        unit = re.fullmatch(r"(\w+),", line)
        if tuple_form:
            fields = [(None, lean_type(t)) for t in split_types(tuple_form[2])]
            variants.append((tuple_form[1], fields))
        elif record:
            fields = []
            for item in split_types(record[2]):
                field = re.fullmatch(r"(\w+): (.+)", item)
                if not field:
                    raise ValueError(f"unrecognized {name} field {item!r}")
                fields.append((field[1], lean_type(field[2])))
            variants.append((record[1], fields))
        elif unit:
            variants.append((unit[1], []))
        else:
            raise ValueError(f"unrecognized {name} variant {line!r}")
    return variants


def struct(source, name):
    fields = []
    for line in block(source, rf"pub struct {name} ").splitlines():
        line = line.strip()
        if not line or line.startswith("//"):
            continue
        field = re.fullmatch(r"(?:pub )?(\w+): (.+),", line)
        if not field:
            raise ValueError(f"unrecognized {name} field {line!r}")
        fields.append((field[1], field[2]))
    return fields


def inductive(name, variants):
    lines = [f"inductive {name} where"]
    for variant, fields in variants:
        if fields and fields[0][0] is not None:
            args = "".join(f" ({f} : {t})" for f, t in fields)
            lines.append(f"  | {variant}{args} : {name}")
        else:
            lines.append(f"  | {variant} : " + "".join(t + " → " for _, t in fields) + name)
    return lines


def classifier(source, method, variants):
    """Translate `Term::is_atomic` or `Term::is_name_like`."""
    body = block(block(source, r"impl Term "), rf"fn {method}\(&self\) -> bool ")
    body = re.sub(r"//[^\n]*", "", body)
    match = re.fullmatch(r"\s*match self \{(.*)\}\s*", body, re.S)
    if not match:
        raise ValueError(f"unknown {method} control flow")
    arms = re.findall(r"([^=]*?)=>\s*([^,]+),", match[1], re.S)
    if re.sub(r"\s+", "", "".join(a + "=>" + b + "," for a, b in arms)) != re.sub(r"\s+", "", match[1]):
        raise ValueError(f"unconsumed {method} arm")
    names = {v for v, _ in variants}
    rows, seen = [], set()
    for left, right in arms:
        patterns = []
        for item in left.strip().split("|"):
            item = item.strip()
            if item == "_":
                patterns.append("_")
                continue
            variant = re.fullmatch(r"Term::(\w+)(\((.*)\)| \{ \.\. \})?", item)
            if not variant or variant[1] not in names or variant[1] in seen:
                raise ValueError(f"invalid {method} pattern {item!r}")
            seen.add(variant[1])
            binds = [] if variant[3] is None else [b.strip() for b in variant[3].split(",")]
            if binds == [".."] or variant[2] == " { .. }":
                patterns.append(f".{variant[1]} ..")
            elif not binds:
                patterns.append(f".{variant[1]}")
            else:
                patterns.append(f".{variant[1]} " + " ".join(b if b != "_" else "_" for b in binds))
        expression = {
            "true": "true", "false": "false", "c.is_atomic()": "StatementCarrierSource.atomic c",
            "args.is_empty() && h.is_atomic()": "args.isEmpty && isAtomic h",
            "e.is_name_like()": "isNameLike e",
        }.get(right.strip())
        if expression is None:
            raise ValueError(f"unrecognized {method} expression {right.strip()!r}")
        rows.append("  | " + " | ".join(patterns) + " => " + expression)
    return rows


class Translator:
    """Translate the statements of `Printer::term` into Lean `do` items."""

    def __init__(self, variants, atomic_delims):
        self.variants = dict(variants)
        self.left, self.right = atomic_delims
        self.loops = []

    def atomic(self, v):
        """`self.atomic(v)` with the body of `Printer::atomic` substituted, as one term."""
        return (f"(if isAtomic {v} then term {v} else push {lean_string(self.left)} *> term {v} *> "
                f"push {lean_string(self.right)})")

    def branch(self, lines, env, arm):
        """A conditional branch as one term; only unit statements may occur in it."""
        stmts = self.statements(lines, env, arm)
        if not stmts or any(s.startswith(("let ", "if ")) or "\n" in s for s in stmts):
            raise ValueError("unsupported statement in a conditional branch")
        return "(" + " *> ".join(stmts) + ")"

    def write(self, expr, env):
        """The Lean string written by a `push`/`push_str` argument."""
        if re.fullmatch(STRING, expr):
            return lean_string(rust_string(expr))
        if re.fullmatch(CHAR, expr):
            return lean_string(expr[1:-1])
        if re.fullmatch(IDENT, expr) and env.get(expr) in ("String", "&'static str"):
            return expr
        if (m := re.fullmatch(r"&(" + IDENT + r")", expr)) and env.get(m[1]) == "String":
            return m[1]
        if (m := re.fullmatch(r"(" + IDENT + r")\.symbol\(\)", expr)) and env.get(m[1]) == "Op":
            return f"(operator {m[1]})"
        if m := re.fullmatch(r"&format!\((" + STRING + r")\)", expr):
            parts = []
            for i, piece in enumerate(re.split(r"\{(\w+)\}", rust_string(m[1]))):
                if i % 2:
                    kind = env.get(piece)
                    if kind == "String":
                        parts.append(piece)
                    elif kind == "BigInt":
                        parts.append(f"toString {piece}")
                    else:
                        raise ValueError(f"unmodeled interpolation {piece!r}")
                elif piece:
                    if "{" in piece or "}" in piece:
                        raise ValueError(f"unrecognized format string {m[1]}")
                    parts.append(lean_string(piece))
            return "(" + " ++ ".join(parts) + ")"
        if m := re.fullmatch(r"if matches!\(t, Term::(\w+)\(\.\.\)\) \{ (" + STRING + r") \} else \{ (" +
                             STRING + r") \}", expr):
            if m[1] not in self.variants:
                raise ValueError(f"unknown variant {m[1]}")
            return (f"(if (match t with | .{m[1]} .. => true | _ => false) then "
                    f"{lean_string(rust_string(m[2]))} else {lean_string(rust_string(m[3]))})")
        raise ValueError(f"unrecognized Rust write {expr!r}")

    def simple(self, line, env):
        """One Rust statement without a nested block, or None if it opens a block."""
        if line == "let name = crate::names::spec_spelling(name);":
            if env.get("name") != "String":
                raise ValueError("unexpected specification function name type")
            return ["let name := StatementOperandTextSource.specSpelling name"]
        if m := re.fullmatch(r"self\.out\.push(?:_str)?\((.*)\);", line):
            return [f"push {self.write(m[1], env)}"]
        if m := re.fullmatch(r"self\.term\((" + IDENT + r")\)\?;", line):
            self.term_value(m[1], env)
            return [f"term {m[1]}"]
        if m := re.fullmatch(r"self\.atomic\((" + IDENT + r")\)\?;", line):
            self.term_value(m[1], env)
            return [self.atomic(m[1])]
        if m := re.fullmatch(r"self\.(carrier|carrier_atomic)\((" + IDENT + r")\);", line):
            if env.get(m[2]) != "Carrier":
                raise ValueError(f"carrier of non-carrier {m[2]}")
            return [("carrier " if m[1] == "carrier" else "carrierAtomic ") + m[2]]
        if m := re.fullmatch(r"let (" + IDENT + r") = self\.lookup\(\*(" + IDENT + r")\)\?\.to_string\(\);", line):
            if env.get(m[2]) != "Bid":
                raise ValueError("lookup of a non-identity")
            env[m[1]] = "String"
            return [f"let {m[1]} ← lookup {m[2]}"]
        if m := re.fullmatch(r"let (" + IDENT + r") = self\.(open|choose)\((" + IDENT + r")\);", line):
            if env.get(m[3]) != "Bv":
                raise ValueError("binder operation on a non-binder")
            env[m[1]] = "String"
            return [f"let {m[1]} ← " + ("openB " if m[2] == "open" else "choose ") + m[3]]
        if m := re.fullmatch(r"self\.scope\.push\(\((" + IDENT + r")\.id, (" + IDENT + r")(?:\.clone\(\))?\)\);", line):
            if env.get(m[1]) != "Bv" or env.get(m[2]) != "String":
                raise ValueError("unrecognized scope entry")
            return [f"scopePush {m[1]}.id {m[2]}"]
        if m := re.fullmatch(r"let r = self\.(term|atomic)\((" + IDENT + r")\);", line):
            self.term_value(m[2], env)
            call = f"(term {m[2]})" if m[1] == "term" else self.atomic(m[2])
            return [f"let r ← capture {call}"]
        if m := re.fullmatch(r"self\.close\(([0-9]+|" + IDENT + r")\);", line):
            if not m[1].isdigit() and env.get(m[1]) != "usize":
                raise ValueError("close of a non-count")
            return [f"close {m[1]}"]
        if line == "r?;":
            return ["propagate r"]
        return None

    def term_value(self, v, env):
        if env.get(v) not in ("Box<Term>", "Term"):
            raise ValueError(f"term call on non-term {v}")

    def statements(self, lines, env, arm):
        out, i = [], 0
        while i < len(lines):
            line = lines[i].strip()
            i += 1
            if not line or line.startswith("//"):
                continue
            done = self.simple(line, env)
            if done is not None:
                out.extend(done)
                continue
            if not line.endswith("{"):
                raise ValueError(f"unrecognized Rust statement {line!r}")
            body, i, closing = self.nested(lines, i)
            if m := re.fullmatch(r"if (" + IDENT + r")\.is_empty\(\) \{", line):
                if closing != "} else {":
                    raise ValueError("expected else branch")
                other, i, closing = self.nested(lines, i)
                if closing != "}":
                    raise ValueError("unterminated else branch")
                out.append(f"(if {m[1]}.isEmpty then {self.branch(body, dict(env), arm)} "
                           f"else {self.branch(other, dict(env), arm)})")
            elif m := re.fullmatch(r"if (" + IDENT + r") > 0 \{", line):
                if closing != "}" or env.get(m[1]) != "usize":
                    raise ValueError("unrecognized index guard")
                out.append(f"(if {m[1]} > 0 then {self.branch(body, dict(env), arm)} else pure ())")
            elif line.startswith("for "):
                if closing != "}":
                    raise ValueError("unterminated loop")
                out.append(self.loop(line, body, env, arm))
            elif m := re.fullmatch(r"let (" + IDENT + r") = match (" + IDENT + r") \{", line):
                if closing != "};" or env.get(m[2]) != "Pat":
                    raise ValueError("unrecognized pattern match")
                out.append(f"let {m[1]} ← match {m[2]} with")
                out.extend("  " + s for s in self.pattern_arms(body, env, arm))
                env[m[1]] = "usize"
            else:
                raise ValueError(f"unrecognized Rust statement {line!r}")
        captured(out)
        return out

    def nested(self, lines, i):
        """Collect the lines of a block opened on the previous line."""
        start = len(lines[i - 1]) - len(lines[i - 1].lstrip())
        body = []
        while i < len(lines):
            line = lines[i]
            indent = len(line) - len(line.lstrip())
            if line.strip() and indent == start and line.strip().startswith("}"):
                return body, i + 1, line.strip()
            body.append(line)
            i += 1
        raise ValueError("unterminated Rust block")

    def pattern_arms(self, lines, env, arm):
        out, i = [], 0
        while i < len(lines):
            line = lines[i].strip()
            i += 1
            if not line:
                continue
            m = re.fullmatch(r"Pat::(\w+)(?:\((.*)\)| \{ (.*) \})? => \{", line)
            if not m:
                raise ValueError(f"unrecognized pattern arm {line!r}")
            body, i, closing = self.nested(lines, i)
            if closing != "}":
                raise ValueError("unterminated pattern arm")
            local = dict(env)
            if m[1] == "Some" and m[2] == "Some(b)":
                pattern, local["b"] = ".Some (some b)", "Bv"
            elif m[1] == "Some" and m[2] == "None":
                pattern = ".Some none"
            elif m[1] in ("None", "Wild") and m[2] is None and m[3] is None:
                pattern = f".{m[1]}"
            elif m[1] == "Ctor" and m[3] == "module, ty, variant":
                pattern = ".Ctor module ty variant"
                local.update(module="String", ty="String", variant="String")
            else:
                raise ValueError(f"unrecognized pattern {line!r}")
            stmts = [s for s in body if s.strip()]
            result = stmts.pop().strip()
            if not re.fullmatch(r"[0-9]+", result):
                raise ValueError(f"pattern arm must end with a binder count, not {result!r}")
            out.append(f"| {pattern} => do")
            out.extend("  " + s for s in self.statements(stmts, local, arm) + [f"pure {result}"])
        return out

    def loop(self, header, body, env, arm):
        forms = [
            (r"for (" + IDENT + r") in (" + IDENT + r") \{", False),
            (r"for \((" + IDENT + r"), (" + IDENT + r")\) in (" + IDENT + r")\.iter\(\)\.enumerate\(\) \{", True),
            (r"for \((" + IDENT + r"), \((" + IDENT + r"), (" + IDENT + r")\)\) in (" + IDENT +
             r")\.iter\(\)\.enumerate\(\) \{", True),
            (r"for \((" + IDENT + r"), (" + IDENT + r")\) in (" + IDENT + r") \{", False),
        ]
        for index, (form, numbered) in enumerate(forms):
            m = re.fullmatch(form, header)
            if m:
                break
        else:
            raise ValueError(f"unrecognized loop {header!r}")
        groups = list(m.groups())
        source = groups.pop()
        kind = env.get(source)
        local = {}
        counter = groups.pop(0) if numbered else None
        if counter:
            local[counter] = "usize"
        if kind == "Vec<Term>" and len(groups) == 1:
            local[groups[0]] = "Term"
            element = groups[0]
        elif kind == "Vec<(Pat, Term)>" and len(groups) == 2:
            local.update({groups[0]: "Pat", groups[1]: "Term"})
            element = f"({groups[0]}, {groups[1]})"
        elif kind == "Vec<(String, Term)>" and len(groups) == 2:
            local.update({groups[0]: "String", groups[1]: "Term"})
            element = f"({groups[0]}, {groups[1]})"
        else:
            raise ValueError(f"unmodeled loop over {source}")
        name = "for" + arm + ("" if not any(l[0] == "for" + arm for l in self.loops) else str(len(self.loops)))
        stmts = self.statements(body, local, arm)
        params = f"({counter} : Nat) " if counter else ""
        recur = f"{name} ({counter} + 1) rest" if counter else f"{name} rest"
        list_type = lean_type(kind)
        self.loops.append((name, [
            f"def {name} {params}(xs : {list_type}) : PM Unit := match xs with",
            "  | [] => pure ()",
            f"  | {element} :: rest => do",
            *["    " + s for s in stmts], f"    {recur}", "termination_by structural xs"]))
        return f"{name} 0 {source}" if counter else f"{name} {source}"


def captured(stmts):
    """`capture` is sound only as `let r = call; self.close(n); r?;`: the binders are closed
    and the kept error is returned before anything else runs. Refuse any other use."""
    for j, s in enumerate(stmts):
        if s.startswith("let r ← capture "):
            if j + 2 >= len(stmts) or not stmts[j + 1].startswith("close ") or stmts[j + 2] != "propagate r":
                raise ValueError("a captured printer error is not returned right after closing its binders")
        elif s == "propagate r" and (j < 2 or not stmts[j - 2].startswith("let r ← capture ")):
            raise ValueError("a printer error is returned without its capture and close")


def printer_term(source, variants, atomic_delims):
    body = block(source, r"pub fn term\(&mut self, t: &Term\) -> Result<\(\), PrintError> ")
    lines = body.splitlines()
    if lines[0].strip() != "match t {" or [l.strip() for l in lines[-2:]] != ["}", "Ok(())"]:
        raise ValueError("expected `match t { ... } Ok(())` in Printer::term")
    arms_source = lines[1:-2]
    translator = Translator(variants, atomic_delims)
    fields = {v: f for v, f in variants}
    rust_fields = {}
    for variant, raw in RUST_FIELDS:
        rust_fields[variant] = raw
    out, i, covered = [], 0, []
    while i < len(arms_source):
        line = arms_source[i].strip()
        i += 1
        if not line:
            continue
        m = re.fullmatch(r"(.*?) => (.*)", line)
        if not m:
            raise ValueError(f"unrecognized term arm {line!r}")
        alternatives, env, names = [], None, None
        for item in m[1].split(" | "):
            pm = re.fullmatch(r"Term::(\w+)(?:\(([^)]*)\)| \{ ([^}]*) \})?", item.strip())
            if not pm or pm[1] not in fields:
                raise ValueError(f"unrecognized term pattern {item!r}")
            variant = pm[1]
            declared = rust_fields[variant]
            local = {}
            if pm[2] is not None:
                binds = [b.strip() for b in pm[2].split(",")]
                if len(binds) != len(declared) or any(f is not None for f, _ in declared):
                    raise ValueError(f"arity mismatch in {item}")
                for b, (_, t) in zip(binds, declared):
                    if not re.fullmatch(IDENT, b):
                        raise ValueError(f"unrecognized binder {b}")
                    local[b] = t
                order = binds
            elif pm[3] is not None:
                binds = [b.strip() for b in pm[3].split(",")]
                if sorted(binds) != sorted(f for f, _ in declared):
                    raise ValueError(f"incomplete record pattern {item}")
                local = {f: t for f, t in declared}
                order = [f for f, _ in declared]
            else:
                if declared:
                    raise ValueError(f"missing bindings in {item}")
                order = []
            if names is not None and (order != names or local != env):
                raise ValueError("alternatives bind different variables")
            names, env = order, local
            covered.append(variant)
            alternatives.append(f".{variant}" + "".join(" " + b for b in order))
        rest = m[2]
        if rest == "{":
            body_lines, i, closing = translator.nested(arms_source, i)
            if closing != "}":
                raise ValueError("unterminated term arm")
        elif rest.endswith(","):
            body_lines = [rest[:-1] + ";"]
        else:
            raise ValueError(f"unrecognized arm body {rest!r}")
        stmts = translator.statements(body_lines, dict(env), alternatives[0].split()[0][1:])
        if not stmts:
            raise ValueError("empty term arm")
        out.append("  | " + " | ".join(alternatives) + " => do")
        out.extend("    " + s for s in stmts)
    if sorted(covered) != sorted(fields) or len(covered) != len(set(covered)):
        raise ValueError("Printer::term does not cover each Term variant exactly once")
    return out, translator.loops


RUST_FIELDS = []


def rust_variants(source, name):
    """Variants with their Rust field types, for the binding environment."""
    raw = []
    for line in block(source, rf"pub enum {name} ").splitlines():
        line = line.strip()
        if not line or line.startswith("//"):
            continue
        if m := re.fullmatch(r"(\w+)\((.*)\),", line):
            raw.append((m[1], [(None, t) for t in split_types(m[2])]))
        elif m := re.fullmatch(r"(\w+) \{ (.*) \},", line):
            raw.append((m[1], [tuple(item.split(": ", 1)) for item in split_types(m[2])]))
        elif m := re.fullmatch(r"(\w+),", line):
            raw.append((m[1], []))
    return raw


def extract(source, crate=None):
    screen(source, crate_files(CRATE) if crate is None else crate)
    RUST_FIELDS.clear()
    RUST_FIELDS.extend(rust_variants(source, "Term"))
    spelling = enum(source, "Spelling")
    pat = enum(source, "Pat")
    term = enum(source, "Term")
    if [f for f, _ in struct(source, "Bv")] != ["id", "spelling"]:
        raise ValueError("unrecognized binder structure")
    bv = [(f, lean_type(t)) for f, t in struct(source, "Bv")]
    printer = struct(source, "Printer")
    if [f for f, _ in printer] != ["out", "scope", "next_z", "next_witness", "next_let"]:
        raise ValueError("unrecognized printer state")
    printer_fields = [(camel(f), lean_type(t)) for f, t in printer]
    impl = block(source, r"impl Printer ")
    new = re.fullmatch(r"\s*Printer \{ out: String::new\(\), scope: Vec::new\(\), next_z: ([0-9]+), "
                       r"next_witness: ([0-9]+), next_let: ([0-9]+) \}\s*",
                       block(impl, r"pub fn new\(\) -> Printer "))
    if not new:
        raise ValueError("unrecognized Printer::new")
    compact = lambda text: " ".join(text.split())
    choose = compact(block(impl, r"fn choose\(&mut self, b: &Bv\) -> String "))
    cm = re.fullmatch(
        r"let wanted = match &b\.spelling \{ Spelling::Fixed\(s\) => s\.clone\(\), "
        r"Spelling::Witness => \{ let n = self\.next_witness; self\.next_witness \+= ([0-9]+); "
        r"format!\(\"(\w*)\{n\}\"\) \} Spelling::MatchLet => \{ let n = self\.next_let; "
        r"self\.next_let \+= ([0-9]+); format!\(\"(\w*)\{n\}\"\) \} \}; let mut name = wanted; "
        r"while self\.scope\.iter\(\)\.any\(\|\(_, active\)\| \*active == name\) \{ "
        r"name = format!\(\"(\w*)\{\}\", self\.next_z\); self\.next_z \+= ([0-9]+); \} name", choose)
    if not cm:
        raise ValueError("unrecognized binder choice")
    opened = compact(block(impl, r"pub fn open\(&mut self, b: &Bv\) -> String "))
    if opened != "let name = self.choose(b); self.scope.push((b.id, name.clone())); name":
        raise ValueError("unrecognized binder opening")
    close = compact(block(impl, r"pub fn close\(&mut self, n: usize\) "))
    if close != "let keep = self.scope.len().saturating_sub(n); self.scope.truncate(keep);":
        raise ValueError("unrecognized binder closing")
    lookup = re.sub(STRING + r"|(\s+)", lambda m: "" if m[1] else m[0],
                    block(impl, r"fn lookup\(&self, id: Bid\) -> Result<&str, PrintError> "))
    lm = re.fullmatch(r'self\.scope\.iter\(\)(\.rev\(\))?\.find\(\|\(b,_\)\|\*b==id\)\.map\(\|\(_,n\)\|'
                      r'n\.as_str\(\)\)\.ok_or_else\(\|\|PrintError\(format!\("([^"{}]*)\{id\}"\)\)\)', lookup)
    if not lm:
        raise ValueError("unrecognized binder lookup")
    atomic = block(impl, r"pub fn atomic\(&mut self, t: &Term\) -> Result<\(\), PrintError> ")
    am = re.fullmatch(r"\s*if t\.is_atomic\(\) \{\s*self\.term\(t\)\s*\} else \{\s*self\.out\.push\('(.)'\);\s*"
                      r"self\.term\(t\)\?;\s*self\.out\.push\('(.)'\);\s*Ok\(\(\)\)\s*\}\s*", atomic)
    if not am:
        raise ValueError("unrecognized atomic operand wrapper")
    name_like = classifier(source, "is_name_like", term)
    is_atomic = classifier(source, "is_atomic", term)
    arms, loops = printer_term(source, term, (am[1], am[2]))
    scope = "p.scope.reverse" if lm[1] else "p.scope"
    lines = [
        "-- Generated by statement_terms.py from crates/ukehi/src/term.rs.",
        "import audit.NativeProof.StatementCarrierSource",
        "import audit.NativeProof.StatementOperandTextSource", "",
        "namespace NativeProof.StatementTermSource", "open StatementCarrierSource", "",
        *inductive("Spelling", spelling), "",
        "structure Bv where", *[f"  {f} : {t}" for f, t in bv], "",
        *inductive("Pat", pat), "", *inductive("Term", term), "",
        "/-- The Rust printer state. The three `u32` counters are modeled as natural numbers. -/",
        "structure Printer where", *[f"  {f} : {t}" for f, t in printer_fields], "",
        "def Printer.new : Printer :=",
        f"  {{ out := \"\", scope := [], nextZ := {new[1]}, nextWitness := {new[2]}, nextLet := {new[3]} }}", "",
        "/-- A printer computation. A failed call returns its `PrintError` message. -/",
        "abbrev PM := StateT Printer (Except String)", "",
        "/-- `String::push_str` and `String::push` on the output buffer. -/",
        "def push (s : String) : PM Unit := modify fun p => { p with out := p.out ++ s }", "",
        "/-- `Vec::push` on the scope adds the innermost binder at the end. -/",
        "def scopePush (id : Nat) (n : String) : PM Unit :=",
        "  modify fun p => { p with scope := p.scope ++ [(id, n)] }", "",
        "/-- `let r = call;` keeps the result. The state after a failed call is never observed,",
        "because every such `r` is returned by `r?` after closing its binders. -/",
        "def capture (x : PM Unit) : PM (Except String Unit) := fun p =>",
        "  match x p with", "  | .ok (u, q) => .ok (.ok u, q)", "  | .error e => .ok (.error e, p)", "",
        "/-- `r?` returns a kept error. -/",
        "def propagate (r : Except String Unit) : PM Unit := liftM r", "",
        "/-- `self.carrier(c)` and `self.carrier_atomic(c)`, as extracted by statement_carriers.py. -/",
        "def carrier (c : Ty) : PM Unit := push (render c)",
        "def carrierAtomic (c : Ty) : PM Unit := push (wrap c (render c))", "",
        "/-- The `while` loop of `Printer::choose`, run for at most `bound` iterations. With the",
        "bound `scope.len() + 2` used below it always exits; see `StatementTerms.search_total`. -/",
        "def search (scope : List (Nat × String)) : Nat → String → Nat → Option (String × Nat)",
        "  | 0, _, _ => none",
        "  | bound + 1, name, z =>",
        "    if scope.any (fun entry => entry.2 == name) then",
        f"      search scope bound ({lean_string(cm[5])} ++ toString z) (z + {cm[6]})",
        "    else some (name, z)", "",
        "def choose (b : Bv) : PM String := do",
        "  let wanted ← match b.spelling with", "    | .Fixed s => pure s",
        "    | .Witness => do", "      let n := (← get).nextWitness",
        f"      modify fun p => {{ p with nextWitness := p.nextWitness + {cm[1]} }}",
        f"      pure ({lean_string(cm[2])} ++ toString n)",
        "    | .MatchLet => do", "      let n := (← get).nextLet",
        f"      modify fun p => {{ p with nextLet := p.nextLet + {cm[3]} }}",
        f"      pure ({lean_string(cm[4])} ++ toString n)",
        "  let p ← get", "  match search p.scope (p.scope.length + 2) wanted p.nextZ with",
        "  | some (name, z) => do", "    set { p with nextZ := z }", "    pure name",
        "  | none => throw \"binder search bound\"", "",
        "def openB (b : Bv) : PM String := do", "  let name ← choose b", "  scopePush b.id name", "  pure name", "",
        "def close (n : Nat) : PM Unit :=",
        "  modify fun p => { p with scope := p.scope.take (p.scope.length - n) }", "",
        "def lookup (id : Nat) : PM String := do", "  let p ← get",
        f"  match ({scope}.find? (fun entry => entry.1 == id)).map Prod.snd with",
        "  | some n => pure n", f"  | none => throw ({lean_string(lm[2])} ++ toString id)", "",
        "def isNameLike : Term → Bool", *name_like, "",
        "def isAtomic : Term → Bool", *is_atomic, "",
        "mutual", "def term (t : Term) : PM Unit := match t with", *arms, "termination_by structural t",
    ]
    for _, loop in loops:
        lines.extend(loop)
    lines += ["end", "",
              "/-- `Printer::atomic`; the arms above use this body in place of each call. -/",
              "def printAtomic (t : Term) : PM Unit :=",
              f"  if isAtomic t then term t else push {lean_string(am[1])} *> term t *> push {lean_string(am[2])}",
              "", "end NativeProof.StatementTermSource", ""]
    return "\n".join(lines)


# Each changed printer rule must break the named correspondence proof.
MUTATIONS = [
    ("let name = crate::names::spec_spelling(name);", "// use the raw name", "StatementTermGoal"),
    ('name = format!("z{}", self.next_z);', 'name = format!("y{}", self.next_z);', "StatementTerms"),
    ("self.next_witness += 1;", "self.next_witness += 2;", "StatementTerms"),
    (".rev()\n            .find(|(b, _)| *b == id)", ".find(|(b, _)| *b == id)", "StatementTerms"),
    ('{ "∀ " } else { "∃ " }', '{ "∃ " } else { "∀ " }', "StatementTerms"),
    ('self.out.push_str("; ");', 'self.out.push_str(";");', "StatementTerms"),
    ("let r = self.atomic(b);", "let r = self.term(b);", "StatementTerms"),
    ("self.out.push_str(&n);\n                            1\n", "self.out.push_str(&n);\n                            0\n",
     "StatementTerms"),
    ("for a in args {\n                    self.out.push(' ');\n                    self.atomic(a)?;",
     "for a in args {\n                    self.out.push(' ');\n                    self.term(a)?;", "StatementTerms"),
    ('self.out.push_str("{}");', 'self.out.push_str("{ }");', "StatementTermGoal"),
    ("self.term(x)?;", "self.atomic(x)?;", "StatementTermGoal"),
]

# Each changed printer source must stop extraction: a kept printer error discarded or
# reordered, an unknown statement, the reviewer's four printer edits, and edits to the names
# and blocks the statements rely on.
# The reviewed `Printer::atomic`, for the commented-copy control below.
ATOMIC = """    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {
        if t.is_atomic() {
            self.term(t)
        } else {
            self.out.push('(');
            self.term(t)?;
            self.out.push(')');
            Ok(())
        }
    }
"""
REFUSALS = [
    ("kept error discarded", [("self.close(1);\n                r?;\n            }\n            Term::Let",
                               "self.close(1);\n            }\n            Term::Let")]),
    ("kept error returned before closing", [
        ("let r = self.atomic(a);\n                self.close(1);\n                r?;",
         "let r = self.atomic(a);\n                r?;\n                self.close(1);")]),
    ("unmodeled counter assignment", [("self.out.push_str(f);\n            }\n            Term::StructLit",
                                       "self.out.push_str(f);\n                self.next_z = 0;\n            }\n"
                                       "            Term::StructLit")]),
    ("module-level matches! macro before impl Printer (reviewer)", [
        ("\nimpl Printer {\n",
         "\nmacro_rules! matches {\n    ($value:expr, Term::Forall(..)) => { false };\n"
         "    ($($rest:tt)*) => { ::std::matches!($($rest)*) };\n}\n\nimpl Printer {\n")]),
    ("early return in a block opened on the signature line (reviewer)", [
        ("pub fn term(&mut self, t: &Term) -> Result<(), PrintError> {\n",
         "pub fn term(&mut self, t: &Term) -> Result<(), PrintError> { if let Term::True = t { "
         "Err(PrintError(\"True refused\".into())) } else {\n"),
        ("            }\n        }\n        Ok(())\n    }\n}\n", "            }\n        }\n        Ok(())\n    }\n    }\n}\n")]),
    ("early return on an ordinary body line (reviewer)", [
        ("pub fn term(&mut self, t: &Term) -> Result<(), PrintError> {\n",
         "pub fn term(&mut self, t: &Term) -> Result<(), PrintError> {\n"
         "        if let Term::True = t { return Err(PrintError(\"True refused\".into())); }\n")]),
    ("first argument skipped (reviewer)", [("                for a in args {\n",
                                            "                for a in args.iter().skip(1) {\n")]),
    ("unreviewed import", [("use num_bigint::BigInt;\n", "use num_bigint::BigInt;\nuse crate::render::Pushes;\n")]),
    ("glob import", [("use num_bigint::BigInt;\n", "use num_bigint::BigInt;\nuse crate::render::*;\n")]),
    ("top-level trait with a by-value push_str", [
        ("\nimpl Printer {\n", "\ntrait Pushes { fn push_str(self, s: &str); }\n\nimpl Printer {\n")]),
    ("prelude type shadowed by an item", [("pub type Bid = u64;\n", "pub type Bid = u64;\nstruct String;\n")]),
    ("impl Printer compiled out", [("\nimpl Printer {\n", "\n#[cfg(any())]\nimpl Printer {\n")]),
    ("attribute on a printer method", [
        ("    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {\n",
         "    #[cfg(any())]\n    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {\n")]),
    ("block closed early at the method's indentation", [
        ("    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {\n        if t.is_atomic() {\n",
         "    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {\n        if t.is_atomic() {\n    }\n"
         "    {\n")]),
    ("top-level macro invocation", [("pub type Bid = u64;\n", "pub type Bid = u64;\ncrate::scope!();\n")]),
    # The token reader must see what Rust sees: a raw string ends at its first quote, and a
    # commented-out copy of a method is not the method.
    ("macro_rules! hidden after a raw string", [
        ("pub type Bid = u64;\n", "pub type Bid = u64;\nconst HIDE: &str = r\"\\\";\n"
         "macro_rules! matches { ($($t:tt)*) => { false }; }\nconst SHOW: char = '\"';\n")]),
    ("original method in a comment, changed method on a split header", [
        ("    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {\n        if t.is_atomic() {\n"
         "            self.term(t)\n        } else {\n            self.out.push('(');\n",
         "    /*\n" + ATOMIC + "    */\n    pub fn atomic(&mut self, t: &Term)\n        -> Result<(), PrintError> {\n"
         "        if t.is_atomic() {\n            self.term(t)\n        } else {\n            self.out.push('[');\n")]),
]
CRATE_REFUSALS = [
    ("lib.rs", "#[macro_use]\nmod shadow;\n", "macro_use in the crate"),
    ("render.rs", "macro_rules! format { ($($t:tt)*) => { String::new() }; }\n", "crate macro_rules! for a used macro"),
    ("lib.rs", EXTERN + " crate shadow as std;\n", "external crate in the crate"),
]


def refusals(source):
    crate = crate_files(CRATE)
    for why, edits in REFUSALS:
        changed = source
        for old, new in edits:
            if changed.count(old) != 1:
                raise ValueError(f"missing unique refusal site ({why}): {old!r}")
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
        raise ValueError("Rust term printer changed; regenerate and review")
    if args.mutations:
        refusals(source)
        check_mutations(source, extract, OUTPUT.name,
                        [OUTPUT.stem, "StatementTermSyntax", "StatementTerms", "StatementTermGoal"], MUTATIONS)


if __name__ == "__main__":
    main()
