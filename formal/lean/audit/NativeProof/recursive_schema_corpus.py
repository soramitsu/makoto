"""Read every emitted recursive declaration of a release into the walk model.

The canonical printer parenthesizes every compound operand, so a small parser
recovers the term tree of each emitted body from the released definitions.
Each binder occurrence receives its own identity, as Ukehi's fresh binder
identities do. The generated module decides, for every declaration, that the
modelled walk accepts it with the measure of its printed `termination_by`
clause, and that selected changes of the released text are rejected.
"""

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

TOKEN = re.compile(r"\s*(@dite|@ite|:=|=>|≠|≤|≥|→|↔|∧|∨|¬|∀|∃|[(){}\[\],;:+\-*/%=<>]"
                   r"|\d+|[A-Za-z_][A-Za-z0-9_'.]*)")
BINOPS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod", "=": "eq", "≠": "ne", "<": "lt",
          "≤": "le", ">": "gt", "≥": "ge", "∧": "and", "∨": "or", "→": "imp", "↔": "iff"}
LEAVES = {"True", "False", "true", "false", "()"}
KEYWORDS = {"then", "else", "fun", "let", "if"}

# Changes of the released text that the walk must reject.
BROKEN = [
    ("payload", "groups", "(x0_value / (128 : Int))", "(x0_value / (1 : Int))"),
    ("frame", "word", "let b3_last : Int := x0_count - (1 : Int)", "let b3_last : Int := x0_count + (1 : Int)"),
    ("sha2", "zeroed", "((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (64 : Int)))",
     "((0 : Int) ≤ x0_start) ∧ (x0_end ≤ (64 : Int))"),
    ("literal", "crc", "(Makoto.Seq.subrange x0_data (0 : Int) b0_last)",
     "(Makoto.Seq.subrange x0_data (1 : Int) b0_last)"),
    ("literal", "bits", "((0 : Int) ≤ x0_count)", "(x0_count ≤ (100 : Int))"),
    ("simdutf8", "walk", "MakotoPkg.m_simdutf8.sf_walk x0_data (x0_at + (1 : Int)) x0_end",
     "MakotoPkg.m_simdutf8.sf_walk x0_data (x0_at + (0 : Int)) x0_end"),
]


def tokens(text):
    out, pos = [], 0
    while pos < len(text):
        if text[pos:].strip() == "":
            break
        match = TOKEN.match(text, pos)
        if not match:
            raise ValueError(f"unexpected text: {text[pos:pos + 40]!r}")
        out.append(match[1])
        pos = match.end()
    return out


class Parser:
    def __init__(self, text, params):
        self.toks = tokens(text)
        self.i = 0
        self.next_id = len(params) + 1
        self.scope = [(name, k + 1) for k, name in enumerate(params)]

    def peek(self, k=0):
        return self.toks[self.i + k] if self.i + k < len(self.toks) else None

    def take(self, expected=None):
        tok = self.peek()
        if tok is None or (expected is not None and tok != expected):
            raise ValueError(f"expected {expected!r}, found {tok!r} at token {self.i}")
        self.i += 1
        return tok

    def bind(self, name):
        ident = self.next_id
        self.next_id += 1
        self.scope.append((name, ident))
        return ident

    def unbind(self, count=1):
        del self.scope[len(self.scope) - count:]

    def lookup(self, name):
        for bound, ident in reversed(self.scope):
            if bound == name:
                return ident
        return None

    def typ(self):
        if self.peek() == "(":
            self.take("(")
            self.typ()
            self.take(")")
        elif self.peek() == "List":
            self.take()
            self.typ()
        else:
            tok = self.take()
            if not re.fullmatch(r"Int|Nat|Prop|Bool|Unit|MakotoPkg\.\w+\.T_\w+", tok):
                raise ValueError(f"unsupported carrier {tok}")

    def expr(self):
        tok = self.peek()
        if tok == "let":
            self.take()
            name = self.take()
            self.take(":")
            self.typ()
            self.take(":=")
            rhs = self.expr()
            self.take(";")
            ident = self.bind(name)
            body = self.expr()
            self.unbind()
            return ("letE", ident, rhs, body)
        if tok == "if":
            self.take()
            if self.peek(1) == ":":
                name = self.take()
                self.take(":")
                guard = self.expr()
                ident = self.bind(name)
                self.take("then")
                yes = self.expr()
                self.take("else")
                no = self.expr()
                self.unbind()
                return ("cond", ident, guard, yes, no)
            guard = self.expr()
            self.take("then")
            yes = self.expr()
            self.take("else")
            no = self.expr()
            return ("cond", None, guard, yes, no)
        if tok in ("∀", "∃"):
            self.take()
            name = self.take()
            self.take(":")
            self.typ()
            self.take(",")
            ident = self.bind(name)
            body = self.expr()
            self.unbind()
            return ("quant", ident, body)
        if tok in ("@dite", "@ite"):
            self.take()
            self.typ()
            guard = self.atom()
            self.take("(")
            self.take("Classical.propDecidable")
            self.take("_")
            self.take(")")
            if tok == "@ite":
                return ("cond", None, guard, self.atom(), self.atom())
            arms, ident = [], None
            for _ in range(2):
                self.take("(")
                self.take("fun")
                name = self.take()
                if ident is None:
                    ident = self.bind(name)
                elif self.scope[-1][0] != name:
                    raise ValueError("dite arms bind different witnesses")
                self.take("=>")
                arms.append(self.expr())
                self.take(")")
            self.unbind()
            return ("cond", ident, guard, arms[0], arms[1])
        left = self.app()
        if self.peek() in BINOPS:
            op = BINOPS[self.take()]
            right = self.app()
            if self.peek() in BINOPS:
                raise ValueError("unparenthesized operator chain")
            return ("infixE", op, left, right)
        return left

    def starts_atom(self):
        tok = self.peek()
        return tok is not None and (tok == "(" or (re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", tok) is not None
                                                  and tok not in KEYWORDS))

    def app(self):
        if self.peek() == "¬":
            self.take()
            return ("not", self.atom())
        if self.peek() == "-":
            self.take()
            return ("opaque1", self.atom())
        head = self.atom()
        args = []
        while self.starts_atom():
            args.append(self.atom())
        if args:
            if head[0] not in ("const", "specFn"):
                raise ValueError(f"unsupported application head {head}")
            return ("app", head, args)
        return head

    def literal(self):
        negative = self.peek() == "-"
        if negative:
            self.take()
        value = int(self.take())
        self.take(":")
        carrier = self.take()
        self.take(")")
        if carrier == "Int":
            return ("int", -value if negative else value)
        if carrier == "Nat":
            return ("leaf",)
        raise ValueError(f"unsupported literal carrier {carrier}")

    def atom(self):
        tok = self.take()
        if tok == "(":
            nxt = self.peek()
            if nxt == ")":
                self.take()
                return ("leaf",)
            if nxt == "-" or (nxt is not None and nxt.isdigit()):
                return self.literal()
            if nxt == "[":
                self.take("[")
                items = []
                while self.peek() != "]":
                    items.append(self.expr())
                    if self.peek() == ",":
                        self.take(",")
                self.take("]")
                self.take(":")
                self.typ()
                self.take(")")
                return ("opaqueN", items)
            if nxt == "{":
                self.take("{")
                items = []
                while self.peek() != "}":
                    self.take()
                    self.take(":=")
                    items.append(self.expr())
                    if self.peek() == ",":
                        self.take(",")
                self.take("}")
                self.take(":")
                self.typ()
                self.take(")")
                return ("opaqueN", items)
            inner = self.expr()
            self.take(")")
            return inner
        if tok in LEAVES:
            return ("leaf",)
        parts = tok.split(".")
        ident = self.lookup(parts[0])
        if ident is not None:
            term = ("var", ident)
            for field in parts[1:]:
                if not field.startswith("f_"):
                    raise ValueError(f"unsupported projection {tok}")
                term = ("opaque1", term)
            return term
        spec = re.fullmatch(r"MakotoPkg\.m_(\w+)\.sf_(\w+)", tok)
        if spec:
            return ("specFn", spec[1], spec[2])
        if re.fullmatch(r"MakotoPkg\.m_\w+\.T_\w+\.v_\w+", tok):
            return ("leaf",)
        if re.fullmatch(r"Makoto\.[A-Za-z0-9_.]+|List\.\w+", tok):
            return ("const", tok)
        raise ValueError(f"unbound identifier {tok}")


def lean_terms(items):
    out = ".nil"
    for item in reversed(items):
        out = f"(.cons {lean(item)} {out})"
    return out


def lean(t):
    kind = t[0]
    if kind == "var":
        return f"(.var {t[1]})"
    if kind == "int":
        return f"(.int ({t[1]}))"
    if kind == "leaf":
        return ".leaf"
    if kind == "const":
        return f'(.const "{t[1]}")'
    if kind == "specFn":
        return f'(.specFn ⟨"{t[1]}", "{t[2]}"⟩)'
    if kind == "app":
        return f"(.app {lean(t[1])} {lean_terms(t[2])})"
    if kind == "infixE":
        return f"(.infixE .{t[1]} {lean(t[2])} {lean(t[3])})"
    if kind in ("not", "opaque1"):
        return f"(.{kind} {lean(t[1])})"
    if kind == "opaqueN":
        return f"(.opaqueN {lean_terms(t[1])})"
    if kind == "quant":
        return f"(.quant {t[1]} {lean(t[2])})"
    if kind == "letE":
        return f"(.letE {t[1]} {lean(t[2])} {lean(t[3])})"
    if kind == "cond":
        w = "none" if t[1] is None else f"(some {t[1]})"
        return f"(.cond {w} {lean(t[2])} {lean(t[3])} {lean(t[4])})"
    raise ValueError(kind)


DEF = re.compile(r"def m_(\w+)\.sf_(\w+)((?: \(\w+ : [^()]*\))*) : ([^\n]*) :=\n  (.*)\n"
                 r"termination_by (.*)\ndecreasing_by makoto_decreasing")


def measure(text, params):
    index = params.index
    if m := re.fullmatch(r"\((\w+) \+ \(1 : Int\)\)\.toNat", text):
        return f".scalar {index(m[1])}"
    if m := re.fullmatch(r"\(\((\w+) - (\w+)\) \+ \(1 : Int\)\)\.toNat", text):
        return f".interval {index(m[1])} {index(m[2])}"
    if m := re.fullmatch(r"\(\(Makoto\.Seq\.len (\w+)\) \+ \(1 : Int\)\)\.toNat", text):
        return f".length {index(m[1])}"
    raise ValueError(f"unsupported termination measure {text}")


def declarations(definitions):
    out = []
    for block in re.split(r"\n(?=def |structure |inductive |instance |theorem |noncomputable |end |namespace )",
                          definitions):
        if "termination_by" not in block:
            continue
        match = DEF.fullmatch(block.strip())
        if not match:
            raise ValueError(f"unsupported recursive declaration: {block[:80]!r}")
        module, name, params, _, body, term = match.groups()
        names = re.findall(r"\((\w+) : ", params)
        out.append((module, name, names, body, measure(term, names)))
    return out


def ident(module, name):
    return f"{module}_{name}"


def generate(definitions, label, module_name="RecursiveSchemaSigned", broken=True):
    decls = declarations(definitions)
    digest = hashlib.sha256(definitions.encode()).hexdigest()
    rows = [f"/- Generated from the released definitions ({label}, sha256 {digest}) by",
            "recursive_schema_corpus.py. -/",
            "import audit.NativeProof.RecursiveSchemaCheck", "",
            f"namespace NativeProof.RecursiveSchemas.{module_name}", "open NativeProof.RecursiveSchemas", ""]
    names, entries = [], []
    for module, name, params, body, m in decls:
        term = Parser(body, params)
        tree = term.expr()
        if term.peek() is not None:
            raise ValueError(f"trailing text in {module}.{name}")
        pids = list(range(1, len(params) + 1))
        key = ident(module, name)
        names.append(key)
        entries.append(f"⟨⟨\"{module}\", \"{name}\"⟩, ({m}), {pids}, body_{key}⟩")
        rows += [f"def body_{key} : Term :=", f"  {lean(tree)}", "",
                 f"theorem admitted_{key} : Admitted ⟨\"{module}\", \"{name}\"⟩ ({m}) {pids} body_{key} :=",
                 "  admit (by decide) (by decide +kernel) (by decide +kernel)", ""]
    bodies = {(module, name): (params, body, m) for module, name, params, body, m in decls}
    for module, name, old, new in (BROKEN if broken else []):
        params, body, m = bodies[(module, name)]
        if body.count(old) != 1:
            raise ValueError(f"missing unique site in {module}.{name}: {old}")
        term = Parser(body.replace(old, new), params)
        tree = term.expr()
        if term.peek() is not None:
            raise ValueError(f"trailing text in changed {module}.{name}")
        key = ident(module, name)
        pids = list(range(1, len(params) + 1))
        rows += [f"/-- `{old}` changed to `{new}`. -/",
                 f"theorem rejected_{key} : ¬Admitted ⟨\"{module}\", \"{name}\"⟩ ({m}) {pids}",
                 f"    {lean(tree)} :=", "  reject (by decide +kernel)", ""]
    proof = "fun _ h => nomatch h"
    for key in reversed(names):
        proof = f"List.forall_mem_cons.2 ⟨admitted_{key},\n    {proof}⟩"
    rows += [f"/-- The {len(names)} recursive declarations of the release. -/",
             "def decls : List Entry := [",
             *[f"  {e}," for e in entries[:-1]], f"  {entries[-1]}]", "",
             f"theorem decls_length : decls.length = {len(names)} := rfl", "",
             "/-- Every recursive declaration of the release is admitted. -/",
             "theorem all_admitted : ∀ d ∈ decls, d.Admitted :=", f"  {proof}", "",
             f"end NativeProof.RecursiveSchemas.{module_name}", ""]
    return "\n".join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--definitions", type=Path, required=True,
                        help="a JSON export with a 'definitions' field, or a Lean definitions file")
    parser.add_argument("--label", default="signed Norito")
    parser.add_argument("--module", default="RecursiveSchemaSigned")
    parser.add_argument("--no-broken", action="store_true", help="omit the rejected text changes")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = HERE / f"{args.module}.lean"
    text = args.definitions.read_text()
    if args.definitions.suffix == ".json":
        text = json.loads(text)["definitions"]
    expected = generate(text, args.label, args.module, not args.no_broken)
    if args.write:
        output.write_text(expected)
    elif expected != output.read_text():
        raise SystemExit(f"{output.name} differs from the released declarations")
    print(f"{len(declarations(text))} recursive declarations read")


if __name__ == "__main__":
    sys.exit(main())
