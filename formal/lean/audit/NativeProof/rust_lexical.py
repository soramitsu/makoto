"""Exact Rust reading, tokens, item location, name-binding screens and digest pins shared by the
term-printing extractors.

The extractors read Rust lexically, never as resolved syntax. Each guarantee below concerns the
text read and holds only as far as the lexical argument given for it.

Reading. `read_rust` decodes a file's bytes as UTF-8 with no newline translation, and
`check_exact` refuses every character at which Python's line handling and rustc disagree: CR,
VT, FF, U+001C to U+001E, NEL, U+2028 and U+2029, which Python treats as line breaks while rustc
reads them as whitespace or as part of a `//` comment, and LRM and RLM, which rustc reads as
whitespace. Without them a `//` comment ends at the same `\\n` for rustc and for `lex`. Text is
split only at `\\n` (`lines`). The extractors apply `check_exact` to every Rust text they
analyse, so an edited text in a refusal control is checked like a file.

Tokens. `lex` reads nested block comments, raw strings (`r#"…"#`, also with a `b` or `c`
prefix), escaped string and character literals, lifetimes and raw identifiers (`r#name`, one
token; `ident` drops the prefix) as rustc does on such text. It splits numeric literals
differently from rustc (no template depends on them) and does not reject every text that rustc
rejects. `code_only` blanks comments and literal contents, and `bare` blanks comments, in place.

Location. `Rust` holds one screened file. Every `cfg` or `cfg_attr` token in it must belong to
`#[cfg(test)] mod tests {` or to one of the file's reviewed `#[cfg(test)]` items or statements,
each present once. Those items and statements are blanked from every search, so the views
`text`, `bare` and `code` show the build without tests. `Rust.find` locates an item by
counting its keyword and name (raw identifiers joined) regardless of the next token. The
name must occur exactly once in the file or, for a method, exactly once inside the unique
inherent `impl` block of its type. The item must be at the top level or directly in that block,
and the block may contain no macro invocation in item position. `Rust.block` then requires the
extractor's header template on the located item's line, and `Rust.item` gives its tokens.

Screens. `module_screen` checks the binding environment of one module. Its top-level imports
must be exactly the reviewed statements, so no glob, alias or new trait comes into scope. It may
declare no trait, external crate, macro or item named like a protected name. It may invoke no
macro at top level except the reviewed ones, and its top-level attributes must be among the
reviewed names. `ancestor_screen` checks the files from the crate root down to the module's
parent. Each must declare the next module exactly once, with no attribute other than a
reviewed one, so no `#[path]` redirects it. None may define a macro by `macro_rules!` or invoke
a macro at top level except the reviewed ones, so no macro in textual scope reaches the module
from above. `crate_screen` checks that no file of the crate defines a used macro by
`macro_rules!` or `macro`, imports macros with `#[macro_use]` or `#![macro_use]`, or declares an
external crate. Procedural macros named by the reviewed attributes (`derive`, `serde`) are
assumed not to add names to the module scope. The meaning of std and dependency names is
assumed.

Pins. `PINS` records the SHA-256 of every Rust file an extractor takes items from or whose
scope it relies on, as reviewed. Each extractor's check mode compares them before anything else
(`read_pinned`). The models are therefore tied to the reviewed bytes of those files, and any
change to one of them stops the check until it is reviewed and the pin is updated here. The
refusal controls exercise the structural checks above with the pin bypassed.
"""
import hashlib
from pathlib import Path
import re

RAW = re.compile(r'[bc]?r(#*)"')
LEXEME = re.compile(r'(?P<string>"(?:[^"\\]|\\[\s\S])*"'
                    r'|\'(?:[^\'\\\n]|\\(?:u\{[0-9A-Fa-f_]{1,8}\}|x[0-9A-Fa-f]{2}|[nrt0\\\'"]))\')'
                    r'|(?P<space>\s+)|\'[A-Za-z_]\w*|r#[A-Za-z_]\w*|\w+|::|=>|==|!=|<=|>=|&&|\|\||->|[^\w\s]')
ITEMS = ("fn", "struct", "enum", "type", "const", "static", "trait", "union", "mod")
# The Rust keyword for an external crate, spelled with a prefix for the token policy.
EXTERN = "k_extern".removeprefix("k_")
# Characters on which Python's line handling and rustc disagree.
FORBIDDEN = {"\r": "CR", "\x0b": "VT", "\x0c": "FF", "\x1c": "U+001C", "\x1d": "U+001D", "\x1e": "U+001E",
             "\x85": "NEL", " ": "U+2028", " ": "U+2029", "‎": "LRM", "‏": "RLM"}
# SHA-256 of the reviewed bytes of each file an extractor reads items from or relies on for scope.
# Review a change to any of these files against the models before updating its pin.
PINS = {
    "crates/kamotsu/src/lib.rs": "@kamotsu-lib@",
    "crates/kamotsu/src/native_proof/audit.rs": "@audit@",
    "crates/kamotsu/src/native_proof/audit/statement_syntax.rs": "@observer@",
    "crates/kamotsu/src/native_proof/kernel.rs": "@kernel@",
    "crates/kamotsu/src/native_proof/mod.rs": "@mod@",
    "crates/makoto-interp/src/exec.rs": "@exec@",
    "crates/makoto-interp/src/lib.rs": "@interp-lib@",
    "crates/ukehi/src/lib.rs": "@ukehi-lib@",
    "crates/ukehi/src/term.rs": "@term@",
}


def check_exact(name, text):
    """Refuse `text` if it contains a character listed in `FORBIDDEN`; return it otherwise."""
    for ch, label in FORBIDDEN.items():
        if ch in text:
            line = text.count("\n", 0, text.index(ch)) + 1
            raise ValueError(f"{name}:{line} contains {label}, which Python and rustc read differently")
    return text


def read_rust(path, name=None):
    """The exact text of a Rust file: its bytes decoded as UTF-8, checked by `check_exact`."""
    return check_exact(name or str(path), Path(path).read_bytes().decode("utf-8"))


def check_pins(texts):
    """Compare each `path: text` with its pin in `PINS`."""
    for path, text in texts.items():
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        if PINS[path] != digest:
            raise ValueError(f"{path} differs from its reviewed bytes (sha256 {digest}); review the change "
                             "against the extracted model before updating its pin in rust_lexical.PINS")


def read_pinned(root, paths):
    """Read the pinned files exactly and check their pins; the texts by path."""
    texts = {path: read_rust(Path(root) / path, path) for path in paths}
    check_pins(texts)
    return texts


def lines(text):
    """The lines of `text`, split only at `\\n`."""
    parts = text.split("\n")
    return parts[:-1] if parts[-1] == "" else parts


def lex(text):
    """`(kind, start, end)` for each lexeme of `text`; `kind` is `comment`, `string` (a string or
    character literal), `space` or `token`."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(("comment", i, j))
        elif text.startswith("/*", i):
            depth, j = 1, i + 2
            while depth:
                if j >= n:
                    raise ValueError("unterminated Rust block comment")
                step = text[j:j + 2]
                depth += (step == "/*") - (step == "*/")
                j += 2 if step in ("/*", "*/") else 1
            out.append(("comment", i, j))
        elif (raw := RAW.match(text, i)) and not (i and (text[i - 1].isalnum() or text[i - 1] == "_")):
            j = text.find('"' + raw[1], raw.end())
            if j < 0:
                raise ValueError("unterminated Rust raw string")
            j += 1 + len(raw[1])
            out.append(("string", i, j))
        else:
            m = LEXEME.match(text, i)
            if m[0].startswith('"') and m.lastgroup != "string":
                raise ValueError("unterminated Rust string literal")
            j = m.end()
            out.append((m.lastgroup or "token", i, j))
        i = j
    return out


def ident(token):
    """The name a token denotes: a raw identifier `r#name` denotes `name`."""
    return token[2:] if token.startswith("r#") else token


def tokens(text):
    """Rust tokens without whitespace and comments. String and character literals, lifetimes
    and raw identifiers are single tokens."""
    return [text[i:j] for kind, i, j in lex(text) if kind in ("string", "token")]


def names(text):
    """`tokens(text)` with raw identifiers joined to the names they denote."""
    return [ident(t) for t in tokens(text)]


def blank(text, kinds):
    """`text` with the lexemes of the given kinds replaced by spaces, keeping line breaks and
    positions. For literals only the contents are blanked."""
    out = list(text)
    for kind, i, j in lex(text):
        if kind in kinds:
            inner = kind == "string"
            for k in range(i + inner, j - inner):
                if out[k] != "\n":
                    out[k] = " "
    return "".join(out)


def code_only(text):
    """`text` with every comment and the contents of every literal blanked, so that a line
    search finds only code."""
    return blank(text, ("comment", "string"))


def bare(text):
    """`text` with every comment blanked; literals are kept."""
    return blank(text, ("comment",))


def closing(toks, i):
    """Index of the bracket closing the one opened at `toks[i]`."""
    pairs = {"(": ")", "[": "]", "{": "}"}
    stack = []
    for k in range(i, len(toks)):
        if toks[k] in pairs:
            stack.append(pairs[toks[k]])
        elif toks[k] in (")", "]", "}"):
            if not stack or stack.pop() != toks[k]:
                raise ValueError("unbalanced Rust brackets")
            if not stack:
                return k
    raise ValueError("unterminated Rust item")


def top_level(toks):
    """Indices of the tokens outside every brace block."""
    depth, top = 0, []
    for k, t in enumerate(toks):
        if t == "{":
            depth += 1
        elif t == "}":
            depth -= 1
            if depth < 0:
                raise ValueError("unbalanced Rust braces")
        elif depth == 0:
            top.append(k)
    if depth:
        raise ValueError("unbalanced Rust braces")
    return top


def invocations(toks):
    """Indices of the `!` of each macro invocation `name!(`, `name![` or `name!{`."""
    return [k for k in range(1, len(toks) - 1)
            if toks[k] == "!" and re.fullmatch(r"\w+", toks[k - 1]) and toks[k + 1] in ("(", "[", "{")]


TEST = ["#", "[", "cfg", "(", "test", ")", "]"]


class Rust:
    """One screened Rust file, as described above. `tests` lists the reviewed `#[cfg(test)]`
    items and statements other than `mod tests`, each as the Rust text that follows the attribute
    up to and including its opening brace or final semicolon."""

    def __init__(self, name, text, tests=()):
        check_exact(name, text)
        self.name = name
        found = [(i, j) for kind, i, j in lex(text) if kind in ("string", "token")]
        raw = [text[i:j] for i, j in found]
        allowed = [tokens("mod tests {")] + [tokens(t) for t in tests]
        used = [0] * len(allowed)
        spans = []
        for k, t in enumerate(raw):
            if ident(t) not in ("cfg", "cfg_attr"):
                continue
            head = next((n for n, h in enumerate(allowed)
                         if k >= 2 and raw[k - 2:k + 5] == TEST and raw[k + 5:k + 5 + len(h)] == h), None)
            if head is None:
                line = text.count("\n", 0, found[k][0]) + 1
                raise ValueError(f"{name}:{line} compiles code conditionally: {' '.join(raw[max(k - 2, 0):k + 6])}")
            used[head] += 1
            last = k + 4 + len(allowed[head])
            end = closing(raw, last) if raw[last] == "{" else last
            spans.append((found[k - 2][0], found[end][1]))
        if used[0] > 1 or any(u != 1 for u in used[1:]):
            raise ValueError(f"{name} does not have exactly its reviewed test-only items")
        chars = list(text)
        for i, j in spans:
            for p in range(i, j):
                if chars[p] != "\n":
                    chars[p] = " "
        self.text = "".join(chars)
        self.bare = bare(self.text)
        self.code = code_only(self.text)
        self.lexed = [(i, j) for kind, i, j in lex(self.text) if kind in ("string", "token")]
        self.raw = [self.text[i:j] for i, j in self.lexed]
        self.toks = [ident(t) for t in self.raw]
        depth, self.depth = 0, []
        for t in self.raw:
            depth -= t in (")", "]", "}")
            if depth < 0:
                raise ValueError(f"unbalanced Rust brackets in {name}")
            self.depth.append(depth)
            depth += t in ("(", "[", "{")
        if depth:
            raise ValueError(f"unbalanced Rust brackets in {name}")

    def impl(self, name):
        """Token indices `(open, close)` of the braces of the unique inherent `impl` block of the
        type `name`, which must be at the top level. The type is the last path segment before
        its generic arguments; an `impl` naming `name` in any other position also counts."""
        hits = []
        for k, t in enumerate(self.raw):
            if t != "impl":
                continue
            j = k + 1
            if j < len(self.raw) and self.raw[j] == "<":
                level = 0
                while j < len(self.raw):
                    level += (self.raw[j] == "<") - (self.raw[j] == ">")
                    j += 1
                    if level == 0:
                        break
            head = []
            while j < len(self.raw) and self.raw[j] not in ("<", "{", ";", "where", "for"):
                head.append(self.toks[j])
                j += 1
            if j < len(self.raw) and self.raw[j] == "for":
                continue
            segments = [h for h in head if re.fullmatch(r"\w+", h)]
            if segments and segments[-1] == name:
                hits.append(k)
        if len(hits) != 1:
            raise ValueError(f"{self.name}: expected one inherent impl {name}, found {len(hits)}")
        if self.depth[hits[0]] != 0:
            raise ValueError(f"{self.name}: impl {name} is not at the top level")
        open_ = next(j for j in range(hits[0], len(self.raw)) if self.raw[j] == "{" and self.depth[j] == 0)
        return open_, closing(self.raw, open_)

    def find(self, kind, name, impl=None):
        """Index of the keyword token of the item `kind name`, located as described above."""
        if kind == "impl":
            return next(k for k in range(self.impl(name)[0], -1, -1) if self.raw[k] == "impl")
        lo, hi, level = 0, len(self.raw), 0
        if impl is not None:
            open_, close = self.impl(impl)
            lo, hi, level = open_ + 1, close, 1
            for k in invocations(self.toks[lo:hi]):
                if self.depth[lo + k] == 1:
                    raise ValueError(f"{self.name}: a macro invocation in impl {impl} can add items")
        hits = [k for k in range(lo, hi - 1) if self.raw[k] == kind and self.toks[k + 1] == name]
        where = f" in impl {impl}" if impl else ""
        if len(hits) != 1:
            raise ValueError(f"{self.name}: expected one `{kind} {name}`{where}, found {len(hits)}")
        if self.depth[hits[0]] != level:
            raise ValueError(f"{self.name}: `{kind} {name}` is not {'directly' + where if impl else 'at the top level'}")
        return hits[0]

    def item(self, kind, name, impl=None):
        """`(keyword, open, close)`: token indices of the located item's keyword and of the
        braces of its body."""
        k = self.find(kind, name, impl)
        open_ = next((j for j in range(k, len(self.raw)) if self.raw[j] in ("{", ";")
                      and self.depth[j] == self.depth[k]), None)
        if open_ is None or self.raw[open_] != "{":
            raise ValueError(f"{self.name}: `{kind} {name}` has no body")
        return k, open_, closing(self.raw, open_)

    def signed(self, signature, impl=None):
        """The tokens inside the braces of the located item whose tokens, from the start of
        `signature` up to its opening brace, are exactly those of `signature`."""
        want = tokens(signature)
        at = next(n for n, t in enumerate(want) if t in ("fn", "struct", "enum", "impl", "trait"))
        name = impl_name(want) if want[at] == "impl" else ident(want[at + 1])
        k, open_, close = self.item(want[at], name, impl)
        if k < at or self.raw[k - at:open_ + 1] != want:
            raise ValueError(f"{self.name}: changed item {signature}")
        return self.raw[open_ + 1:close]

    def block(self, kind, name, header, impl=None, view="text"):
        """The body of the located item in the given view. Its line, from the first non-blank
        character to the opening brace that ends the line, must match the regular expression
        `header` followed by `{`. The body runs from the next line up to the line of the brace
        that closes it, which must stand alone at the header's indentation."""
        k = self.find(kind, name, impl)
        start = self.lexed[k][0]
        line = self.code.rfind("\n", 0, start) + 1
        m = re.compile(r"([ \t]*)" + header + r"\{\n").match(self.code, line)
        if not m or not re.fullmatch(r"(?:pub(?:\(\w+\))? )?", self.code[m.end(1):start]):
            raise ValueError(f"{self.name}: the header of `{kind} {name}` differs from {header!r}")
        open_ = next(j for j in range(k, len(self.raw)) if self.lexed[j][0] == m.end() - 2)
        brace = self.lexed[closing(self.raw, open_)][0]
        end = self.code.rfind("\n", 0, brace) + 1
        if self.code[end:brace] != m[1] or self.code[brace + 1:brace + 2] not in ("\n", ""):
            raise ValueError(f"{self.name}: the block of `{kind} {name}` does not close alone at its indentation")
        return getattr(self, view)[m.end():end]


def impl_name(want):
    """The type named by the `impl` signature tokens `want`."""
    j = want.index("impl") + 1
    if want[j] == "<":
        j = want.index(">", j) + 1
    return ident(want[j])


def module_screen(name, source, imports, protected, attributes, macros=(), forbidden=()):
    """Check the lexical binding environment of one module, as described above. `imports` is
    the exact list of reviewed top-level `use` statements, written as Rust; `forbidden` lists
    further keywords that may not start a top-level item."""
    check_exact(name, source)
    toks = names(source)
    top = top_level(toks)
    seen = []
    for k in top:
        t = toks[k]
        if t == "use":
            end = toks.index(";", k)
            seen.append(toks[k:end + 1])
        elif t in ("trait", EXTERN, "macro_rules", "macro", *forbidden):
            raise ValueError(f"{name} declares a top-level {t}")
        elif t in ITEMS and k + 1 < len(toks) and toks[k + 1] in protected:
            raise ValueError(f"{name} declares an item {toks[k + 1]} that shadows a used name")
        elif t == "#":
            j = k + 1 + (toks[k + 1] == "!")
            if toks[j] != "[" or toks[j + 1] not in attributes:
                raise ValueError(f"{name} has an unreviewed top-level attribute {' '.join(toks[k:k + 4])}")
        elif t == "!" and k > 0 and re.fullmatch(r"\w+", toks[k - 1]) and toks[k + 1] in "([{":
            if toks[k - 1] not in macros:
                raise ValueError(f"{name} invokes the macro {toks[k - 1]} at top level")
    if sorted(seen) != sorted(names(i) for i in imports):
        raise ValueError(f"{name} imports differ from the reviewed imports: "
                         + "; ".join(" ".join(s) for s in seen))


def ancestor_screen(chain):
    """`chain` lists `(name, text, child, attribute, macros)` from the crate root down to the
    parent of a screened module: the file, the module it declares next, the one reviewed
    attribute allowed on that declaration (Rust text, or None) and the macros it may invoke at
    top level."""
    for name, text, child, attribute, macros in chain:
        check_exact(name, text)
        toks = names(text)
        if "macro_rules" in toks or "macro" in toks:
            raise ValueError(f"{name} defines a macro, whose textual scope can reach {child}")
        top = top_level(toks)
        for k in invocations(toks):
            if k in top and toks[k - 1] not in macros:
                raise ValueError(f"{name} invokes the macro {toks[k - 1]} at top level")
        decls = [k for k in range(len(toks) - 2) if toks[k] == "mod" and toks[k + 1] == child]
        if len(decls) != 1 or decls[0] not in top or toks[decls[0] + 2] != ";":
            raise ValueError(f"{name} does not declare mod {child} exactly once as a file module")
        k = decls[0]
        if toks[k - 1] == ")":
            k = max(j for j in range(k) if toks[j] == "(")
        if toks[k - 1] == "pub":
            k -= 1
        want = names(attribute) if attribute else []
        if toks[k - len(want):k] != want or toks[k - len(want) - 1] == "]":
            raise ValueError(f"{name} declares mod {child} with an unreviewed attribute")


def crate_files(root):
    """`(path, exact text)` for every Rust file under `root`."""
    return [(str(p.relative_to(root)), read_rust(p)) for p in sorted(Path(root).rglob("*.rs"))]


def crate_screen(files, macros):
    """No file defines a used macro by `macro_rules!` or `macro`, imports macros by
    `#[macro_use]` or `#![macro_use]`, or declares an external crate. Raw identifiers are
    joined first."""
    for path, text in files:
        check_exact(path, text)
        found = names(text)
        for k in range(len(found) - 2):
            if found[k:k + 2] == ["macro_rules", "!"] and found[k + 2] in macros:
                raise ValueError(f"{path} redefines the macro {found[k + 2]}")
            if found[k] == "macro" and found[k + 1] in macros:
                raise ValueError(f"{path} redefines the macro {found[k + 1]}")
            if found[k:k + 3] == ["#", "[", "macro_use"] or found[k:k + 4] == ["#", "!", "[", "macro_use"]:
                raise ValueError(f"{path} imports macros with macro_use")
            if found[k:k + 2] == [EXTERN, "crate"]:
                raise ValueError(f"{path} declares an external crate")
