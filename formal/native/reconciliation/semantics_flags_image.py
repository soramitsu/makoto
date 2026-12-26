"""Translate the five flag and PAN decoders and every function they reach.

The reader extends `semantics_image.Image` with pointers, structures, void
calls and the runtime functions for strings and integers. It stays closed. A
line outside the listed grammar stops the run.
"""
import hashlib
import re

import semantics_image as base
from semantics_image import Reject, SIZE, VAL, functions

FLAG = "zdecode_%s_aarch64_instrs_integer_flags_%s"
DECODERS = [FLAG % (k, k) for k in ("cfinv", "axflag", "xaflag")]
DECODERS += ["zdecode_aarch32_instrs_SETPAN_%senc_A_txt" % k for k in ("A1", "T1")]
SAIL = ("safe_rshift", "kill_sail_string", "copy_sail_string", "create_sail_string", "sail_int_get_ui",
        "convert_sail_int_of_mach_int", "recreate_sail_int", "sail_free", "sail_malloc")
HELPERS = {n: "sail.c" for n in SAIL} | {"sail_assert": "sail_failure.c"}
# Library functions that the block memory and the byte memory define.
OUTSIDE = {
    "free": ("void", ["ptr"]), "malloc": ("ptr", ["i64"]), "realloc": ("ptr", ["ptr", "i64"]),
    "strlen": ("i64", ["ptr"]), "__strcpy_chk": ("ptr", ["ptr", "ptr", "i64"]),
    "llvm.objectsize.i64.p0": ("i64", ["ptr", "i1", "i1", "i1"]),
    "__gmpz_set_ui": ("void", ["ptr", "i64"]), "__gmpz_set_si": ("void", ["ptr", "i64"]),
    "__gmpz_get_ui": ("i64", ["ptr"])}
INT = r"(i1|i8|i32|i64)"
ANY = r"(i1|i8|i32|i64|ptr)"
RAW = r"\[2 x i64\]"
PTR = (r"(%\d+|@[\w.]+|getelementptr inbounds nuw \(%struct\.[\w.]+, "
       r"ptr @[\w.]+, i32 0, i32 \d+\))")
BITS = {"i1": 1, "i8": 8, "i32": 32, "i64": 64}


class Image(base.Image):
    """`text` is the listing that defines the function being read."""

    def __init__(self, text, seed):
        super().__init__(text)
        self.main, self.contents, self.index = text, [], {}
        # The nine register cells keep the numbers of the earlier image.
        self.symbols, self.cells = list(seed.symbols), [(k, o, SIZE[t]) for k, o, t in seed.cells]

    def named(self, name):
        """The one top-level line that defines a type or a global."""
        if id(self.text) not in self.index:
            rows = {}
            for key, row in re.findall(r"^([%@][\w.]+) = (.*)$", self.text, re.M):
                rows.setdefault(key, []).append(row)
            self.index[id(self.text)] = rows
        found = self.index[id(self.text)].get(name, [])
        if len(found) != 1:
            raise Reject("definition of "+name)
        return found[0]

    def shape(self, ty):
        """Size, alignment and field offsets."""
        if ty in SIZE:
            return SIZE[ty], SIZE[ty], []
        m = re.fullmatch(r"\[(\d+) x (.+)\]", ty)
        if m:
            n, a, _ = self.shape(m[2])
            return int(m[1])*n, a, []
        m = re.fullmatch(r"%((?:struct|union)\.[\w.]+)", ty)
        found = m and re.fullmatch(r"type \{ (.*) \}", self.named(ty))
        if not found:
            raise Reject("type "+ty)
        at, align, offsets = 0, 1, []
        for part in found[1].split(", "):
            n, a, _ = self.shape(part)
            at = (at+a-1)//a*a
            offsets.append(at)
            at, align = at+n, max(align, a)
        return (at+align-1)//align*align, align, offsets

    def entry(self, name, offset, size):
        sizes = [n for s, n in self.symbols if s == name]
        if not sizes:
            sizes = [self.define(name)]
        if offset+size > sizes[0]:
            raise Reject("field outside "+name)
        cell = ([s for s, _ in self.symbols].index(name), offset, size)
        if cell not in self.cells:
            self.cells.append(cell)
        return ".cell %d" % self.cells.index(cell)

    def define(self, name):
        """Size of a global. The text must be the main module's."""
        if self.text != self.main:
            raise Reject("global of the runtime "+name)
        m = re.fullmatch(r"private unnamed_addr constant \[(\d+) x i8\] c\"(.*)\", align 1", self.named("@"+name))
        if m:
            data = re.sub(rb"\\([0-9A-F]{2})", lambda x: bytes.fromhex(x[1].decode()), m[2].encode())
            if len(data) != int(m[1]) or data.count(b"\0") != 1 or data[-1]:
                raise Reject("string "+name)
            size = len(data)
            self.contents.append((name, data))
        else:
            m = re.fullmatch(r"(?:common )?global (.+) (?:0|null|zeroinitializer), align (\d+)", self.named("@"+name))
            if not m:
                raise Reject("global "+name)
            size, align, _ = self.shape(m[1])
            if align != int(m[2]):
                raise Reject("alignment of "+name)
        self.symbols.append((name, size))
        return size

    def whole(self, name):
        size = [n for s, n in self.symbols if s == name] or [self.define(name)]
        return self.entry(name, 0, size[0])

    def pointer(self, text, ty=None):
        if text.startswith("%"):
            return ".reg "+text[1:]
        m = re.fullmatch(r"getelementptr inbounds nuw \((%struct\.[\w.]+), ptr @([\w.]+), i32 0, i32 (\d+)\)", text)
        if m:
            _, _, offsets = self.shape(m[1])
            if self.named("@"+m[2]) != "common global %s zeroinitializer, align 8" % m[1] or int(m[3]) >= len(offsets) or ty not in SIZE:
                raise Reject("field "+text)
            return self.entry(m[2], offsets[int(m[3])], SIZE[ty])
        return self.whole(text[1:])

    def value(self, text, ty):
        if ty == "ptr":
            raise Reject("pointer as an integer "+text)
        return super().value(text, ty)

    def access(self, pointer, natural, stated):
        """An alignment above the natural one is a separate check."""
        n = int(stated)
        if n == natural:
            return []
        if n < natural or n not in (2, 4, 8):
            raise Reject("alignment %d" % n)
        return [".aligned %d (%s)" % (n, pointer)]

    def argument(self, text):
        m = re.fullmatch(RAW+r" (%\d+)", text)
        if m:
            return "raw", ".raw "+m[1][1:]
        m = re.fullmatch(r"ptr(?: noundef)? (%\d+|@[\w.]+)", text)
        if m:
            return "ptr", ".ptr (%s)" % self.pointer(m[1])
        m = re.fullmatch(INT+r"(?: noundef)?(?: zeroext)? "+VAL, text)
        if not m or (" zeroext " in text) != (m[1] == "i1" and " noundef " in text):
            raise Reject("argument "+text)
        return m[1], ".int .%s (%s)" % (m[1], self.value(m[2], m[1]))

    def steps(self, s):
        """The operations for one line."""
        def hit(pattern):
            return re.fullmatch(pattern, s)
        m = hit(r"%(\d+) = alloca (ptr|%struct\.[\w.]+), align (\d+)")
        if m:
            size, align, _ = self.shape(m[2])
            if align != int(m[3]) or size > 16:
                raise Reject("slot "+s)
            return [".room %s %d %d" % (m[1], size, align)]
        m = hit(r"%(\d+) = load ptr, ptr "+PTR+r", align (\d+)")
        if m:
            p = self.pointer(m[2], "ptr")
            return self.access(p, 8, m[3])+[".loadp %s (%s)" % (m[1], p)]
        m = hit(r"store ptr (%\d+|@[\w.]+), ptr "+PTR+r", align (\d+)")
        if m:
            p = self.pointer(m[2], "ptr")
            return self.access(p, 8, m[3])+[".storep (%s) (%s)" % (self.pointer(m[1]), p)]
        m = hit(r"%(\d+) = load "+RAW+", ptr "+PTR+r", align 8")
        if m:
            self.raws.add(m[1])
            return [".take %s 16 (%s)" % (m[1], self.pointer(m[2]))]
        m = hit("store "+RAW+r" %(\d+), ptr "+PTR+r", align 8")
        if m:
            return [".give 16 %s (%s)" % (m[1], self.pointer(m[2]))]
        m = hit(r"%(\d+) = load "+INT+", ptr "+PTR+r", align (\d+)")
        if m:
            p = self.pointer(m[3], m[2])
            return self.access(p, SIZE[m[2]], m[4])+[".base (.load %s .%s (%s))" % (m[1], m[2], p)]
        m = hit("store "+INT+" "+VAL+", ptr "+PTR+r", align (\d+)")
        if m:
            p = self.pointer(m[3], m[1])
            return self.access(p, SIZE[m[1]], m[4])+[
                ".base (.store .%s (%s) (%s))" % (m[1], self.value(m[2], m[1]), p)]
        m = hit(r"%(\d+) = getelementptr inbounds nuw (%(?:struct|union)\.[\w.]+), ptr (%\d+), i32 0, i32 (\d+)")
        if m:
            _, _, offsets = self.shape(m[2])
            if int(m[4]) >= len(offsets):
                raise Reject("field "+s)
            return [".shift %s (%s) (.lit %d)" % (m[1], self.pointer(m[3]), offsets[int(m[4])])]
        m = hit(r"%(\d+) = getelementptr inbounds (\[1 x %struct\.[\w.]+\]), ptr (%\d+), i64 0, i64 0")
        if m:
            self.shape(m[2])
            return [".shift %s (%s) (.lit 0)" % (m[1], self.pointer(m[3]))]
        m = hit(r"%(\d+) = getelementptr inbounds i8, ptr (%\d+), i64 (%\d+|\d+)")
        if m:
            return [".shift %s (%s) (%s)" % (m[1], self.pointer(m[2]), self.value(m[3], "i64"))]
        m = hit(r"%(\d+) = sext i32 (%\d+) to i64")
        if m:
            return [".sext %s .i32 .i64 (%s)" % (m[1], self.value(m[2], "i32"))]
        m = hit(r"%(\d+) = add i64 (%\d+), (\d+)")
        if m:
            return [".add %s .i64 (%s) (%s)" % (m[1], self.value(m[2], "i64"), self.value(m[3], "i64"))]
        m = hit(r"(?:%(\d+) = )?call (void|(?:zeroext (?=i1))?"+ANY+r") @([\w.]+)\((.*)\)(?: #\d+)?")
        if m:
            args = [self.argument(a) for a in m[5].split(", ")] if m[5] else []
            result = m[3] or "void"
            if (result == "void") != (m[1] is None):
                raise Reject("result "+s)
            self.calls.append((m[4], result, [a for a, _ in args]))
            want = ".nothing" if result == "void" else "(.ptr %s)" % m[1] if result == "ptr" else \
                "(.int %s .%s)" % (m[1], result)
            return ['.call %s "%s" [%s]' % (want, m[4], ", ".join(a for _, a in args))]
        if hit(r"%\d+ = alloca .*") and "ptr" in s:
            raise Reject("slot "+s)
        # What is left is an instruction of the earlier grammar.
        before = len(self.calls)
        row = super().instruction(s)
        if len(self.calls) != before or re.match(r"\.(load|store|call)\b", row):
            raise Reject("instruction "+s)
        return [".base (%s)" % row]

    def function(self, name, body):
        abort = name == "sail_assert"
        if abort:
            if body.count(base.ABORT) != 1:
                raise Reject("assertion failure path")
            body = body.replace(base.ABORT, "  abort\n")
        lines = body.splitlines()
        m = re.fullmatch(r"define (?:internal )?(void|(?:zeroext (?=i1))?"+ANY+r") @([\w.]+)\((.*)\) #\d+ \{", lines[0])
        if not m or m[3] != name:
            raise Reject("header "+lines[0])
        result, params, self.raws, self.calls = m[2] or "void", [], set(), []
        for i, p in enumerate(m[4].split(", ") if m[4] else []):
            n = re.fullmatch(RAW+r" %(\d+)", p)
            kind = "raw" if n else None
            if not n:
                n = re.fullmatch(ANY+r" noundef (?:(?<=i1 noundef )zeroext )?%(\d+)", p)
                kind = n and n[1]
            if not n or int(n[n.lastindex]) != i:
                raise Reject("parameter "+p)
            params.append(kind)
        parts, label, code, last = [], len(params), [], None
        for line in lines[1:-1]:
            if not line:
                continue
            n = re.fullmatch(r"(\d+): +; (?:preds = [%\d, ]+|No predecessors!)", line)
            if n:
                if last is None:
                    raise Reject("open block")
                parts.append((label, code, last))
                label, code, last = int(n[1]), [], None
                continue
            if last is not None or not line.startswith("  "):
                raise Reject("line "+line)
            s = line[2:]
            n = re.fullmatch(r"br label %(\d+)", s)
            if n:
                last = ".base (.jump %s)" % n[1]
                continue
            n = re.fullmatch(r"br i1 (%\d+), label %(\d+), label %(\d+)", s)
            if n:
                last = ".base (.branch (%s) %s %s)" % (self.value(n[1], "i1"), n[2], n[3])
                continue
            n = re.fullmatch("ret (void|"+ANY+" "+VAL+")", s)
            if n:
                if (n[2] or "void") != result:
                    raise Reject("return type")
                last = ".void" if result == "void" else ".retp (%s)" % self.pointer(n[3]) if result == "ptr" else \
                    ".base (.ret .%s (%s))" % (result, self.value(n[3], result))
                continue
            if abort and s == "abort":
                last = ".base .abort"
                continue
            code += self.steps(s)
        if last is None:
            raise Reject("open function")
        parts.append((label, code, last))
        labels = [p[0] for p in parts]
        used = {int(x) for _, _, t in parts if t.startswith((".base (.jump", ".base (.branch"))
                for x in re.findall(r" (\d+)", re.sub(r"\(\.reg \d+\)", "", t))}
        if len(set(labels)) != len(labels) or not used <= set(labels):
            raise Reject("labels")
        return result, params, parts, list(self.calls)


def lower(text, runtime, targets=DECODERS):
    """`runtime` maps the names of `semantics_image.RUNTIME` to their text."""
    seed = base.Image(text)
    earlier = base.functions(text)
    queue, seen = base.TARGETS+base.DECODERS, set()
    outside = {f: base.functions(runtime[k])[f] for f, k in base.HELPERS.items()}
    while queue:
        name = queue.pop(0)
        if name not in seen:
            seen.add(name)
            queue += [c[0] for c in seed.function(name, earlier.get(name) or outside[name])[3]]
    image, done, queue = Image(text, seed), {}, list(targets)
    helpers = {k: functions(v) for k, v in runtime.items()}
    while queue:
        name = queue.pop(0)
        if name in done or name in OUTSIDE:
            continue
        if name in earlier:
            listing, source = text, earlier[name]
        elif name in HELPERS:
            listing = runtime[HELPERS[name]]
            source = helpers[HELPERS[name]][name]
        else:
            raise Reject("external "+name)
        image.text = listing
        done[name] = (source, *image.function(name, source))
        queue += [c[0] for c in done[name][4]]
    for _, _, _, _, calls in done.values():
        for name, result, args in calls:
            want = OUTSIDE.get(name) or (done[name][1], done[name][2])
            if (result, args) != tuple(want):
                raise Reject("signature "+name)
    for name in {c[0] for r in done.values() for c in r[4]} & set(OUTSIDE):
        if name in earlier or any(name in h for h in helpers.values()):
            raise Reject("library function with a body "+name)
    return emit(image, done)


def emit(image, done):
    names = [s for s, _ in image.symbols]
    out = ["import SemanticsFlagMachine", "",
           "/-! Generated by semantics_flags_image.py from the pinned LLVM text. -/",
           "namespace NiuePay.SemanticsFlagImage", "open SemanticsMachine SemanticsFlagMachine",
           "set_option autoImplicit false", "set_option maxRecDepth 65536", "", "/-- Name and size of every global object. -/",
           "def symbols : List (String × Nat) := [%s]" % ", ".join('("%s", %d)' % s for s in image.symbols), "",
           "/-- Symbol index, byte offset and size of every constant address. -/",
           "def table : List (Nat × Nat × Nat) := [%s]" % ", ".join("(%d, %d, %d)" % c for c in image.cells), "",
           "/-- Table index and bytes of every string constant. -/",
           "def texts : List (Nat × List Nat) := ["]
    rows = []
    for name, data in image.contents:
        k = image.cells.index((names.index(name), 0, len(data)))
        rows.append("  (%d, [%s])" % (k, ", ".join(map(str, data))))
    out += [",\n".join(rows)+"]", ""]
    labels = []
    for k, (name, (source, _, params, parts, _)) in enumerate(done.items()):
        blocks = ["  ⟨%d, [%s], %s⟩" % (n, ",\n    ".join(code), last) for n, code, last in parts]
        out += ["/-- SHA-256 of the function text: %s -/" % hashlib.sha256(source.encode()).hexdigest(),
                'def p%d : Proc := ⟨"%s", %d, [' % (k, name, len(params)), ",\n".join(blocks)+"]⟩", ""]
        labels.append("p%d" % k)
    out += ["def program : List Proc := [%s]" % ", ".join(labels), "", "end NiuePay.SemanticsFlagImage", ""]
    return "\n".join(out), {"symbols": image.symbols, "cells": image.cells, "functions": list(done),
                            "outside": sorted({c[0] for r in done.values() for c in r[4]} & set(OUTSIDE)),
                            "strings": [n for n, _ in image.contents]}
