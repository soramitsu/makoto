"""Translate the pinned -O0 LLVM text of selected bodies into Lean data.

The reader is closed: a line outside the listed grammar stops the run. It
checks every alignment, every call signature and every label. It does not
simplify or reorder instructions.
"""
import gzip, hashlib, re

LL = "8d91f21c8503f47c95eb1362e513fc6ac81464ada3f5f2ee127107d496e8ef9d"
# Listings of the runtime files that define the three helpers used here.
RUNTIME = {"sail.c": "92ccf522b662353e4a76f6dd53cddb674454dc2c145aae916bafb2173ca19a81",
           "sail_failure.c": "8ee184d2d2c54af090e5e169541e734c1f63b08024a6b5734e454256953a7024"}
HELPERS = {"safe_rshift": "sail.c", "update_fbits": "sail.c", "sail_assert": "sail_failure.c"}
FLAGS = "zexecute_aarch64_instrs_integer_flags_"
TARGETS = [FLAGS+"cfinv", FLAGS+"axflag", FLAGS+"xaflag",
           "zexecute_aarch32_instrs_SETPAN_Op_A_txt",
           "zexecute_aarch32_instrs_SEVL_Op_A_txt"]
DECODERS = ["zdecode_aarch32_instrs_SEVL_%senc_A_txt" % k for k in ("A1", "T1", "T2")]
SIZE = {"i1": 1, "i8": 1, "i32": 4, "i64": 8, "ptr": 8}
TY = r"(i1|i8|i32|i64|ptr)"
VAL = r"(%\d+|-?\d+|true|false|@\.str(?:\.\d+)?)"
# The failing branch of sail_assert prints a message and calls exit(1).
ABORT = """  %10 = load ptr, ptr @__stderrp, align 8
  %11 = load ptr, ptr %4, align 8
  %12 = call i32 (ptr, ptr, ...) @fprintf(ptr noundef %10, ptr noundef @.str.1, ptr noundef %11) #3
  call void @exit(i32 noundef 1) #4
  unreachable
"""
PTR = (r"(%\d+|@[\w.]+|getelementptr inbounds nuw \(%struct\.[\w.]+, "
       r"ptr @[\w.]+, i32 0, i32 \d+\))")


class Reject(Exception):
    pass


def functions(text):
    out = {}
    for m in re.finditer(r"^define [^\n]*?@([\w.]+)\([^\n]*\{\n.*?^\}\n", text, re.M | re.S):
        if m[1] in out:
            raise Reject("duplicate function " + m[1])
        out[m[1]] = m[0]
    return out


def lean(ty):
    """A pointer value is an integer word that this subset never dereferences."""
    return "i64" if ty == "ptr" else ty


class Image:
    def __init__(self, text):
        self.text, self.symbols, self.cells, self.strings = text, [], [], []
        self.structs, self.globals = {}, {}

    def struct(self, name):
        if name not in self.structs:
            m = re.search(r"^%%struct\.%s = type \{ (.*) \}$" % re.escape(name), self.text, re.M)
            if not m or set(m[1].split(", ")) != {"i64"}:
                raise Reject("struct layout " + name)
            self.structs[name] = len(m[1].split(", "))
        return self.structs[name]

    def symbol(self, name, kind):
        found = re.findall(r"^@%s = (?:common )?global (\S+) (?:0|zeroinitializer), align 8$"
                           % re.escape(name), self.text, re.M)
        if found != [kind]:
            raise Reject("global %s %r" % (name, found))
        size = SIZE[kind] if kind in SIZE else 8 * self.struct(kind[len("%struct."):])
        if (name, size) not in self.symbols:
            self.symbols.append((name, size))
        return self.symbols.index((name, size))

    def cell(self, text, ty):
        m = re.fullmatch(r"getelementptr inbounds nuw \(%struct\.([\w.]+), ptr @([\w.]+), "
                         r"i32 0, i32 (\d+)\)", text)
        if m:
            if ty != "i64" or int(m[3]) >= self.struct(m[1]):
                raise Reject("field " + text)
            entry = (self.symbol(m[2], "%struct." + m[1]), 8 * int(m[3]), ty)
        else:
            entry = (self.symbol(text[1:], ty), 0, ty)
        if entry not in self.cells:
            self.cells.append(entry)
        return ".cell %d" % self.cells.index(entry)

    def value(self, text, ty):
        if text.startswith("%"):
            return ".reg " + text[1:]
        if text.startswith("@") != (ty == "ptr") or text in ("true", "false") and ty != "i1":
            raise Reject("literal %s %s" % (ty, text))
        if ty == "ptr":
            if not re.search(r"^%s = private unnamed_addr constant \[" % re.escape(text), self.text, re.M):
                raise Reject("string " + text)
            if text not in self.strings:
                self.strings.append(text)
            return ".lit (text %d)" % self.strings.index(text)
        if text in ("true", "false"):
            return ".lit %d" % (text == "true")
        n, bits = int(text), {"i1": 1, "i8": 8, "i32": 32, "i64": 64}[ty]
        if not -(1 << bits - 1) <= n < 1 << bits:
            raise Reject("literal " + text)
        return ".lit %d" % (n % (1 << bits))

    def pointer(self, text, ty):
        return ".reg " + text[1:] if text.startswith("%") else self.cell(text, ty)

    def instruction(self, s):
        def hit(pattern):
            return re.fullmatch(pattern, s)
        m = hit(r"%(\d+) = alloca " + TY + r", align (\d+)")
        if m:
            self.align(m[2], m[3])
            return ".alloca %s .%s" % (m[1], lean(m[2]))
        m = hit(r"%(\d+) = load " + TY + ", ptr " + PTR + r", align (\d+)")
        if m:
            self.align(m[2], m[4])
            return ".load %s .%s (%s)" % (m[1], lean(m[2]), self.pointer(m[3], m[2]))
        m = hit("store " + TY + " " + VAL + ", ptr " + PTR + r", align (\d+)")
        if m:
            self.align(m[1], m[4])
            return ".store .%s (%s) (%s)" % (lean(m[1]), self.value(m[2], m[1]), self.pointer(m[3], m[1]))
        m = hit(r"%(\d+) = (and|or|xor|shl|lshr) " + TY + " " + VAL + ", " + VAL)
        if m and m[3] != "ptr":
            return ".bin %s .%s .%s (%s) (%s)" % (m[1], m[2], m[3], self.value(m[4], m[3]),
                                                self.value(m[5], m[3]))
        m = hit(r"%(\d+) = icmp (eq|ne|uge) " + TY + " " + VAL + ", " + VAL)
        if m and m[3] != "ptr":
            return ".cmp %s .%s .%s (%s) (%s)" % (m[1], m[2], m[3], self.value(m[4], m[3]),
                                                self.value(m[5], m[3]))
        m = hit(r"%(\d+) = (zext|trunc) " + TY + r" (%\d+) to " + TY)
        if m and "ptr" not in (m[3], m[5]):
            if (SIZE[m[3]], m[3] != "i1") >= (SIZE[m[5]], m[5] != "i1") and m[2] == "zext" or \
               (SIZE[m[3]], m[3] != "i1") <= (SIZE[m[5]], m[5] != "i1") and m[2] == "trunc":
                raise Reject("conversion " + s)
            return ".%s %s .%s .%s (%s)" % (m[2], m[1], m[3], m[5], self.value(m[4], m[3]))
        m = hit(r"%(\d+) = call (?:zeroext (?=i1))?" + TY + r" @([\w.]+)\((.*)\)")
        if m:
            args = []
            for a in m[4].split(", ") if m[4] else []:
                n = re.fullmatch(TY + r" noundef (?:(?<=i1 noundef )zeroext )?" + VAL, a)
                if not n:
                    raise Reject("argument " + a)
                args.append("(.%s, %s)" % (lean(n[1]), self.value(n[2], n[1])))
            self.calls.append((m[3], m[2], [re.match(r"\(\.(\w+)", a)[1] for a in args]))
            return '.call %s .%s "%s" [%s]' % (m[1], m[2], m[3], ", ".join(args))
        raise Reject("instruction " + s)

    def align(self, ty, n):
        if int(n) != SIZE[ty]:
            raise Reject("alignment %s %s" % (ty, n))

    def function(self, name, body):
        abort = name == "sail_assert"
        if abort:
            if body.count(ABORT) != 1:
                raise Reject("assertion failure path")
            body = body.replace(ABORT, "  abort\n")
        lines = body.splitlines()
        m = re.fullmatch(r"define (?:internal )?(?:zeroext (?=i1))?" + TY +
                         r" @([\w.]+)\((.*)\) #\d+ \{", lines[0])
        if not m or m[2] != name:
            raise Reject("header " + lines[0])
        params = []
        for i, p in enumerate(m[3].split(", ") if m[3] else []):
            n = re.fullmatch(TY + r" noundef (?:(?<=i1 noundef )zeroext )?%(\d+)", p)
            if not n or int(n[2]) != i:
                raise Reject("parameter " + p)
            params.append(lean(n[1]))
        blocks, label, code, last = [], len(params), [], None
        self.calls = []
        for line in lines[1:-1]:
            if not line:
                continue
            n = re.fullmatch(r"(\d+): +; (?:preds = [%\d, ]+|No predecessors!)", line)
            if n:
                if last is None:
                    raise Reject("open block")
                blocks.append((label, code, last))
                label, code, last = int(n[1]), [], None
                continue
            if last is not None or not line.startswith("  "):
                raise Reject("line " + line)
            s = line[2:]
            n = re.fullmatch(r"br label %(\d+)", s)
            if n:
                last = ".jump " + n[1]
                continue
            n = re.fullmatch(r"br i1 (%\d+), label %(\d+), label %(\d+)", s)
            if n:
                last = ".branch (%s) %s %s" % (self.value(n[1], "i1"), n[2], n[3])
                continue
            n = re.fullmatch("ret " + TY + " " + VAL, s)
            if n:
                if n[1] != m[1]:
                    raise Reject("return type")
                last = ".ret .%s (%s)" % (n[1], self.value(n[2], n[1]))
                continue
            if abort and s == "abort":
                last = ".abort"
                continue
            code.append(self.instruction(s))
        if last is None:
            raise Reject("open function")
        blocks.append((label, code, last))
        labels = [b[0] for b in blocks]
        used = {int(x) for b in blocks for x in re.findall(r"(?<= )\d+", b[2].split(")")[-1])
                if b[2][:4] in (".jum", ".bra")}
        if len(set(labels)) != len(labels) or not used <= set(labels):
            raise Reject("labels")
        return m[1], params, blocks, list(self.calls)


def lower(text, runtime, targets=TARGETS+DECODERS):
    """`runtime` maps the names in RUNTIME to their text."""
    found, image, done, queue = functions(text), Image(text), {}, list(targets)
    helpers = {k: functions(runtime[k]) for k in RUNTIME}
    outside = {f: helpers[k][f] for f, k in HELPERS.items()}
    while queue:
        name = queue.pop(0)
        if name in done:
            continue
        source = found if name in found else outside
        if name not in source:
            raise Reject("external " + name)
        done[name] = (source[name], *image.function(name, source[name]))
        queue += [c[0] for c in done[name][4]]
    for _, _, _, _, calls in done.values():
        for name, ty, args in calls:
            if done[name][1] != ty or done[name][2] != args:
                raise Reject("signature " + name)
    out = ["import SemanticsMachine", "", "/-! Generated by semantics_image.py from the pinned LLVM text. -/",
           "namespace NiuePay.SemanticsImage", "open SemanticsMachine", "set_option autoImplicit false", ""]
    out.append("def symbols : List (String × Nat) := [%s]" %
               ", ".join('("%s", %d)' % s for s in image.symbols))
    out += ["", "/-- Symbol index, byte offset and type of every global cell. -/",
            "def table : List (Nat × Nat × Ty) := [%s]" %
            ", ".join("(%d, %d, .%s)" % c for c in image.cells), ""]

    def emit(label, name, source, ty, params, blocks):
        rows = ["  ⟨%d, [%s], %s⟩" % (n, ",\n    ".join(code), last) for n, code, last in blocks]
        strings = " (text : Nat → Word)" if "(text " in "".join(rows) else ""
        out.append("/-- SHA-256 of the function text: %s -/" % hashlib.sha256(source.encode()).hexdigest())
        out.append('def %s%s : Func := ⟨"%s", .%s, [%s], [' % (label, strings, name, ty,
                   ", ".join("." + p for p in params)))
        out.extend([",\n".join(rows) + "]⟩", ""])
        return "%s text" % label if strings else label

    names = [emit("f%d" % k, name, *row[:4]) for k, (name, row) in enumerate(done.items())]
    out += ["/-- `text` gives the unknown addresses of the assertion messages. -/",
            "def program (text : Nat → Word) : List Func :=",
            "  [%s]" % ", ".join(names), "", "end NiuePay.SemanticsImage", ""]
    return "\n".join(out), {"symbols": image.symbols, "cells": image.cells, "functions": list(done),
                            "strings": image.strings}


def load(path, sha=LL):
    data = gzip.decompress(open(path, "rb").read())
    if hashlib.sha256(data).hexdigest() != sha:
        raise Reject("LLVM digest")
    return data.decode()


if __name__ == "__main__":
    import json, sys
    source, summary = lower(load(sys.argv[1]), {k: load(p, RUNTIME[k]) for k, p in zip(RUNTIME, sys.argv[2:4])})
    open(sys.argv[4], "w").write(source)
    print(json.dumps(summary, indent=1))
