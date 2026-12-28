"""Execute the direct Clang trees with separate bindings and object bytes.

DeclRef, Member, subscript and unary * compute addresses. The consuming cast
or update does the read. Only the constructs reached here have semantics.
"""

import ast
from collections import Counter
from functools import cache
import json
import operator
from pathlib import Path

from local_c_memory import Image, Memory, OBJECT_CONSTANTS, PRIVATE, Streams, alignof, fields, offset, pack, sizeof, unpack
from linked_goals import require

CONSTANTS = json.loads(OBJECT_CONSTANTS.read_bytes())
PROBES = set(json.loads((Path(__file__).with_name("memory_walk") / "probes.json").read_bytes()))

FORTIFIED = {"__builtin___memcpy_chk": "memcpy", "__builtin___memmove_chk": "memmove"}
RELOCATED = {"lookup_read", "lookup_bucket", "lookup_candidate"}
TESTS = {"local_guard", "local_limit", "lookup_predicate"}
OPS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "%": operator.mod,
       "/": operator.floordiv, "|": operator.or_, "&": operator.and_,
       ">>": operator.rshift, "<<": operator.lshift, "==": operator.eq, "!=": operator.ne,
       "<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}


def qual(n):
    return n["type"]["qualType"]


def peel(n):
    while n["kind"] in ("ParenExpr", "ImplicitCastExpr"):
        n = n["inner"][0]
    return n


def callee(n):
    ref = peel(n["inner"][0])["referencedDecl"]
    require(ref["kind"] == "FunctionDecl", "indirect call")
    return ref["name"]


@cache
def literal(value):
    return ast.literal_eval("b"+value)


def convert(value, t):
    bits = 8 * sizeof(t)
    if t in ("int", "char"):
        require(-(1 << (bits-1)) <= value < (1 << (bits-1)), "signed range exceeded")
        return int(value)
    return value % (1 << bits)


class Flow(Exception):
    """Return, break or continue, leaving every crossed scope."""


class Execution:
    def __init__(self, declarations, original, commands, *, reverse=False, reuse=False):
        self.reverse = reverse
        self.events = []
        self.probes = Counter()
        self.relocated = Counter()
        self.extra_reads = Counter()
        self.memory = Memory(self.emit, reuse)
        self.streams = Streams(self.memory, commands)
        self.globals = {}
        self.functions = {}
        self.public = {f["name"] for f in original if f["kind"] == "FunctionDecl"}
        public_globals = {f["name"] for f in original if f["kind"] == "VarDecl"}
        self.fn, self.locals, self.scope = "", {}, []
        for decl in declarations:
            name = decl["name"]
            if decl["kind"] == "VarDecl":
                n = sizeof(qual(decl))
                require(not decl.get("init"), "unexpected global initializer")
                init = Streams.standard.get(name, 0).to_bytes(n, "little")
                self.globals[decl["id"]] = self.memory.new(name, n, name not in public_globals,
                                                          initial=init)
            else:
                params = [c for c in decl["inner"] if c["kind"] == "ParmVarDecl"]
                body, = [c for c in decl["inner"] if c["kind"] == "CompoundStmt"]
                self.functions[name] = params, body
        require(self.public <= self.functions.keys(), "missing original function")

    def emit(self, extra, kind, *args):
        if extra:
            self.probes[kind] += 1
        else:
            self.events.append((kind, *args))

    def run(self):
        result = self.invoke("main", [], False)
        require(result == 0 and not self.memory.heap, "program did not clean up")
        return {k: bytes(v) for k, v in self.streams.files.items()}

    def declare(self, n, extra, value=None):
        t, key = qual(n), n["id"]
        if n.get("storageClass") == "static":
            if key not in self.globals:
                init, = n["inner"]
                require(init["kind"] == "StringLiteral", "unknown static initializer")
                data = literal(init["value"]) + b"\0"
                self.globals[key] = self.memory.new(n["name"], sizeof(t), extra, initial=data)
            return
        p = self.memory.new(n["name"], sizeof(t), extra)
        self.locals[key] = p
        self.scope.append((key, p))
        if n.get("init"):
            init, = [c for c in n["inner"] if c["kind"] != "UnusedAttr"]
            value = self.eval(init, extra)
        if value is not None:
            self.memory.write(p, pack(value, t), extra, "init", t)

    def leave(self, start, extra):
        while len(self.scope) > start:
            key, p = self.scope.pop()
            del self.locals[key]
            self.memory.end(p, extra)

    def invoke(self, name, args, extra):
        params, body = self.functions[name]
        self.emit(extra, "call", name, *args)
        old = self.fn, self.locals, self.scope
        self.fn, self.locals, self.scope = name, {}, []
        for decl, value in zip(params, args, strict=True):
            self.declare(decl, extra, value)
        result = None
        try:
            self.stmt(body, extra)
        except Flow as flow:
            if flow.args[0] != "ReturnStmt":
                raise
            result = flow.args[1]
        self.leave(0, extra)
        self.fn, self.locals, self.scope = old
        self.emit(extra, "return", name, result)
        return result

    def condition(self, n, extra):
        truth = bool(self.eval(n, extra))
        self.emit(extra, "test", truth)
        return truth

    def stmt(self, n, extra):
        kind, cs = n["kind"], n.get("inner", ())
        if kind == "CompoundStmt":
            start = len(self.scope)
            try:
                for c in cs:
                    self.stmt(c, extra)
            finally:
                self.leave(start, extra)
        elif kind == "DeclStmt":
            for decl in cs:
                self.declare(decl, extra)
        elif kind == "IfStmt":
            if len(cs) == 2 and cs[1]["kind"] == "CallExpr" and callee(cs[1]) == "local_sample":
                extra = True
            if self.condition(cs[0], extra):
                self.stmt(cs[1], extra)
            elif len(cs) == 3:
                self.stmt(cs[2], extra)
        elif kind in ("ForStmt", "WhileStmt", "DoStmt"):
            start = len(self.scope)
            inc = None
            if kind == "ForStmt":
                init, hole, cond, inc, body = cs
                require(not hole, "unsupported for header")
                if init:
                    self.stmt(init, extra)
            elif kind == "DoStmt":
                body, cond = cs
            else:
                cond, body = cs
            try:
                while kind == "DoStmt" or not cond or self.condition(cond, extra):
                    try:
                        self.stmt(body, extra)
                    except Flow as flow:
                        if flow.args[0] == "BreakStmt":
                            break
                        if flow.args[0] != "ContinueStmt":
                            raise
                    if inc:
                        self.eval(inc, extra)
                    if kind == "DoStmt" and not self.condition(cond, extra):
                        break
            finally:
                self.leave(start, extra)
        elif kind in ("ReturnStmt", "BreakStmt", "ContinueStmt"):
            raise Flow(kind, self.eval(cs[0], extra) if cs else None)
        else:
            self.eval(n, extra)

    def initializer(self, n, extra):
        t, cs = qual(n), n.get("inner", ())
        require("array_filler" not in n, "unsupported array fill")
        block = bytearray(sizeof(t))
        slots = {}
        if t.endswith("]"):
            offsets = [i*sizeof(qual(c)) for i, c in enumerate(cs)]
        elif "field" in n:
            offsets = [offset(t, n["field"]["name"])]
        else:
            offsets = [offset(t, f) for f in fields(t)]
        for pos, child in zip(offsets, cs, strict=True):
            value = pack(self.eval(child, extra), qual(child))
            require(pos+len(value) <= len(block), "initializer outside object")
            block[pos:pos+len(value)] = value
            if isinstance(value, Image):
                slots.update((pos+k, v) for k, v in value.slots.items())
        return Image(block, slots)

    def cast(self, n, child, extra):
        cast, t = n["castKind"], qual(n)
        x = self.eval(child, extra)
        if cast == "LValueToRValue":
            if isinstance(x, bytes):
                require(peel(child)["kind"] == "CompoundLiteralExpr", "expected compound literal")
                self.emit(extra, "literal", x)
                return x
            # Only *p or *v is the displaced conversion, never the parameter
            # read, the extra length checks, or the candidate byte samples.
            if self.fn in RELOCATED and child.get("opcode") == "*":
                self.relocated[self.fn] += 1
                extra = False
            value = self.memory.read(x, sizeof(t), extra, "load", t)
            if extra and x < PRIVATE:
                self.extra_reads[self.fn] += 1
            return value
        # Pointer qualifications, bitcasts and array decay keep the same
        # address in this ABI. A cast never supplies an implicit load.
        if cast in ("ArrayToPointerDecay", "NoOp", "BitCast"):
            return x
        if cast == "ToVoid":
            return None
        if cast in ("IntegralCast", "PointerToIntegral", "NullToPointer"):
            x = convert(x, t)
            self.emit(extra, "convert", n["type"].get("desugaredQualType", t), x)
            return x
        raise ValueError(f"unsupported cast {cast}")

    def eval(self, n, extra):
        value = self.expression(n, extra)
        if not extra:
            kind = n["kind"]
            if kind in ("DeclRefExpr", "MemberExpr", "ArraySubscriptExpr", "UnaryExprOrTypeTraitExpr",
                        "IntegerLiteral", "CharacterLiteral", "StringLiteral", "InitListExpr",
                        "ImplicitValueInitExpr", "ConditionalOperator"):
                self.emit(False, kind, n.get("name"), value)
            if kind == "UnaryOperator" and n["opcode"] in ("*", "&", "++", "--"):
                self.emit(False, "operator", n["opcode"], value)
        return value

    def expression(self, n, extra):
        kind, cs, t = n["kind"], n.get("inner", ()), qual(n)
        if kind == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["kind"] == "EnumConstantDecl":
                return CONSTANTS[ref["name"]]
            key = ref["id"]
            return self.locals[key] if key in self.locals else self.globals[key]
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            return self.cast(n, cs[0], extra)
        if kind in ("IntegerLiteral", "CharacterLiteral"):
            return int(n["value"])
        if kind == "StringLiteral":
            return literal(n["value"])
        if kind in ("ParenExpr", "CompoundLiteralExpr"):
            return self.eval(cs[0], extra)
        if kind == "ImplicitValueInitExpr":
            return unpack(bytes(sizeof(t)), t)
        if kind == "InitListExpr":
            return self.initializer(n, extra)
        if kind == "UnaryExprOrTypeTraitExpr":
            arg = n["argType"]["qualType"] if "argType" in n else qual(cs[0])
            return {"sizeof": sizeof, "alignof": alignof}[n["name"]](arg)
        if kind == "MemberExpr":
            base = qual(cs[0])
            if n["isArrow"]:
                base = base.rsplit("*", 1)[0].rstrip()
            return self.memory.plus(self.eval(cs[0], extra), offset(base, n["name"]))
        if kind == "ArraySubscriptExpr":
            p = self.eval(cs[0], extra)
            i = self.eval(cs[1], extra)
            base = cs[0]
            if base.get("castKind") == "ArrayToPointerDecay":
                require(0 <= i < sizeof(qual(base["inner"][0])) // sizeof(t), "array index outside extent")
            return self.memory.plus(p, i*sizeof(t))
        if kind == "ConditionalOperator":
            return self.eval(cs[1] if self.condition(cs[0], extra) else cs[2], extra)
        if kind == "CallExpr":
            return self.call(callee(n), cs[1:], extra)
        if kind == "UnaryOperator":
            op = n["opcode"]
            x = self.eval(cs[0], extra)
            if op in ("*", "&"):
                return x
            if op in ("++", "--"):
                return self.update(x, t, op, 1, extra, n["isPostfix"])
            result = convert({"!": operator.not_, "-": operator.neg}[op](x), t)
            self.emit(extra, "unary", op, result)
            return result
        if kind in ("BinaryOperator", "CompoundAssignOperator"):
            op = n["opcode"]
            x = self.eval(cs[0], extra)
            if op in ("&&", "||"):
                take = bool(x) == (op == "&&")
                self.emit(extra, "short", op, take)
                return int(bool(self.eval(cs[1], extra))) if take else int(bool(x))
            y = self.eval(cs[1], extra)
            if op == "=":
                self.memory.write(x, pack(y, t), extra, "store", t)
                return y
            if kind == "CompoundAssignOperator":
                return self.update(x, t, op, y, extra, False)
            if op == "+" and "*" in t:
                result = self.memory.plus(x, y * sizeof(t.rsplit("*", 1)[0].strip()))
            else:
                if op in ("%", "/"):
                    require(x >= 0 and y > 0, "invalid or unsupported division")
                if op in (">>", "<<"):
                    require(x >= 0 and 0 <= y < 8*sizeof(t), "invalid shift")
                result = convert(OPS[op](x, y), t)
            self.emit(extra, "binary", op, result)
            return result
        raise ValueError(f"uninterpreted C expression {kind}")

    def update(self, p, t, op, arg, extra, postfix):
        old = self.memory.read(p, sizeof(t), extra, "update-read", t)
        new = convert(OPS[op[0]](old, arg), t)
        self.memory.write(p, pack(new, t), extra, "update-write", t)
        return old if postfix else new

    def call(self, name, args, extra):
        # Choose one consistent argument schedule for both executions. The
        # object-size operand of a fortified call is unevaluated.
        forwarded = name in RELOCATED | TESTS or name in ("lookup_compare", "transfer_copy")
        if name in FORTIFIED:
            require(len(args) == 4 and callee(args[3]) == "__builtin_object_size",
                    "unexpected fortified call")
            name = FORTIFIED[name]
            args = args[:3]
        ghost = extra or name in PROBES
        values = [None]*len(args)
        for i in (reversed(range(len(args))) if self.reverse else range(len(args))):
            arg = args[i]
            added = ghost or (name in RELOCATED | TESTS and i < len(args)-1)
            added |= name == "transfer_copy" and i == 0
            if name in ("output_fprintf", "output_fputc"):
                added |= peel(arg).get("referencedDecl", {}).get("name") == "__stdoutp"
            if name in RELOCATED and i == len(args)-1:
                address = peel(arg)
                require(address.get("opcode") == "&", "missing substituted address")
                values[i] = self.eval(address["inner"][0], added)
            elif name in ("local_guard", "local_limit") and i == len(args)-1:
                for _ in range(2):
                    require(arg.get("opcode") == "!", "expected truth conversion")
                    arg = arg["inner"][0]
                values[i] = int(bool(self.eval(arg, added)))
            else:
                values[i] = self.eval(arg, added)
        if name in self.functions:
            require((name not in self.public) == (ghost or forwarded), "unknown call projection")
            return self.invoke(name, values, ghost or forwarded)
        if name in ("memcpy", "memmove", "memcmp", "free", "calloc"):
            # These calls remain program effects inside their forwarding
            # helpers. Caller-side evaluations and addresses must still match.
            moved = (self.fn, name) in {("lookup_compare", "memcmp"),
                                        ("transfer_copy", "memmove"), ("transfer_copy", "memcpy")}
            return self.memory.library(name, values, ghost and not moved)
        return self.streams.call(name, values, ghost)
