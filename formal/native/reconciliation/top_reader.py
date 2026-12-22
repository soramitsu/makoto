"""Read the Arm fetch wrappers and their Sail 0.19 C control-flow graphs.

The two front ends share only a restricted expression grammar. The C input
has explicit labels and forward exception edges. The source has lexical
handlers with non-recursive catch arms.
"""
from dataclasses import dataclass
import re

from decode_syntax import Reader, flatten, require


PROCS = {
    "step_model": "step",
    "__TopLevel": "top",
    "__CycleEnd": "cycle",
    "__InstructionExecute": "instruction",
    "__CheckForEmulatorTermination": "termination",
    "__FetchInstr": "fetch",
    "__DefaultCond": "condition",
    "__SetThisInstrDetails": "details",
    "__DecodeExecute": "decode",
    "__TryDecodeExecute": "attempt",
    "ExecuteA64": "a64",
    "ExecuteA32": "a32",
    "ExecuteT16": "t16",
    "ExecuteT32__1": "t32",
}

PAIR = "ztuple_z8z5enumz0zz__InstrEnczCz0z5bv32z9"
TAG = ("var", "exceptionTag")
PAYLOAD = ("var", "exceptionPayload")
BAD = ("var", "currentException")
UNIT = ("lit", "0")
SRETURN = ("return", UNIT)


class ControlReader(Reader):
    execution = False

    def __init__(self, text, c):
        if not c:
            text = re.sub(r"//[^\n]*", "", text)
        super().__init__(text, c)
        self.local_labels = set()
        # Keep generated pointer accesses distinct from all actual identifiers.
        require(not set(self.tokens).intersection({
            "exceptionTag", "exceptionPayload", "currentException", "minusOne", "magicValue"
        }), "reserved access name")
        patterns = {
            ("-", "1"): "minusOne",
            ("(", "*", "current_exception", ")", ".", "variants", ".", "zError_SError"): "exceptionPayload",
            ("(", "*", "current_exception", ")", ".", "kind"): "exceptionTag",
            ("(", "*", "current_exception", ")"): "currentException",
            ("z__emulator_termination_opcode", ".", "variants", ".", "zSomezIbzK"): "magicValue",
        }
        ts = []
        i = 0
        while i < len(self.tokens):
            for before, after in patterns.items():
                if tuple(self.tokens[i:i+len(before)]) == before:
                    ts.append(after)
                    i += len(before)
                    break
            else:
                ts.append(self.tokens[i])
                i += 1
        self.tokens = ts

    def expect(self, words):
        for t in words.split():
            self.take(t)

    def c_stmt(self):
        if self.eat("__label__"):
            for name in self.args(self.ident, ";"):
                require(name not in self.local_labels, "duplicate local label")
                self.local_labels.add(name)
            return ()
        if self.peek() == "struct" and self.peek(1) == PAIR and self.peek(3) == "=":
            self.take()
            self.take()
            name = self.ident()
            self.expect("= { . ztup0 =")
            first = self.expr()
            self.expect(", . ztup1 =")
            second = self.expr()
            self.expect("} ;")
            return (("declare", name, "struct:"+PAIR),
                    ("assign", name, ("pair", first, second), False))
        if self.peek(1) == ":":
            require(self.peek() in self.local_labels, "undeclared label")
        return super().c_stmt()

    def s_stmt(self):
        if self.eat("try"):
            body = self.block()
            self.expect("catch {")
            return ("try", body, self.args(self.catch, "}"))
        if self.eat("match"):
            match = self.expr()
            self.take("{")
            return ("match", match, self.args(self.arm, "}"))
        if self.eat("EDSCR_write"):
            self.expect("( ) = [ EDSCR_read ( ) with PipeAdv = 0b1 ]")
            return ("eval", ("call", "EDSCR_write", (
                ("call", "withPipe", (("call", "EDSCR_read", ()), ("lit", "1"))),)))
        if self.eat("_PC"):
            self.expect("= ( _PC + DIV ( ThisInstrLength ( ) , 8 ) ) [ 63 .. 0 ]")
            return ("advance",)
        if self.peek(1) == ".":
            lhs = self.expr()
            require(lhs[0] == "var", "invalid field assignment")
            self.take("=")
            return ("assign", lhs[1], self.expr(), False)
        if self.eat("return"):
            self.take("(")
            if self.eat("("):
                a = self.expr()
                self.take(",")
                val = ("pair", a, self.expr())
                self.take(")")
            else:
                val = UNIT if self.peek() == ")" else self.expr()
            self.take(")")
            return ("return", val)
        if self.eat("throw"):
            self.take("(")
            exn = self.ident()
            self.take(")")
            return ("throw", exn)
        if self.eat("exit"):
            self.expect("( )")
            return ("exit",)
        if self.eat("print"):
            self.expect("(")
            lead = self.take()
            self.expect("+ + bits_str ( magic ) + +")
            tail = self.take()
            self.take(")")
            return ("print", lead, ("var", "magic"), tail)
        return super().s_stmt()

    def catch(self):
        name = self.ident()
        bindings = ()
        if self.eat("if"):
            bindings = ((name, BAD),)
            pred = self.expr()
        elif name in ("Error_SError", "Error_ExceptionTaken"):
            self.take("(")
            if name == "Error_SError":
                bindings = ((self.ident(), PAYLOAD),)
            self.take(")")
            pred = ("==", TAG, ("var", name))
        else:
            bindings = ((name, BAD),)
            pred = None
        self.take("=>")
        body = self.block() if self.peek() == "{" else (self.s_stmt(),)
        return bindings, pred, body

    def arm(self):
        if self.eat("Some"):
            self.expect("( magic ) =>")
            return "Some", (self.s_stmt(),)
        if self.eat("None"):
            self.expect("( ) =>")
            return "None", (self.s_stmt(),)
        return super().arm()

    def c_head(self):
        def kind():
            a = self.ident()
            if a in ("enum", "struct"):
                a += " " + self.ident()
            if self.eat("*"):
                a += "*"
            return a

        result = kind()
        name = self.ident()
        self.take("(")
        params = self.args(lambda: (kind(), self.ident()))
        return result, name, params

    def s_head(self):
        self.take("function")
        name = self.ident()
        params = self.args(self.ident) if self.eat("(") else (self.ident(),)
        self.take("=")
        return name, params


@dataclass(frozen=True)
class Function:
    name: str
    c: bool
    parameters: tuple
    instructions: tuple
    entry: int


def source_graph(name, body):
    """Compile handlers using the outer exception destination on each arm."""
    graph = []

    def add(s):
        graph.append(s)
        return len(graph)-1

    def seq(stmts, normal, thrown):
        k = normal
        for s in reversed(stmts):
            if s[0] == "if":
                k = add(("branch", s[1], seq(s[2], k, thrown), seq(s[3], k, thrown), thrown))
            elif s[0] == "try":
                other = thrown
                if name == "__InstructionExecute":
                    other = add(("unmatched", thrown))
                for i, (bindings, cond, arm) in reversed(list(enumerate(s[2]))):
                    dest = seq(arm, k, thrown)
                    if cond is None:
                        require(i == len(s[2])-1, "unreachable catch arm")
                        other = dest
                    else:
                        other = add(("branch", cond, dest, other, thrown))
                    for var, val in bindings:
                        other = add(("assign", var, val, False, other, thrown))
                k = seq(s[1], k, other)
            elif s[0] == "match":
                keys = [p for p, _ in s[2]]
                require(keys in (["__A64", "__A32", "__T16", "__T32"],
                                 ["__A32", "__T16", "__T32", "_"], ["Some", "None"]),
                        "incomplete match")
                fallback = seq(s[2][-1][1], k, thrown)
                for pat, arm in reversed(s[2][:-1]):
                    take = seq(arm, k, thrown)
                    if pat == "Some":
                        require(s[1] == ("var", "__emulator_termination_opcode"), "option")
                        take = add(("assign", "magic", ("var", "magicValue"), False, take, thrown))
                        pred = ("var", "opcodePresent")
                    else:
                        pred = ("==", s[1], ("var", pat))
                    fallback = add(("branch", pred, take, fallback, thrown))
                k = fallback
            else:
                k = add((*s, k, thrown))
        return k

    entry = seq(body, add(SRETURN), add(("propagate",)))
    return tuple(graph), entry


def parse(name, text, c, signature=None):
    reader = ControlReader(text, c)
    if c:
        result, actual, typed = reader.c_head()
        require(signature == (result, tuple(kind for kind, _ in typed)), "changed ABI "+name)
        params = tuple(arg for kind, arg in typed if kind != "unit")
    else:
        actual, params = reader.s_head()
    require(actual == ("z" if c else "")+name, "wrong definition")
    require(len(set(params)) == len(params), "duplicate argument")
    body = reader.block()
    require(reader.peek() == "<end>", "trailing content "+name)
    if c:
        code = flatten(body)
        require(all(s[0] != "jump" or s[1] > i for i, s in enumerate(code)), "backwards goto")
        return Function(name, c, params, code, 0)
    code, entry = source_graph(name, body)
    return Function(name, c, params, code, entry)

