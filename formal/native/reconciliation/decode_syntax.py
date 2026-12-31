"""Restricted readers for the Arm v9.4-A instruction bodies.

Sail expressions retain bit concatenation, typed literals and matches.
C declarations, labels, short-circuit tests and jumps use their own
grammar. Neither reader executes the input or imports generated code.
"""
from functools import lru_cache
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


TOKEN = re.compile(
    r"""\s+|/\*[\s\S]*?\*/|"(?:[^"\\\n]|\\.)*"|0[bB][01]+|0x[0-9a-fA-F]+|[0-9]+|"""
    r"""'?[A-Za-z_]\w*|==|!=|<<|>>|=>|\.\.|>=|<=|&&|\|\||[!@&|(){}\[\],;=<>:.*+-]""",
    re.ASCII,
)
SAIL = {"|": 1, "&": 2, "==": 3, "!=": 3, "<": 3, ">": 3, "in": 3, "<=": 3, ">=": 3, "@": 4,
        "<<": 5, "+": 6, "-": 6, "*": 7}
C = {"||": 1, "&&": 2, "|": 3, "&": 4, "==": 5, "!=": 5, "<": 6, ">": 6, "<=": 6, ">=": 6,
     "<<": 7, ">>": 7, "+": 8, "-": 8, "*": 9}
MACROS = {"CONVERT_OF", "CREATE", "RECREATE", "COPY", "KILL", "UNDEFINED"}


class Reader:
    def __init__(self, text, c, *, indexed_targets=False):
        self.c = c
        self.indexed_targets = indexed_targets
        self.tokens = []
        self.pos = 0
        i = 0
        while i < len(text):
            m = TOKEN.match(text, i)
            require(m, f"unsupported token near {text[i:i+32]}")
            t = m[0]
            if not t.isspace() and not (t.startswith("/*") and c):
                self.tokens.append(t)
            i = m.end()
        self.tokens.append("<end>")

    def peek(self, offset=0):
        return self.tokens[self.pos + offset]

    def take(self, token=None):
        t = self.peek()
        require(t != "<end>" and (token is None or t == token),
                f"expected {token}, found {self.tokens[self.pos:self.pos+7]}")
        self.pos += 1
        return t

    def eat(self, token):
        if self.peek() != token:
            return False
        self.pos += 1
        return True

    def ident(self):
        t = self.take()
        require(re.fullmatch(r"'?[A-Za-z_]\w*", t), "bad identifier "+t)
        return t.removeprefix("'")

    def args(self, element, end=")"):
        a = []
        if not self.eat(end):
            a.append(element())
            while self.eat(","):
                a.append(element())
            self.take(end)
        return tuple(a)

    def expr(self, minimum=0):
        if self.eat("("):
            if self.eat(")"):
                x = ("lit", "0")
            else:
                x = self.expr()
                self.take(")")
        elif self.eat("!"):
            x = ("not", self.expr(10))
        elif self.eat("&"):
            x = ("ref", self.ident())
        elif self.eat("if"):
            require(not self.c, "C expression if")
            pred = self.expr()
            self.take("then")
            y = self.value_expr()
            self.take("else")
            x = ("if", pred, y, self.value_expr())
        elif self.eat("["):
            x = self.expr()
            self.take("]")
        elif self.peek()[0].isdigit():
            x = ("lit", self.take())
        elif self.peek().startswith('"'):
            x = ("string", self.take())
        elif self.eat("{"):
            x = ("set", self.args(self.expr, "}"))
        else:
            k = self.ident()
            if k in MACROS:
                self.take("(")
                k += ":" + ":".join(self.args(self.ident))
            if self.eat("("):
                x = ("call", k, self.args(self.expr))
            else:
                if self.eat("."):
                    k += "."+self.ident()
                x = ("var", k)
            if self.eat("["):
                hi = self.expr()
                lo = self.expr() if self.eat("..") else hi
                self.take("]")
                x = ("slice", x, hi, lo)
        prec = C if self.c else SAIL
        while (n := prec.get(self.peek(), -1)) >= minimum:
            # "in" starts either a finite set constraint or a let body.
            if self.peek() == "in" and (self.peek(1) != "{" or not self.peek(2)[0].isdigit()):
                break
            op = self.take()
            x = (op, x, self.expr(n+1))
        return x

    def value_expr(self):
        if self.peek() == "{":
            block = self.block()
            require(block[-1][0] == "eval", "missing block result")
            return ("block", block)
        return self.expr()

    def typed(self):
        name = self.ident()
        self.bits = None
        if self.eat(":"):
            if self.eat("{"):
                self.args(self.take, "}")
            else:
                ty = self.ident()
                if self.eat("("):
                    args = self.args(self.expr)
                    if ty == "bits":
                        self.bits, = args
        return name

    def block(self):
        self.take("{")
        out = []
        while not self.eat("}"):
            if self.c:
                out.extend(self.c_stmt())
            else:
                out.append(self.s_stmt())
                require(self.eat(";") or self.peek() == "}", "missing Sail separator")
        return tuple(out)

    def s_stmt(self):
        if self.eat("foreach"):
            self.take("(")
            variable = self.ident()
            self.take("from")
            start = self.expr()
            self.take("to")
            stop = self.expr()
            for t in ("by", "1", "in", "inc", ")"):
                self.take(t)
            return ("each", variable, start, stop, self.block())
        if self.peek() == "(" and self.peek(1) == "PSTATE":
            for t in "( PSTATE . N @ PSTATE . Z @ PSTATE . C @ PSTATE . V ) =".split():
                self.take(t)
            return ("flags", self.expr())
        if self.peek() != "if" and self.peek(1) == "[":
            target = self.expr()
            # Active recording blocks can write through nested subscripts.
            # Parse the complete target before the projection cuts that path.
            while self.indexed_targets and self.eat("["):
                hi = self.expr()
                lo = self.expr() if self.eat("..") else hi
                self.take("]")
                target = ("slice", target, hi, lo)
            self.take("=")
            return ("replace", target, self.expr())

        if self.eat("if"):
            cond = self.expr()
            self.take("then")
            yes, no = self.block(), ()
            if self.eat("else"):
                no = self.block() if self.peek() == "{" else (self.s_stmt(),)
            return ("if", cond, yes, no)
        if self.eat("match"):
            value = self.expr()
            self.take("{")
            cases = self.args(self.arm, "}")
            return ("match", value, cases)
        let = self.eat("let")
        if self.peek() == "(" and self.peek(1) == ")":
            return ("eval", self.expr())
        if self.peek(1) == "(" or (not let and self.peek(1) in ("}", ";")):
            f = self.expr()
            if self.eat("="):
                require(f[0] == "call" and "_set" in f[1], "expected setter")
                return ("eval", ("call", f[1], f[2]+(self.expr(),)))
            return ("eval", f)
        if self.eat("("):
            names = self.args(self.typed)
            self.take("=")
            rhs = self.expr()
            body = self.block() if self.eat("in") else ()
            return ("tuple", names, rhs, body)
        name = self.typed()
        self.take("=")
        width = self.bits
        val = self.expr()
        if self.execution and width and val == ("var", "undefined"):
            val = ("undef", width)
        return ("assign", name, val, let)

    def arm(self):
        if self.eat("["):
            pattern = self.args(self.ident, "]")
        else:
            pattern = self.take()
        self.take("=>")
        body = self.block() if self.peek() == "{" else (self.s_stmt(),)
        return pattern, body

    def c_stmt(self):
        if self.peek() == "{":
            return self.block()
        if self.eat("__label__"):
            self.args(self.ident, ";")
            return ()
        if self.peek(1) == ":":
            name = self.ident()
            self.take(":")
            self.take(";")
            return (("label", name),)
        if self.eat("if"):
            self.take("(")
            cond = self.expr()
            self.take(")")
            yes = self.c_stmt()
            no = self.c_stmt() if self.eat("else") else ()
            return (("if", cond, yes, no),)
        if self.eat("goto"):
            out = ("goto", self.ident())
        elif self.eat("return"):
            out = ("return", self.expr())
        elif self.peek() in ("enum", "struct", "unit", "uint64_t", "sbits", "fbits", "int64_t", "bool",
                              "sail_int", "lbits", "sail_string"):
            ty = self.take()
            if ty in ("enum", "struct"):
                ty += ":"+self.ident()
            out = ("declare", self.ident(), ty)
        else:
            left = self.expr()
            if self.eat("="):
                require(left[0] == "var", "nonlocal C assignment")
                out = ("assign", left[1], self.expr(), False)
            else:
                out = ("eval", left)
        self.take(";")
        return (out,)

    def signature(self):
        if self.c:
            self.take("unit")
        else:
            self.take("function")
        name = self.ident()
        self.take("(")

        def argument():
            if self.c:
                if name.startswith("zexecute_"):
                    kind = self.take()
                    if kind in ("enum", "struct"):
                        self.ident()
                    else:
                        require(kind in ("int64_t", "uint64_t", "bool", "sbits", "lbits", "sail_int"),
                                "unsupported argument type "+kind)
                else:
                    self.take("uint64_t")
            return self.ident()

        self.execution = name.startswith("execute_")
        params = self.args(argument)
        if not self.c:
            self.take("=")
        body = self.block()
        require(self.peek() == "<end>", "unconsumed function text")
        require(len(params) == len(set(params)), "repeated parameter")
        return name, params, body


def flatten(body):
    """Lower structured C ifs to forward relative edges beside the existing gotos."""
    ins = []
    labels = {}
    def block(stmts):
        for s in stmts:
            if s[0] == "if":
                i = len(ins)
                ins.append(None)
                block(s[2])
                j = len(ins)
                ins.append(None)
                ins[i] = ("test", s[1], len(ins))
                block(s[3])
                ins[j] = ("jump", len(ins))
            elif s[0] == "label":
                require(s[1] not in labels, "duplicate C label")
                labels[s[1]] = len(ins)
            else:
                ins.append(s)
    block(body)
    for i, s in enumerate(ins):
        if s[0] == "goto":
            dest = labels.get(s[1], -1)
            require(dest > i or (0 <= dest < i and s[1].startswith("for_start_")),
                    "invalid C destination")
            ins[i] = ("jump", dest)
    return tuple(ins)


@lru_cache(maxsize=160)
def parse(text, c):
    name, params, body = Reader(text, c).signature()
    return name, params, flatten(body) if c else body
