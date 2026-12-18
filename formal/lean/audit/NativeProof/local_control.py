"""Project scalar control alongside the descriptor operands of the pinned helpers.

Explore the finite input space to construct a single tree. Only a guard
can split it. A missing arm remains blocked. Lean runs the tree with
fresh registers and checks that no well-formed input can get stuck.
"""
import re

import header_capture
from retry_c import require

# Enumeration order preserves the existing five LocalAssign path indices.
# The third component is absent when there is no call to mk_vec_grow.
INPUTS = ((False, False, None), (True, False, False), (True, False, True),
          (True, True, None), (False, True, None))

# Distinguish the harness hit check from each use of the search tag.
SITES = {
    ("main", "insert"): (1, "insert"),
    ("mk_fn22", "(v6).tag"): (2, "tag 2206"),
    ("mk_fn24", "(v5).tag"): (3, "tag 2405"),
    ("mk_fn28", "v4"): (4, "load 2804"),
    ("mk_fn29", "(v5).tag == UINT32_C(1)"): (5, "one 2905"),
    ("mk_fn29", "(v5).tag == UINT32_C(0)"): (5, "neg 2905"),  # inverted control
    ("mk_fn22", "v18"): (6, "load 2218"),
    ("main", "!error && r.u.v0.f0.tag"): (7, "whenOk 2 3"),
    ("main", "!error"): (8, "neg 2"),
    ("main", "old.tag"): (9, "tag 1"),
    ("main", "!insert"): (10, "remove"),
    ("main", "hit"): (11, "hit"),
}
SEARCH = {"mk_fn22": "mk_fn27(&((*v0).f0.data[v5]), &(v1))",
          "mk_fn24": "mk_fn27(&((*v0).f0.data[v4]), &((*v1)))"}
CALLS = {
    "mk_fn22": ("main", r"mk_fn22\(&table, key, (?:value|key\.f0)\)"),
    "mk_fn24": ("main", r"mk_fn24\(&table, &key\)"),
    "mk_fn29": ("mk_fn22", r"mk_fn29\(&\(\(\*v0\)\.f0\.data\[v14\]\), v15\)"),
    "mk_fn28": ("mk_fn29", r"mk_fn28\(&\(\(\*v0\)\), v1\)"),
}
TRACKED = {"uint8_t", "uint32_t", "mk_opt_uint64_t", "mk_e8", "mk_e9", "mk_opt_mk_vec_uint8_t"}


def register(fn, name):
    # Slot zero of each helper is its return. The helper numbers are
    # disjoint, and no covered helper has more than one invocation.
    if fn == "main":
        reg = {"old": 1, "error": 2, "r": 3}.get(name)
        require(reg, f"unknown caller register {name}")
        return reg
    require(fn in CALLS, f"unbound scalar in {fn}")
    base = int(fn[5:])*100
    if name == "return":
        return base
    if (fn, name) == ("mk_fn28", "ok"):
        return base + 99
    require(re.fullmatch(r"v[1-9]\d?", name) and name != "v99", f"unknown register {fn}.{name}")
    return base + int(name[1:])


def operand(fn, ty, rhs):
    if rhs in ("0", "1") and ty in ("uint8_t", "uint32_t"):
        return "bit " + ("true" if rhs == "1" else "false")
    if rhs == SEARCH.get(fn) and ty == "mk_opt_uint64_t":
        return "search"
    if fn == "main" and (ty, rhs) == ("uint32_t", "r.tag"):
        return "tag 3"
    if fn == "main" and (ty, rhs) == ("mk_opt_mk_vec_uint8_t", "r.u.v0.f0"):
        return "payload 3"
    if ty == "mk_opt_mk_vec_uint8_t":
        if rhs in ("{0}", "(mk_opt_mk_vec_uint8_t){0}"):
            return "bit false"
        if re.fullmatch(r"\(mk_opt_mk_vec_uint8_t\)\{ \.tag = 1, \.value = \w+ \}", rhs):
            return "bit true"
    if ty == "mk_e8":
        ok = re.fullmatch(r"\(mk_e8\)\{ \.tag = UINT32_C\(0\), \.u = \{ \.v0 = \{ (\w+) \} \} \}", rhs)
        if ok:
            return f"wrap {register(fn, ok[1])}"
        if rhs == "(mk_e8){ .tag = UINT32_C(1), .u = { .v1 = { v19 } } }":
            return "bit true"
    if ty == "mk_e9":
        if rhs == "(mk_e9){ .tag = UINT32_C(1), .u = { .v1 = { v5 } } }":
            return "bit true"
        if rhs == "(mk_e9){ .tag = UINT32_C(0), .u = { .v0 = { (mk_unit){0} } } }":
            return "bit false"
    negated = re.fullmatch(r"!\((v\d+)\)", rhs)
    if ty == "uint8_t" and negated:
        return f"neg {register(fn, negated[1])}"
    for callee, (parent, invocation) in CALLS.items():
        if fn == parent and re.fullmatch(invocation, rhs):
            return f"load {register(callee, 'return')}"
    return f"load {register(fn, rhs)}"


class Control:
    def __init__(self, insert, hit, ok):
        self.insert, self.hit, self.ok = insert, hit, ok
        self.regs = {}
        self.steps = []
        self.order = []
        self.searched = self.reserved = False

    def evaluate(self, expr):
        # A pair holds the outer tag and an optional inner option tag.
        # On the error arm there is no readable inner union member.
        op, *args = expr.split()
        if op == "bit":
            return args[0] == "true", None
        if op in ("insert", "remove", "hit"):
            return {"insert": self.insert, "remove": not self.insert, "hit": self.hit}[op], None
        if op == "search":
            require(not self.searched, "repeated search")
            self.searched = True
            return self.hit, None
        if op == "grow":
            require(self.searched and not self.reserved and self.ok is not None, "unexpected reservation")
            self.reserved = True
            return self.ok, None
        i = int(args[0])
        require(i in self.regs, f"uninitialized control register {i}")
        tag, inner = self.regs[i]
        if op == "load":
            return tag, inner
        if op in ("tag", "one"):
            return tag, None
        if op == "neg":
            return not tag, None
        if op == "wrap":
            return False, tag
        if op == "whenOk":
            if tag:
                return False, None
            return self.evaluate("payload " + args[1])
        require(op == "payload" and not tag and inner is not None, "invalid union access")
        return inner, None

    def put(self, dest, expr):
        self.regs[dest] = self.evaluate(expr)
        self.steps.append((f"put {dest} (.{expr})", None))

    def assign(self, fn, name, ty, rhs, types):
        if ty not in TRACKED:
            return
        # A register can still hold a value after its C block closes.
        # Look up the declaration at the use, including the operand of !.
        local = rhs[2:-1] if rhs.startswith("!(") and rhs.endswith(")") else rhs
        if local.isidentifier():
            require(local in types, f"unavailable scalar {fn}.{local}")
            require(types[local] == ty, f"incorrect scalar type for {fn}.{local}")
        self.put(register(fn, name), operand(fn, ty, rhs))

    def reserve(self, fn, line):
        require(fn == "mk_fn28" and line == header_capture.RESERVE.strip(), "unexpected growth operand")
        self.put(register(fn, "ok"), "grow")

    def test(self, fn, condition):
        if condition == "row <= ROWS" and fn.startswith("mk_drop_"):
            return True  # Direct-call observations stop before table destruction.
        require((fn, condition) in SITES, f"unknown guard in {fn}")
        site, expr = SITES[fn, condition]
        outcome, _ = self.evaluate(expr)
        self.steps.append((f"branch {site} (.{expr})", outcome))
        self.order.append((site, int(outcome)))
        return outcome

    def sample(self, instruction):
        self.order.append((0, instruction[0]))
        self.steps.append((f"sample {instruction!r}", None))

    def finish(self):
        require(self.searched and self.reserved == (self.ok is not None), "wrong control input consumption")
        require(self.regs[1][0] == self.hit, "incorrect caller tag")


def tree(traces, depth=0):
    """Join common prefixes. Missing successors must fail in the replay."""
    if not traces:
        return ".blocked"
    if not traces[0]:
        require(len(traces) == 1, "ambiguous terminal")
        return ".finish"
    head = traces[0][0][0]
    require(all(t and t[0][0] == head for t in traces), "control split without a guard")
    line = f"(.{head}"
    pad = "\n" + "  " * (depth+1)
    if traces[0][0][1] is None:
        return line + pad + tree([t[1:] for t in traces], depth) + ")"
    for take in (True, False):
        line += pad + tree([t[1:] for t in traces if t[0][1] is take], depth+1)
    return line + ")"
