"""Extract the nonidentical bit-vector calculations of the ordered effect traces.

Before solver simplification, abstract any shared term as a free argument.
The two undefined vector seeds are distinct. Number the remaining nodes
bottom-up. Each width and operator is checked again when emitting Lean.
"""
from collections import Counter

import z3 as z

if __package__:
    from .decode_syntax import require
else:
    from decode_syntax import require


def nodes(x, acc):
    if x not in acc:
        acc.add(x)
        for child in x.children():
            nodes(child, acc)


def abstract(left, right):
    a, b = set(), set()
    nodes(left, a)
    nodes(right, b)
    shared = a & b
    slots = {}
    program = {}

    def add(op):
        return program.setdefault(op, len(program))

    def arg(t, ident):
        require(z.is_bv(t), "unexpected value sort")
        return add(("input", t.size(), slots.setdefault(ident, len(slots))))

    def one(t):
        if t in memo:
            return memo[t]
        require(z.is_bv(t), "unexpected argument")
        if t in shared or t.decl().kind() == z.Z3_OP_UNINTERPRETED:
            i = arg(t, t)
        elif z.is_bv_value(t):
            i = add(("lit", t.size(), t.as_long()))
        else:
            i = add((str(t.decl()), t.size(), tuple(t.params()), *map(one, t.children())))
        memo[t] = i
        return i

    # Vector updates have an identical operation tree and distinct
    # undefined inputs. Abstract even repeated equal lanes separately.
    cache = {}

    def pair(x, y):
        if x.eq(y):
            i = arg(x, len(slots))
            return i, i
        if (x, y) in cache:
            return cache[x, y]
        if x.decl().kind() == z.Z3_OP_UNINTERPRETED:
            require(y.decl().kind() == z.Z3_OP_UNINTERPRETED, "expected two seeds")
            return arg(x, x), arg(y, y)
        require(x.decl().eq(y.decl()), "different update operators")
        children = [pair(u, v) for u, v in zip(x.children(), y.children(), strict=True)]
        out = tuple(add((str(x.decl()), x.size(), tuple(x.params()), *(p[i] for p in children)))
                    for i in (0, 1))
        cache[x, y] = out
        return out

    memo = {}
    if left.decl().kind() == z.Z3_OP_CONCAT and right.decl().kind() == z.Z3_OP_CONCAT:
        result = pair(left, right)
    else:
        result = one(left), one(right)
    return tuple(program), result


class Terms:
    def __init__(self):
        self.patterns = {}
        self.used = Counter()
        self.events = Counter()
        self.cache = {}
        self.paths = {}
        self.rows = {}

    def record(self, bits, left, right):
        require(len(bits) == len(left.guards) == len(right.guards), "different path shapes")
        for a, b in zip(left.guards, right.guards, strict=True):
            require(a.eq(b), "nonidentical symbolic condition")
        require(bits not in self.paths, "duplicate path")
        statements = []
        for a, b in zip(left.events, right.events, strict=True):
            require(a[0] == b[0], "different helper")
            self.events[a[0]] += 1
            args = []
            for j, (x, y) in enumerate(zip(a[1:], b[1:], strict=True)):
                if isinstance(x, (bool, int)) and isinstance(y, (bool, int)):
                    require(x == y, "different concrete argument")
                    args.append("literal "+str(int(x)))
                    continue
                require(z.is_expr(x) and z.is_expr(y) and x.sort() == y.sort(), "argument sorts")
                if not x.eq(y):
                    if (x, y) not in self.cache:
                        self.cache[x, y] = abstract(x, y)
                    template = self.cache[x, y]
                    idx = self.patterns.setdefault(template, len(self.patterns))
                    self.used[idx, a[0], j] += 1
                    args.append(f"arg{idx}")
                elif z.is_bv_value(x):
                    args.append("literal "+str(x.as_long()))
                else:
                    args.append("slot")
            statements.append((a[0], tuple(args)))
        require(statements, "empty path")
        self.paths[bits] = tuple(statements)

    def save(self, i, args):
        def tree(prefix):
            if prefix in self.paths:
                return ("leaf", self.paths.pop(prefix))
            require(any(k[:len(prefix)] == prefix for k in self.paths), "missing decision path")
            return ("test", tree(prefix+(False,)), tree(prefix+(True,)))
        self.rows.setdefault(i, {})[args] = tree(())
        require(not self.paths, "unreachable traces")


def theorem(i, template):
    program, (left, right) = template
    params, body, ops = [], [], set()
    for j, (op, w, data, *xs) in enumerate(program):
        ops.add(op)
        require(type(w) is int and 1 <= w <= 128, "invalid width")
        require(all(type(x) is int and 0 <= x < j for x in xs), "forward reference")
        refs = [f"v{x}" for x in xs]
        if op == "input":
            require(data == len(params), "parameter numbering")
            params.append(f"(x{data} : BitVec {w})")
            e = f"x{data}"
        elif op == "lit":
            require(type(data) is int and 0 <= data < 1 << w, "bad literal")
            e = str(data)
        elif op == "Extract":
            x, = xs
            hi, lo = data
            require(0 <= lo <= hi < program[x][1] and hi-lo+1 == w, "bad slice")
            e = f"v{x}.extractLsb' {lo} {w}"
        elif op == "ZeroExt":
            x, = xs
            require(list(data) == [w-program[x][1]] and w >= program[x][1], "bad extension")
            e = f"v{x}.setWidth {w}"
        elif op == "LShR":
            x, y = xs
            require(program[y][0] == "lit" and program[x][1] == program[y][1] == w, "shift count")
            e = f"v{x} >>> {program[y][2]}"
        else:
            a, b = refs
            infix = {"Concat": "++", "+": "+", "*": "*", "&": "&&&", "|": "|||"}[op]
            e = f"{a} {infix} {b}"
        body.append(f"    let v{j} : BitVec {w} := {e}")
    require(program[left][1] == program[right][1], "different output widths")
    if "*" in ops:
        proof = ["dsimp only", "rw [high]", "generalize x0.extractLsb' 31 1 = n",
                 "revert n x1", "decide +kernel"]
    elif "LShR" in ops:
        proof = ["revert x0", "decide +kernel"]
    elif "Concat" in ops:
        proof = []
        rules = ["BitVec.extractLsb'_append_eq_right"]
        for tag, width, bounds, *children in program:
            if tag != "Extract" or bounds[1] or f"h{width}" in rules:
                continue
            node = program[children[0]]
            if node[0] != "Concat" or program[node[-1]][1] == width:
                continue
            ab = program[node[-2]]
            require(ab[0] == "Concat", "unexpected trim shape")
            a, b, c = [program[n][1] for n in (ab[-2], ab[-1], node[-1])]
            require(b+c == width, "trim length")
            proof.extend([f"have h{width} (a : BitVec {a}) (b : BitVec {b}) (c : BitVec {c}) :",
                          f"    ((a ++ b) ++ c).extractLsb' 0 {width} = b ++ c := trim a b c"])
            rules.append(f"h{width}")
        proof.append("simp only ["+",".join(rules)+"]")
    elif "&" in ops:
        proof = ["simp only [full]"]
    else:
        proof = ["decide +kernel"]
    names = " ".join(f"x{j}" for j in range(len(params)))
    args = " ".join(f"(BitVec.ofNat {w} (v {idx}))" for tag, w, idx, *_ in program if tag == "input")
    head = " ".join(params)
    out = program[left][1]
    call = f"(values{i} {names})"
    return "\n".join([f"def values{i} {head} : BitVec {out} × BitVec {out} :=", *body,
                      f"    (v{left},v{right})",
                      f"theorem pair{i} {head} : {call}.1 = {call}.2 := by",
                      f"  unfold values{i}", *("  "+p for p in proof),
                      f"def arg{i} : Arg :=",
                      f"  ⟨fun (v : Inputs) =>\n      let p := values{i} {args}".rstrip(),
                      "      (p.1.toNat,p.2.toNat),",
                      f"    fun v => congrArg BitVec.toNat (pair{i} {args})⟩",
                      f"#print axioms pair{i}", ""])


def render(patterns):
    return "\n".join(["import EffectLogic", "namespace NiuePay.Effects",
                      "set_option maxRecDepth 32768", "set_option maxHeartbeats 5000000",
                      "set_option linter.unusedVariables false",
                      *(theorem(i, t) for i, t in enumerate(patterns)),
                      "end NiuePay.Effects", ""])


def tables(rows, known_ops):
    """Retain every distinct request and both successors of each symbolic test."""
    def statement(stmt):
        name, args = stmt
        require(name in known_ops, "unknown event")
        return f"(.{name},["+",".join(args)+"])"

    def emit(tree):
        if tree in visited:
            return visited[tree]
        if tree[0] == "leaf":
            head, *rest = map(statement, tree[1])
            rhs = ".leaf "+head+" ["+",".join(rest)+"]"
        else:
            rhs = f".test {emit(tree[1])} {emit(tree[2])}"
        name = f"t{i}_{len(visited)}"
        visited[tree] = name
        out.append(f"private def {name} : Tree := {rhs}")
        return name

    require(set(rows) == set(range(1, 36)), "missing routine")
    modules = {}
    for begin in range(1, 36, 5):
        out = ["import EffectObserved", "namespace NiuePay.Effects",
               "set_option maxRecDepth 16384", "set_option maxHeartbeats 4000000"]
        for i in range(begin, begin+5):
            visited = {}
            table = []
            for args, tree in sorted(rows[i].items()):
                require(all(type(x) is int and x >= 0 for x in args), "invalid request")
                table.append("(["+",".join(map(str, args))+"],"+emit(tree)+")")
            out.append(f"def table{i} : List (List Nat × Tree) := [\n  "+",\n  ".join(table)+"]")
        modules[f"EffectBlock{begin//5}"] = "\n".join(out+["end NiuePay.Effects", ""])
    out = [f"import {k}" for k in modules] + [
        "namespace NiuePay.Effects", "def entries : Nat → List (List Nat × Tree)"]
    out += [f"  | {i} => table{i}" for i in range(1, 36)]
    out += ["  | _ => []", "end NiuePay.Effects", ""]
    modules["EffectTables"] = "\n".join(out)
    return modules


def export(terms, local):
    import re
    ops = set(re.findall(r"\| (\w+)", local["EffectLogic"].split("inductive Op where")[1].split(
        "deriving DecidableEq")[0]))
    require(len(terms.patterns) == 15 and sum(terms.used.values()) == 1469,
            "changed effect differences")
    require(ops == terms.events.keys(), "changed operation set")
    return local | {"EffectObserved": render(terms.patterns)} | tables(terms.rows, ops)
