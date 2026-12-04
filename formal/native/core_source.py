"""Symbolic execution of the bounded Core fragment used by Norito."""

from dataclasses import dataclass

from core_expr import Term, Unsupported, boolean, num
from core_memory import (
    OptionalInput,
    OptionalReturn,
    ResultPointer,
    Slice,
    Some,
    StructReturn,
    store_result,
)

WIDTHS = {"U8": 8, "U16": 16, "U32": 32, "U64": 64, "Usize": 64, "I8": 8, "I16": 16, "I32": 32, "I64": 64}


def width(ty):
    if ty == "Bool" or ty == "Unit":
        return 1
    if isinstance(ty, dict):
        if "Int" in ty and ty["Int"] in WIDTHS:
            return WIDTHS[ty["Int"]]
        if "Enum" in ty:
            return 32
    raise Unsupported(f"non-scalar {ty}")


@dataclass
class Object:
    """Scalar fields keyed by ABI byte offset. Padding and arrays are inaccessible."""

    fields: dict
    offsets: list


def object_size(core, ty):
    if isinstance(ty, dict) and "Array" in ty:
        elem, count = ty["Array"]
        size, align = object_size(core, elem)
        return count * size, align
    size = max(1, width(ty) // 8)
    return size, size


def narrow_argument_domain(terms, register, value):
    # C emission uses uint8_t / uint16_t for the bits of both signed and
    # unsigned Makoto integers. Darwin callers zero-extend to Wn. The high
    # half of Xn remains unconstrained, and source arithmetic applies its own signedness.
    return terms.op(terms.resize(register, 32), "==", terms.resize(value, 32))


def inputs(core, fn, t):
    vals, regs = {}, {}
    domain = boolean(True)
    next_register = 0
    for arg in (p for p in fn["params"] if p["mode"] != "Ghost"):
        i = next_register
        next_register += 1
        if i >= 8:
            raise Unsupported("stack argument")
        mode, loc = arg["mode"], arg["local"]
        ty = fn["locals"][loc]["ty"]
        if ty == {"Slice": {"Int": "U8"}} and mode in ("Ref", "RefMut"):
            if -1 in regs:
                raise Unsupported("multiple slice buffers")
            vals[loc] = regs[i] = regs[-1] = Slice(t.var(f"a{i}len", 64), mode == "RefMut")
            continue
        if isinstance(ty, dict) and "Struct" in ty and mode == "RefMut":
            if -5 in regs:
                raise Unsupported("multiple mutable records")
            layout = StructReturn(core, ty)
            regs[-5] = (loc, layout)
            regs[i] = ResultPointer()
            regs[-2] = tuple(t.var(f"recordPadding{j}", 8) for j in range(layout.size))
            fields = []
            for j, (offset, size, bits) in enumerate(layout.fields):
                value = t.var(f"a{i}field{j}", bits)
                field = core["types"][ty["Struct"]]["Struct"]["fields"][j]["ty"]
                if isinstance(field, dict) and "Enum" in field:
                    count = len(core["types"][field["Enum"]]["Enum"]["variants"])
                    domain = t.both(domain, t.op(value, "<", num(count, bits)))
                fields.append(value)
                store_result(t, regs, i, offset, t.resize(value, size * 8))
            vals[loc] = tuple(fields)
            continue
        if ty == {"Option": {"Int": "Usize"}} and mode == "Value":
            if i + 1 >= 8:
                raise Unsupported("stack Option argument")
            next_register += 1
            regs[i] = t.var(f"a{i}", 64)
            regs[i + 1] = t.var(f"a{i + 1}", 64)
            tag = t.resize(regs[i], 8)
            domain = t.both(domain, t.op(tag, "<=", num(1, 8)))
            vals[loc] = OptionalInput(t.truth(tag), regs[i + 1])
            continue
        if isinstance(ty, dict) and "Struct" in ty and mode in ("Value", "Ref"):
            fields, offsets, pos, largest = {}, [], 0, 1
            for j, field in enumerate(core["types"][ty["Struct"]]["Struct"]["fields"]):
                ft = field["ty"]
                size, align = object_size(core, ft)
                pos = (pos + align - 1) // align * align
                offsets.append(pos)
                if not (isinstance(ft, dict) and "Array" in ft):
                    bits = width(ft)
                    fields[pos] = t.var(f"a{i}field{j}", bits)
                pos += size
                largest = max(largest, align)
            if mode == "Value" and (pos + largest - 1) // largest * largest <= 16:
                raise Unsupported("small aggregate register ABI")
            vals[loc] = regs[i] = Object(fields, offsets)
            continue
        if mode != "Value":
            raise Unsupported("non-scalar parameter")
        bits = width(ty)
        reg = t.var(f"a{i}", 64)
        val = t.resize(reg, bits)
        if bits < 32:
            domain = t.both(domain, narrow_argument_domain(t, reg, val))
        if isinstance(ty, dict) and "Enum" in ty:
            count = len(core["types"][ty["Enum"]]["Enum"]["variants"])
            domain = t.both(domain, t.op(val, "<", num(count, bits)))
        vals[loc], regs[i] = val, reg
    return vals, regs, domain


class Core:
    def __init__(self, core, terms, calls=None):
        self.calls = calls
        self.core = core
        self.t = terms
        self.unfinished = boolean(False)

    def run(self, fid, values, start, capture=False, observe_unit=False, observe_record=None):
        fn = self.core["fns"][fid]
        if not isinstance(fn["body"], list):
            raise Unsupported("intrinsic")
        opt = (
            OptionalReturn(self.core, fn["ret"])
            if isinstance(fn["ret"], dict) and "Option" in fn["ret"]
            else None
        )
        aggregate = (
            StructReturn(self.core, fn["ret"])
            if isinstance(fn["ret"], dict) and "Struct" in fn["ret"]
            else None
        )
        ret_width = opt.width if opt else aggregate.width if aggregate else width(fn["ret"])
        answers = []
        t = self.t

        def operand(o, env):
            kind, data = next(iter(o.items()))
            if kind in ("Copy", "Move"):
                return env[data]
            if kind != "Const":
                raise Unsupported(kind)
            if "Bool" in data:
                return num(int(data["Bool"]), 1)
            if "Int" in data:
                return num(int(data["Int"]["value"]), WIDTHS[data["Int"]["ty"]])
            raise Unsupported("constant")

        def signed_operand(o):
            kind, data = next(iter(o.items()))
            if kind in ("Copy", "Move"):
                ty = fn["locals"][data]["ty"]
                return isinstance(ty, dict) and str(ty.get("Int", "")).startswith("I")
            return kind == "Const" and "Int" in data and data["Int"]["ty"].startswith("I")

        def expr(rv, env, live):
            if rv == "None":
                return None, live
            if not isinstance(rv, dict):
                raise Unsupported(str(rv))
            k, v = next(iter(rv.items()))
            if k in ("Use", "Coerce"):
                return operand(v, env), live
            if k == "Len" and not v["proj"] and isinstance(env[v["local"]], Slice):
                return env[v["local"]].length, live
            if k == "Some":
                return Some(operand(v, env)), live
            if k == "Struct":
                return tuple(operand(o, env) for o in v["fields"]), live
            if k == "Load":
                val = env[v["local"]]
                for idx in v["proj"]:
                    if isinstance(val, Object) and "Field" in idx:
                        val = val.fields[val.offsets[idx["Field"]]]
                    elif isinstance(val, Slice) and "Index" in idx:
                        val = val.read(t, env[idx["Index"]])
                    elif isinstance(val, tuple) and "Field" in idx:
                        val = val[idx["Field"]]
                    elif isinstance(val, tuple) and "Index" in idx:
                        ix = env[idx["Index"]]
                        result = val[0]
                        for j, item in enumerate(val[1:], 1):
                            result = t.select(t.op(ix, "==", num(j, ix.width)), item, result)
                        val = result
                    else:
                        raise Unsupported("load projection")
                return val, live
            if k == "Array":
                return tuple(operand(o, env) for o in v), live
            if k == "Variant":
                return num(v["index"], 32), live
            if k == "Unary":
                a = operand(v["arg"], env)
                if v["op"] in ("Not", "BitNot"):
                    return t.bind(f"~~~{a.name}", a.width), live
                raise Unsupported(v["op"])
            if k == "Cast":
                a = operand(v["arg"], env)
                sa, sd = signed_operand(v["arg"]), v["to"].startswith("I")
                out = t.extend(a, WIDTHS[v["to"]], sa)
                if not v["wrapping"] and (out.width < a.width or sa != sd):
                    common = max(a.width, out.width) + 1
                    live = t.both(live, t.op(t.extend(a, common, sa), "==", t.extend(out, common, sd)))
                return out, live
            if k != "Binary":
                raise Unsupported(k)
            a, b = operand(v["lhs"], env), operand(v["rhs"], env)
            op = v["op"]
            if op in ("Eq", "Ne", "Lt", "Le", "Gt", "Ge"):
                sym = {"Eq": "==", "Ne": "!=", "Lt": "<", "Le": "<=", "Gt": ">", "Ge": ">="}[op]
                if signed_operand(v["lhs"]) and op not in ("Eq", "Ne"):
                    high = num(1 << (a.width - 1), a.width)
                    a, b = t.op(a, "^^^", high), t.op(b, "^^^", high)
                return t.to_bit(t.op(a, sym, b)), live
            if signed_operand(v["lhs"]) and op not in (
                "AddWrap",
                "SubWrap",
                "MulWrap",
                "BitAnd",
                "BitOr",
                "BitXor",
            ):
                raise Unsupported("signed arithmetic: " + op)
            if op in ("Shr", "Shl", "ShlWrap"):
                live = t.both(live, t.op(b, "<", num(a.width, b.width)))
                amount = t.resize(b, a.width)
                shifted = t.op(a, ">>>" if op == "Shr" else "<<<", amount)
                if op == "Shl":
                    live = t.both(live, t.op(t.op(shifted, ">>>", amount), "==", a))
                return shifted, live
            sym = {
                "Add": "+",
                "Sub": "-",
                "Mul": "*",
                "AddWrap": "+",
                "SubWrap": "-",
                "MulWrap": "*",
                "BitAnd": "&&&",
                "BitOr": "|||",
                "BitXor": "^^^",
            }.get(op)
            if not sym:
                raise Unsupported(op)
            out = t.op(a, sym, b)
            if op == "Sub":
                live = t.both(live, t.op(a, ">=", b))
            elif op == "Add":
                live = t.both(live, t.op(out, ">=", a))
            elif op == "Mul":
                wide = a.width * 2
                exact = t.op(t.resize(a, wide), sym, t.resize(b, wide))
                live = t.both(live, t.op(exact, "==", t.resize(out, wide)))
            return out, live

        def steps(stmts, states):
            for stmt in stmts:
                next_states = []
                k, v = next(iter(stmt["kind"].items()))
                for env, live in states:
                    if live.literal == 0:
                        continue
                    if k == "Let":
                        env[v["dst"]], live = expr(v["rv"], env, live)
                    elif k == "Assign" and not v["place"]["proj"]:
                        env[v["place"]["local"]] = operand(v["src"], env)
                    elif k == "Assign" and len(v["place"]["proj"]) == 1:
                        loc = v["place"]["local"]
                        proj = v["place"]["proj"][0]
                        if isinstance(env[loc], tuple) and "Field" in proj:
                            record = list(env[loc])
                            record[proj["Field"]] = operand(v["src"], env)
                            env[loc] = tuple(record)
                            next_states.append((env, live))
                            continue
                        if not isinstance(env[loc], Slice) or "Index" not in proj:
                            raise Unsupported("store projection")
                        env[loc] = env[loc].write(env[proj["Index"]], operand(v["src"], env))
                    elif k == "BoundsCheck" and not v["place"]["proj"]:
                        ix = operand(v["index"], env)
                        array = env[v["place"]["local"]]
                        if isinstance(array, Slice):
                            length = array.length
                        elif isinstance(array, tuple):
                            length = num(len(array), ix.width)
                        else:
                            raise Unsupported("non-array bounds")
                        live = t.both(live, t.op(ix, "<", length))
                        env[v["dst"]] = ix
                    elif k == "Ghost":
                        pass
                    elif k == "If":
                        cond = t.truth(operand(v["cond"], env))
                        for guard, arm in [(cond, "then_block"), (t.no(cond), "else_block")]:
                            next_states.extend(steps(v[arm], [(env.copy(), t.both(live, guard))]))
                        continue
                    elif k == "Switch":
                        val = operand(v["scrutinee"], env)
                        for arm in v["arms"]:
                            pat = arm["pattern"]
                            branch_env = env.copy()
                            if pat == "Wildcard":
                                cond = boolean(True)
                            elif pat == "None":
                                cond = (
                                    t.no(val.present)
                                    if isinstance(val, OptionalInput)
                                    else boolean(val is None)
                                )
                            elif "Some" in pat:
                                cond = (
                                    val.present
                                    if isinstance(val, OptionalInput)
                                    else boolean(isinstance(val, Some))
                                )
                                if isinstance(val, (Some, OptionalInput)) and pat["Some"] is not None:
                                    branch_env[pat["Some"]] = val.value
                            elif "Variant" in pat or "Int" in pat:
                                number = next(iter(pat.values()))
                                cond = t.op(val, "==", num(int(number), val.width))
                            else:
                                raise Unsupported("switch pattern")
                            next_states.extend(steps(arm["body"], [(branch_env, t.both(live, cond))]))
                            live = t.both(live, t.no(cond))
                        self.unfinished = t.either(self.unfinished, live)
                        continue
                    elif k == "Call":
                        cid = v["callee"]["Fn"]
                        callee = self.core["fns"][cid]
                        params = [p for p in callee["params"] if p["mode"] != "Ghost"]
                        if len(params) != len(v["args"]):
                            raise Unsupported("call ABI")
                        callees, writes = {}, {}
                        for param, arg in zip(params, v["args"]):
                            loc, mode = param["local"], param["mode"]
                            if mode == "Value" and "Value" in arg:
                                callees[loc] = operand(arg["Value"], env)
                            elif mode in ("RefMut", "Ref"):
                                place = arg["Mut" if mode == "RefMut" else "Shared"]
                                if place["proj"]:
                                    raise Unsupported("projected loan")
                                root = place["local"]
                                callees[loc] = env[root]
                                if mode == "RefMut":
                                    writes[loc] = root
                            else:
                                raise Unsupported("call mode")
                        if self.calls is not None and cid in self.calls.names:
                            next_states.extend(
                                self.calls.core_call(cid, callees, writes, v["dst"], env, live)
                            )
                            continue
                        # Aggregate return values must keep their Core variant and fields
                        # when the optimizer inlines a read-only callee.
                        ret = callee["ret"]
                        if writes or isinstance(ret, dict) and ("Option" in ret or "Struct" in ret):
                            paths = self.run(cid, callees, live, capture=True)
                            for path, answer, finished in paths:
                                after = env.copy()
                                for loc, root in writes.items():
                                    after[root] = finished[loc]
                                if v["dst"] is not None:
                                    after[v["dst"]] = answer
                                next_states.append((after, path))
                            continue
                        paths = self.run(cid, callees, live)
                        live, env[v["dst"]] = t.outcomes(paths, width(callee["ret"]))
                    elif k == "While":
                        # A live edge after this bound must be proved unreachable.
                        heads = [(env, live)]
                        for j in range(11):
                            again = []
                            for e, g in steps(v["head"], heads):
                                c = t.truth(operand(v["cond"], e))
                                next_states.append((e.copy(), t.both(g, t.no(c))))
                                again.append((e, t.both(g, c)))
                            if j < 10:
                                heads = steps(v["body"], again)
                            else:
                                for _, g in again:
                                    self.unfinished = t.either(self.unfinished, g)
                        continue
                    elif k == "Return":
                        ans = operand(v["value"], env) if v["value"] is not None else num(0, ret_width)
                        if capture:
                            answers.append((live, ans, env))
                            continue
                        if opt:
                            memories = [x for x in env.values() if isinstance(x, Slice)]
                            if len(memories) != 1:
                                raise Unsupported("observable buffer")
                            ans = opt.source(t, ans, memories[0])
                        if aggregate:
                            ans = aggregate.source(t, ans)
                        if observe_record:
                            loc, layout = observe_record
                            state = layout.source(t, env[loc])
                            ans = (
                                t.bind(f"{ans.name} ++ {state.name}", ans.width + state.width)
                                if aggregate
                                else state
                            )
                        if observe_unit:
                            if fn["ret"] != "Unit" and not aggregate:
                                raise Unsupported("unexpected mutable scalar return")
                            memories = [x for x in env.values() if isinstance(x, Slice)]
                            if len(memories) != 1:
                                raise Unsupported("mutable unit return buffer")
                            byte = memories[0].read(t, t.var("observe", 64))
                            ans = (
                                t.bind(f"{ans.name} ++ {byte.name}", ans.width + 8)
                                if observe_record or aggregate
                                else byte
                            )
                        answers.append((live, ans))
                        continue
                    else:
                        raise Unsupported(f"Core statement {k}")
                    next_states.append((env, live))
                states = next_states
            return states

        residue = steps(fn["body"], [(values.copy(), start)])
        for _, live in residue:
            self.unfinished = t.either(self.unfinished, live)
        return answers


def contract_domain(fn, terms, values, abi):
    """Interpret unsigned argument-order predicates without truncating mathematical literals."""

    abstract_predicates = 0

    def spec(ast, bound):
        nonlocal abstract_predicates
        k, value = next(iter(ast["kind"].items()))
        if k == "Int":
            integer = int(value)
            if integer < 0:
                raise Unsupported("negative mathematical literal")
            return num(integer, max(1, integer.bit_length()))
        if k == "Local":
            ty = fn["locals"][value]["ty"]
            if not isinstance(ty, dict) or not ty.get("Int", "").startswith("U"):
                raise Unsupported("non-unsigned specification local")
            if not isinstance(values[value], Term):
                raise Unsupported("non-scalar precondition")
            return values[value]
        if k == "SeqLen" and isinstance(value["kind"], dict) and "View" in value["kind"]:
            place = value["kind"]["View"]["kind"]
            if "Local" not in place or not isinstance(values[place["Local"]], Slice):
                raise Unsupported("sequence length requires a slice parameter")
            return values[place["Local"]].length
        if k == "Bound":
            return bound[value]
        if k == "Lift":
            return spec(value, bound)
        if k == "Let":
            binder, rhs, body = value
            return spec(body, {**bound, binder["id"]: spec(rhs, bound)})
        if k == "Binary":
            op, lhs, rhs = value
            if op in ("Le", "Lt") and "Binary" in rhs["kind"]:
                compare = rhs["kind"]["Binary"]
                if compare[0] == "Sub":
                    # a <= b - c iff a + c <= b, including negative differences.
                    a, b, c = spec(lhs, bound), spec(compare[1], bound), spec(compare[2], bound)
                    if not all(v.width for v in (a, b, c)):
                        raise Unsupported("non-numeric mathematical difference")
                    bits = max(a.width, b.width, c.width) + 1
                    lhs_wide = terms.op(terms.resize(a, bits), "+", terms.resize(c, bits))
                    return terms.op(lhs_wide, "<=" if op == "Le" else "<", terms.resize(b, bits))
            if op == "Lt" and "Call" in rhs["kind"]:
                # Quantify over *both* truth values of the logical predicate
                # (value < capacity(256,width) for put_le). A theorem valid for
                # arbitrary instantiations also holds for its actual value.
                abstract_predicates += 1
                return terms.truth(terms.var(f"abstractPrecondition{abstract_predicates}", 1))
            a, b = spec(lhs, bound), spec(rhs, bound)
            if op == "Add" and a.width and b.width:
                # Core specification arithmetic is mathematical. One extra bit
                # represents the exact unsigned sum, including carry.
                bits = max(a.width, b.width) + 1
                return terms.op(terms.resize(a, bits), "+", terms.resize(b, bits))
            if op == "And" and not a.width and not b.width:
                return terms.both(a, b)
            if op in ("Lt", "Le", "Gt", "Ge", "Eq") and a.width and b.width:
                bits = max(a.width, b.width)
                symbol = {"Lt": "<", "Le": "<=", "Gt": ">", "Ge": ">=", "Eq": "=="}[op]
                return terms.op(terms.resize(a, bits), symbol, terms.resize(b, bits))
        raise Unsupported(f"source precondition {k}")

    domain = abi
    for clause in fn["requires"]:
        guard = spec(clause["prop"], {})
        if guard.width:
            raise Unsupported("non-Boolean precondition")
        domain = terms.both(domain, guard)
    return domain
