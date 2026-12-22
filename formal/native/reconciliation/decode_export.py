"""Export only arithmetic on positional inputs to Lean, with no raw names or source text."""
from collections import defaultdict

if __package__:
    from . import decode_paths as paths
else:
    import decode_paths as paths

require = paths.require
# These codes are shared with BodyPlan.lean. Preserve the order even
# if the input reader encounters the functions in a different order.
ROUTINES = """branch_conditional_compare branch_conditional_cond branch_conditional_test
branch_unconditional_immediate branch_unconditional_register float_convert_int
integer_arithmetic_add_sub_carry integer_arithmetic_add_sub_immediate
integer_arithmetic_add_sub_shiftedreg integer_bitfield integer_conditional_compare_immediate
integer_conditional_compare_register integer_conditional_select integer_ins_ext_insert_movewide
integer_logical_immediate integer_logical_shiftedreg memory_pair_general_post_idx
memory_pair_simdfp_post_idx memory_single_general_immediate_signed_offset_normal
memory_single_general_immediate_signed_post_idx memory_single_general_register
memory_single_simdfp_register vector_arithmetic_binary_disparate_add_sub_wide
vector_arithmetic_binary_uniform_add_wrapping_single_sisd
vector_arithmetic_binary_uniform_cmp_bitwise_sisd vector_arithmetic_binary_uniform_cmp_int_sisd
vector_arithmetic_binary_uniform_logical_and_orr vector_arithmetic_binary_uniform_logical_bsl_eor
vector_arithmetic_unary_cmp_int_bulk_sisd vector_logical vector_reduce_add_long
vector_reduce_add_sisd vector_reduce_int_max vector_shift_left_long
vector_transfer_integer_move_unsigned""".split()
TARGETS = {"execute_aarch64_instrs_"+name: i for i, name in enumerate(ROUTINES, 1)}


def lean(t):
    op, *xs = t
    if op in ("arg", "lit"):
        n, = xs
        require(type(n) is int and 0 <= n < 2**256, "invalid natural")
        return ("_x" if op == "arg" else "")+str(n)
    args = list(map(lean, xs))
    if op in ("==", "!=", ">", "<"):
        relation = {"==": "=", "!=": "≠", "<": "<", ">": ">"}[op]
        return f"(decide ({args[0]} {relation} {args[1]})).toNat"
    if op == "not":
        return f"(decide ({args[0]} = 0)).toNat"
    if op == "high":
        return f"(Nat.log2 {args[0]})"
    if op == "bit":
        return f"(setBit {' '.join(args)})"
    if op == "b64":
        return f"(signed64 {' '.join(args)})"
    op = {"+": "+", "-": "-", "*": "*", "div": "/", ">>": ">>>", "<<": "<<<",
          "&": "&&&", "|": "|||"}[op]
    return f"({args[0]} {op} {args[1]})"


def formula(run):
    name, values = run.output
    return (tuple(dict.fromkeys(run.conditions)), TARGETS[name], tuple(v.term for v in values))


def definition(name, arity, formulas):
    params = ",".join("_x"+str(i) for i in range(arity))
    result = [f"def {name} : List Nat → Option Call", f"  | [{params}] =>"]
    for conditions, target, values in formulas:
        # Keep both the comparisons and their polarity, even for conditions
        # that did not affect the final argument values.
        checks = [f"({lean(t)} == {n})" for t, n in conditions]
        result.append("    if "+" &&\n       ".join(checks or ["true"])+" then")
        result.append(f"      some ({target},["+",".join(map(lean, values))+"]) else")
    return "\n".join(result+["    none", "  | _ => none", ""])


def render(programs):
    result = {}
    tags = sorted(programs)
    blocks = []
    for off in range(0, len(tags), 8):
        mod = f"BodyBlock{off//8:02}"
        out = ["import BodyPrimitives", "namespace NiuePay.Body", "open SailFields (Call)",
               "set_option maxRecDepth 16384", "set_option maxHeartbeats 10000000"]
        for tag in tags[off:off+8]:
            arity, a, b = programs[tag]
            for name, forms in (("source", a), ("generated", b)):
                out.append(definition(name+str(tag), arity, forms))
        result[mod] = "\n".join(out+["end NiuePay.Body", ""])
        blocks.append(mod)
    out = ["import "+mod for mod in blocks]
    out += ["namespace NiuePay.Body", "open SailFields (Call)",
            "set_option maxRecDepth 65536",
            "set_option maxHeartbeats 30000000"]
    for mode in ("source", "generated"):
        out.append(f"def {mode} : Call → Option Call")
        out += [f"  | ({i},xs) => {mode}{i} xs" for i in tags]
        out.append("  | _ => none")
    out += ["end NiuePay.Body", ""]
    result["BodyFunctions"] = "\n".join(out)
    return result


def compare(sites, tables, bodies):
    programs = {}
    seen = defaultdict(set)
    requests = []
    for pc, word in sites:
        matches = [r for rows in tables.values() for r in rows if word & r[1] == r[2]]
        tag, _, _, fields = matches[0]
        args = [(word >> p) % (1 << n) for p, n in fields]
        pair = paths.compare(*bodies[tag], fields, args)
        key = pair[0].output[0]
        require(key in TARGETS, "unknown execution routine")
        seen[key].add(tag)
        _, a, b = programs.setdefault(tag, (len(args), {}, {}))
        for run, cache in zip(pair, (a, b)):
            cache[formula(run)] = None
        requests.append([pc, word, tag, args, TARGETS[key], [v.value for v in pair[0].output[1]]])
    require(seen.keys() == TARGETS.keys() and programs.keys() == bodies.keys(), "incomplete coverage")
    check_bindings(programs, requests)
    return programs, requests


def instantiate(term, args):
    """Reevaluate a guarded expression on another site's positional fields."""
    op, *children = term
    if op == "arg":
        return paths.nat(args[children[0]])
    if op == "lit":
        return paths.nat(children[0])
    return paths.expr(op, *(instantiate(child, args) for child in children))


def check_bindings(programs, requests):
    """No earlier specialization may shadow an actually observed request."""
    for pc, _, tag, inputs, target, values in requests:
        n, sail, generated = programs[tag]
        require(len(inputs) == n, "incorrect decoder arity")
        for code in (sail, generated):
            matched = 0
            for guard, name, outputs in code:
                if all(instantiate(expr, inputs).value == bit for expr, bit in guard):
                    matched += 1
                    result = [instantiate(expr, inputs).value for expr in outputs]
                    require((name, result) == (target, values), f"shadowed request at {pc:#x}")
            require(matched == 1, f"missing or ambiguous path at {pc:#x}")
