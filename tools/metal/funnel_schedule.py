"""Schedule the two inputs of a constant scalar funnel produced by value_schedule."""
import re

_FUNNEL = re.compile(
    r"^(        const uint mk_value\d+ = )\((mk_value\d+) >> ([1-9]\d?)\) \| "
    r"\((mk_value\d+) << ([1-9]\d?)\);$", re.M)
POLICIES = ("join", "rotate", "fields", "bytes", "split", "extract")


def lower(source, policy, *, shifts):
    """Return equivalent Metal and the number of matched uint expressions.

    Only for freshly emitted scalar SSA from value_schedule. The bits below
    n of b become the top n bits of the result. Both inputs are pure locals.
    """
    shifts = frozenset(shifts)
    if (policy not in POLICIES or not shifts
            or any(type(n) is not int or not 1 <= n <= 31 for n in shifts)):
        raise ValueError("invalid funnel policy")
    count = 0
    def emit(m):
        nonlocal count
        prefix, a, right, b, left = m.groups()
        n, k = int(right), int(left)
        if n+k != 32 or n not in shifts:
            return m[0]
        low, high = f"{(1<<n)-1}u", f"{(1<<32)-(1<<n)}u"
        if policy == "join":
            expr = f"uint(as_type<ulong>(uint2({a}, {b})) >> {n})"
        elif policy == "rotate":
            expr = f"metal::rotate(({a} & {high}) | ({b} & {low}), {k}u)"
        elif policy == "fields":
            expr = f"metal::insert_bits({a} >> {n}, {b}, {k}u, {n}u)"
        elif policy == "extract":
            expr = f"metal::extract_bits({a}, {n}u, {k}u) | ({b} << {k})"
        elif policy == "bytes":
            if n%8:
                return m[0]
            j = n//8
            expr = (f"as_type<uint>(uchar4(as_type<uchar4>({a}).{'xyzw'[j:]}, "
                    f"as_type<uchar4>({b}).{'xyzw'[:j]}))")
        else:
            expr = f"metal::rotate({a}, {k}u) & {(1<<k)-1}u"
            expr = f"({expr}) | ({b} << {k})"
        count += 1
        return prefix + expr + ";"
    result = _FUNNEL.sub(emit,source)
    return result, count
