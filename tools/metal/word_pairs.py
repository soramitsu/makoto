"""Alternative carry schedules for unsigned long additions in generated Metal.

Operate only on direct assignments of two same-width scalar locals in
Makoto's straight-line device helpers. Keep the front-end arithmetic,
evaluation order, caller ABI, and all other functions intact.
"""
import re

_HELPER = re.compile(
    r"^static inline __attribute__\(\(always_inline\)\) void "
    r"mk_(?:device|batch[0-9]+)_[0-9]+\([^()\n]*\) \{\n(?P<body>[^{}]*)^\}", re.M)
_ID = r"(?:l[0-9]+_)?v[0-9]+"
_ADD = re.compile(rf"^    ({_ID}) = ({_ID}) \+ ({_ID});$", re.M)
_ULONG = re.compile(rf"^    ulong ({_ID});$", re.M)
_POLICIES = ("left", "right", "early", "packed", "choose")


def lower(source, policy):
    """Return a transformed Makoto device module and the number of lowered adds."""
    if policy not in _POLICIES:
        raise ValueError("unknown carry policy")
    name = "mk_pair_add_" + policy
    if name in source:
        raise ValueError("carry helper already exists")
    total = 0
    def rewrite(match):
        nonlocal total
        body = match["body"]
        names = set(_ULONG.findall(body))
        def expression(add):
            nonlocal total
            if not names.issuperset(add.groups()):
                return add[0]
            dest, left, right = add.groups()
            total += 1
            return f"    {dest} = {name}({left}, {right});"
        start = match.start("body") - match.start()
        return match[0][:start] + _ADD.sub(expression,body) + "}"

    text = _HELPER.sub(rewrite,source)
    if not total:
        return source, 0
    # Unsigned modular arithmetic. Test overflow with either input after
    # computing the sum, or the available headroom before computing it.
    add = {
        "left": "uint hi = a.y + b.y + uint(lo < a.x);",
        "right": "uint hi = a.y + b.y + uint(lo < b.x);",
        "early": "uint hi = a.y + b.y + uint(b.x > ~a.x);",
        "choose": "uint base = a.y + b.y;\n    uint hi = lo < a.x ? base + 1u : base;",
        "packed": "uint2 sum = a + b;\n    uint hi = sum.y + uint(sum.x < a.x);",
    }[policy]
    helper = f"""static inline __attribute__((always_inline)) ulong {name}(ulong u, ulong v) {{
    uint2 a = as_type<uint2>(u);
    uint2 b = as_type<uint2>(v);
    uint lo = a.x + b.x;
    {add}
    return as_type<ulong>(uint2(lo, hi));
}}

"""
    pos = _HELPER.search(text).start()
    return text[:pos] + helper + text[pos:], total


def variants(source):
    """Preserve the baseline and omit policies when no addition qualifies."""
    choices = {"plain":source}
    for policy in _POLICIES:
        text, count = lower(source, policy)
        if count:
            choices[policy] = text
    return choices
