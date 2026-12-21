"""Eliminate a zero low input of a wide unsigned add in generated Metal."""
import re

_PATTERN = re.compile(
    r"^    (v\d+) = (v\d+) << uint\(32ul\);\n"
    r"    (v\d+) = (v\d+) \+ \1;$", re.M)
_HEADER = re.compile(
    r"^static inline __attribute__\(\(always_inline\)\) uint mk_entry\([^{}\n]*\) \{\n",re.M)


def lower(source, *, vector=True):
    """Use two uint components to keep a scalar high word out of a register pair."""
    if type(vector) is not bool:
        raise ValueError("expected bool")
    heads = list(_HEADER.finditer(source))
    if len(heads)!=1:
        return source,0
    begin=heads[0].end()
    end=source.find("\n}",begin)
    if end<0:
        return source,0
    # Only specialize the initial sequence of unconditional statements.
    # A conditional shift or a nested declaration can invalidate the match.
    boundary=re.search(r"[{}#]|//|/\*|\b(?:if|else|while|for|do|switch|goto|case|return)\b",
                       source[begin:end])
    if boundary:
        end=begin+boundary.start()
    body=source[begin:end]
    locals_=set(re.findall(r"^    ulong (v\d+);$",body,re.M))
    count=0
    def emit(m):
        nonlocal count
        shift,high,dest,base=m.groups()
        if not locals_.issuperset(m.groups()) or shift in (high,base):
            return m[0]
        if vector:
            expr=f"as_type<ulong>(as_type<uint2>({base}) + uint2(0u, uint({high})))"
        else:
            expr=f"as_type<ulong>(uint2(uint({base}), uint({base} >> 32) + uint({high})))"
        count+=1
        return m[0].splitlines()[0]+f"\n    {dest} = {expr};"
    text=_PATTERN.sub(emit,body)
    return source[:begin]+text+source[end:],count
