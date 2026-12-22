"""Expose constant two-word funnels to the Metal compiler as wide shifts."""
import re

if __package__:
    from . import funnel_schedule, value_schedule
else:
    import funnel_schedule
    import value_schedule


_ID = r"(?:l[0-9]+_)?v[0-9]+"
_ASSIGN = re.compile(
    rf"^    (?P<dst>{_ID}) = as_type<ulong>\(\(as_type<uint2>\((?P<src>{_ID})\)"
    r"(?P<a>\.yx)? >> (?P<n>[1-9]\d?)\) \| \(as_type<uint2>\((?P=src)\)"
    r"(?P<b>\.yx)? << (?P<k>[1-9]\d?)\)\);$", re.M)
_FUNCTION = re.compile(
    r"^static inline __attribute__\(\(always_inline\)\) (?:void|uint) "
    r"mk_(?:device_\d+|batch\d+_\d+|entry)\([^()\n]+\) \{\n", re.M)


def vector(source):
    """Rewrite only literal complementary shifts of a declared ulong local.

    For n in 1..31, the low word of (y:x) >> n equals
    (x >> n) | (y << (32-n)). Reversing the input gives the high word.
    """
    count = 0
    def change(fn):
        nonlocal count
        variables = set(re.findall(rf"^    ulong ({_ID});$", fn, re.M))
        def emit(m):
            nonlocal count
            n = int(m["n"])
            if (m["src"] not in variables or m["dst"] not in variables
                    or bool(m["a"]) == bool(m["b"]) or n+int(m["k"]) != 32):
                return m[0]
            word = m["src"]
            other = f"as_type<ulong>(as_type<uint2>({word}).yx)"
            if m["a"]:
                word,other = other,word
            count += 1
            return (f"    {m['dst']} = as_type<ulong>(uint2(uint({word} >> {n}), "
                    f"uint({other} >> {n})));")
        return _ASSIGN.sub(emit, fn)
    for head in reversed(list(_FUNCTION.finditer(source))):
        end = source.find("\n}",head.end())
        if end != -1:
            body = source[head.end():end]
            source = source[:head.end()] + change(body) + source[end:]
    return source,count


def lower(source, *, carry=None, window=24, prologue=True):
    """Leave original calls intact or schedule scalar words across them."""
    if type(prologue) is not bool or (carry is None and not prologue):
        raise ValueError("no extract lowering selected")
    if carry is not None:
        source = value_schedule.lower(source,window=window,carry=carry)
        source, count = funnel_schedule.lower(source,"join",shifts=range(1,32))
        if not count:
            raise value_schedule.Unsupported("no scheduled funnels")
    if prologue:
        source, count = vector(source)
        if carry is None and not count:
            raise value_schedule.Unsupported("no vector funnels")
    return source
