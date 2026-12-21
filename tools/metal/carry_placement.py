"""Local unsigned carry rewrites on generated Makoto Metal scalar SSA."""
import re

if __package__:
    from . import carry_sites as cs
else:
    import carry_sites as cs

POLICIES=("swap","early","mask","majority","propagate","half","select","complement",
          "pop","high","sign","biased","reverse","negate","split")


def expression(policy,low,a,b):
    """Equivalent ways to materialize the overflow of a+b, with low=a+b modulo 2^32."""
    flag=f"uint({low} < {a})"
    return {
        "swap": f"uint({low} < {b})",
        "early": f"uint({a} > ~{b})",
        "mask": f"(({a} & {b}) | (({a} | {b}) & ~{low})) >> 31",
        "majority": f"(({a} & {b}) | (({a} ^ {b}) & ~{low})) >> 31",
        "propagate": f"(({a} & {b}) | (({a} ^ {b}) & ({low} ^ {a} ^ {b}))) >> 31",
        "half": f"(({a} >> 1) + ({b} >> 1) + ({a} & {b} & 1u)) >> 31",
        "pop": f"popcount({flag})",
        "high": f"uint((ulong({a}) + ulong({b})) >> 32)",
        "sign": f"({a} ^ (({a} ^ {b}) & ({a} ^ ~{low}))) >> 31",
        "reverse": f"reverse_bits({flag}) >> 31",
        "split": f"(({a} >> 16) + ({b} >> 16) + ((({a} & 65535u) + ({b} & 65535u)) >> 16)) >> 16",
    }[policy]


def lower(source, changes):
    """Use (element ordinal, SSA name) from the exact scheduled source as site keys."""
    pairs=list(changes.items() if hasattr(changes,"items") else changes)
    cs.validate(key for key,_ in pairs)
    pending=dict(pairs)
    if len(pending)!=len(pairs):
        raise ValueError("duplicate carry selection")
    if any(p not in POLICIES for p in pending.values()):
        raise ValueError("unknown carry policy")
    def change(lane,body):
        edits=[]
        fused=set()
        refs={}
        for ref in re.findall(r"\bmk_value\d+\b",body):
            refs[ref]=refs.get(ref,0)+1
        for m,low,a,b in cs.sites(body):
            key=lane,m[1]
            if key not in pending:
                continue
            if low in fused:
                raise ValueError("requested sum depends on a fused carry")
            policy=pending.pop(key)
            if policy in ("select","biased","complement","negate"):
                uses=refs[m[1]]
                result=cs._DEF.match(body,m.end()+1)
                add=result and cs._ADD.fullmatch(result[2])
                if uses!=2 or not add or add[2]!=m[1] or add[1]==m[1]:
                    raise ValueError("expected adjacent high sum with single-use flag")
                base=add[1]
                fused.add(result[1])
                expr={
                    "select":f"select({base}, {base} + 1u, {low} < {a})",
                    "biased":f"({base} - 1u) + select(1u, 2u, {low} < {a})",
                    "complement":f"({base} + 1u) - uint({low} >= {a})",
                    "negate":f"{base} - select(0u, ~0u, {low} < {a})",
                }[policy]
                edits.append((m.start(),result.end(),f"        const uint {result[1]} = {expr};"))
            else:
                edits.append((m.start(2),m.end(2),expression(policy,low,a,b)))
        parts,offset=[],0
        for i,j,text in edits:
            parts.extend((body[offset:i],text))
            offset=j
        return "".join([*parts,body[offset:]])
    index=iter(range(source.count("    {\n")+1))
    result=cs._ELEMENT.sub(lambda m:change(next(index),m[0]),source)
    if pending:
        raise ValueError("carry site absent from generated source")
    return result
