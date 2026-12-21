"""Selective lowering of complementary scalar extracts in Makoto Metal.

Input is the SSA emitted by schedule_pgo for a little-endian target.
Match reversed operands and bind operands inside the same element only.
Use observed device pressure to choose a distance and a sampling period.
"""
import re

_ID = r"mk_value[0-9]+"
_EXTRACT = re.compile(
    rf"^        const uint ({_ID}) = uint\(as_type<ulong>\(uint2\(({_ID}), ({_ID})\)\)"
    r" >> ([1-9][0-9]?)\);$",re.M)
_XOR = re.compile(rf"^        const uint ({_ID}) = ({_ID}) \^ ({_ID});$",re.M)
_ELEMENT = re.compile(r"^    \{\n(?:        (?:const uint mk_value\d+ = [^\n]+|"
                      r"v\d+\[\d+\] = as_type<ulong>\(uint2\(mk_value\d+, mk_value\d+\)\));\n)+^    \}$",re.M)
POLICIES = ("xor","first","second","split","low","high")


def _wide(a,b,n):
    return f"uint(as_type<ulong>(uint2({a}, {b})) >> {n})"


def _rewrite(body,policy,shifts,period,phase):
    xor = {m[1]:m.groups()[1:] for m in _XOR.finditer(body)}
    matches = list(_EXTRACT.finditer(body))
    if len(matches)%2:
        raise ValueError("expected complete extract pairs")
    edits, counts = [], {}
    for i in range(0,len(matches),2):
        m,t = matches[i:i+2]
        n = int(m[4])
        if n>=32 or (m[2],m[3],m[4])!=(t[3],t[2],t[4]):
            raise ValueError("expected a complementary word pair")
        index = counts.get(n,0)
        counts[n] = index+1
        if n not in shifts or index%period!=phase:
            continue
        for side, match in enumerate((m,t)):
            if (side==1 and policy in ("first","low")) or (side==0 and policy in ("second","high")):
                continue
            dest,a,b,_ = match.groups()
            if policy in ("xor","first","second"):
                # Extract selects disjoint bits, so XOR can follow the selection.
                if a not in xor or b not in xor:
                    continue
                expr = " ^ ".join(_wide(x,y,n) for x,y in zip(xor[a],xor[b]))
            else:
                expr = f"({a} >> {n}) | ({b} << {32-n})"
            edits.append((match.start(),match.end(),f"        const uint {dest} = {expr};"))
    parts, start = [],0
    for a,b,text in edits:
        parts.extend((body[start:a],text))
        start=b
    parts.append(body[start:])
    return "".join(parts),len(edits)


def lower(source, policy, shifts, *, period=1, phase=0):
    """Lower selected occurrences of each distance, restarting per private element."""
    shifts = frozenset(shifts)
    if (policy not in POLICIES or not shifts or any(type(n) is not int or not 1<=n<32 for n in shifts)
            or type(period) is not int or not 1<=period<=256
            or type(phase) is not int or not 0<=phase<period):
        raise ValueError("bad extract schedule")
    total=0
    def change(m):
        nonlocal total
        text,n=_rewrite(m[0],policy,shifts,period,phase)
        total+=n
        return text
    return _ELEMENT.sub(change,source),total
