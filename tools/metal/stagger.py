"""Change the interleave distance for Makoto's independent batch helpers.

Accept only the straight-line batches from schedule::call_group, which
already proved that no mutable array aliases another lane's arguments.
Keep declarations, the final return and the per-lane order unchanged.
"""
import re

_BATCH = re.compile(
    r"^static inline __attribute__\(\(always_inline\)\) void mk_batch([24])_[0-9]+"
    r"\([^()\n]*\) \{\n(?P<body>[^{}]*)^    return;\n\}", re.M)
_VARIABLE = re.compile(r"\b(l[0-9]+_)?v[0-9]+\b")
_DECL = re.compile(r"    (?:bool|u?char|u?short|u?int|u?long) (?:l[0-9]+_)?v[0-9]+;")
_STATEMENT = re.compile(r"    v[0-9]+(?:\[v[0-9]+\])? = [a-zA-Z_0-9. +*()|<>^&\[\]~-]+;")


def _reorder(body, lanes, chunk):
    lines = body.splitlines()
    pos = 0
    while pos < len(lines) and _DECL.fullmatch(lines[pos]):
        pos += 1
    if pos == len(lines) or (len(lines)-pos) % lanes:
        return body
    # Check the exact lane naming pattern. Skip any unfamiliar statement
    # (including calls or control flow) instead of moving it.
    for j in range(pos, len(lines), lanes):
        line = lines[j]
        if (not _STATEMENT.fullmatch(line) or any(_VARIABLE.findall(line))
                or re.search(r"\b(?!(?:u?long|u?int|u?short|u?char|bool|as_type)\b)\w+\(",line)):
            return body
        for lane in range(1,lanes):
            if lines[j+lane] != _VARIABLE.sub(lambda v:f"l{lane}_"+v[0],line):
                return body
    result = lines[:pos]
    for start in range(pos,len(lines),lanes*chunk):
        for i in range(lanes):
            result.extend(lines[start+i:start+lanes*chunk:lanes])
    return "\n".join(result)+"\n"


def lower(source, chunk):
    """Repack complete rows of scalar statements into short runs per lane."""
    if type(chunk) is not int or not 1 <= chunk <= 64:
        raise ValueError("expected an integer chunk size between 1 and 64")
    def change(m):
        first = m.start("body")-m.start()
        last = m.end("body")-m.start()
        return m[0][:first]+_reorder(m["body"],int(m[1]),chunk)+m[0][last:]
    return _BATCH.sub(change,source)
