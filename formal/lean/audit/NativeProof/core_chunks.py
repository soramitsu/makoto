"""Produce checked JSON reductions for captured, contiguous canonical Core bytes."""

import json


def literal(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def string(s):
    if not s.isascii() or not s.isprintable():
        if s:
            raise ValueError("unsupported canonical ASCII token")
    return json.dumps(s)


def term(j):
    if j is None:
        return ".nil"
    if isinstance(j, bool):
        return f"(.bool {str(j).lower()})"
    if isinstance(j, int):
        if j < 0:
            raise ValueError("unsupported signed JSON integer")
        return f"(.nat {j})"
    if isinstance(j, str):
        return f"(.str {string(j)})"
    if isinstance(j, list):
        return "(.arr [" + ",".join(map(term, j)) + "])"
    return (
        "(.obj ["
        + ",".join(f"({string(k)},{term(v)})" for k, v in sorted(j.items()))
        + "])"
    )


def reductions(raw, state=None):
    proposals, chunks, seen, shapes = ([], [], {}, {}) if state is None else state

    def build(j):
        data = literal(j)
        if data in seen:
            return seen[data]
        if not j or not isinstance(j, (dict, list)):
            index = len(proposals)
            tape = [data]
            code = (
                f"def b{index} : Bytes := .atom {string(data)}\n"
                f"def v{index} : J := {term(j)}\n"
                f"theorem read{index} : CoreChunks.parse b{index} = some v{index} := "
                f"CoreJsonMatch.sound (CoreChunks.parse b{index}) v{index} (by decide +kernel)\n"
            )
        else:
            obj = isinstance(j, dict)
            first, last = ("{", "}") if obj else ("[", "]")
            entries = sorted(j.items()) if obj else enumerate(j)
            source = []
            values = []
            decoded = []
            children = []
            tape = [first]
            for i, (k, val) in enumerate(entries):
                child = build(val)
                prefix = literal(k) + ":" if obj else ""
                suffix = "," if i + 1 < len(j) else ""
                tape.extend([prefix, *chunks[child], suffix])
                source.append(f"({string(prefix)},b{child},{string(suffix)})")
                values.append(f"({string(prefix)},v{child},{string(suffix)})")
                decoded.append(f"({string(k)},v{child})" if obj else f"v{child}")
                children.append(child)
            tape.append(last)
            index = len(proposals)
            shape = ("object", *sorted(j)) if obj else ("array", len(j))
            preliminary = ""
            if shape not in shapes:
                label = f"shape{len(shapes)}"
                shapes[shape] = label
                variables = [f"x{i}" for i in range(len(children))]
                headers = [
                    (
                        literal(k) + ":" if obj else "",
                        "," if i + 1 < len(children) else "",
                    )
                    for i, k in enumerate(sorted(j) if obj else range(len(j)))
                ]
                parts = ",".join(
                    f"({string(k)},{v},{string(sep)})"
                    for (k, sep), v in zip(headers, variables, strict=True)
                )
                vals = (
                    ",".join(
                        f"({string(k)},{v})"
                        for k, v in zip(sorted(j), variables, strict=True)
                    )
                    if obj
                    else ",".join(variables)
                )
                preliminary = (
                    f"theorem {label} ({' '.join(variables)} : J) : "
                    f"CoreGroups.group {string(first)} {string(last)} [{parts}] = some "
                    f"({'.obj' if obj else '.arr'} [{vals}]) := by rfl\n"
                )
            formed = shapes[shape] + " " + " ".join(f"v{i}" for i in children)
            chain = ".nil"
            for child in reversed(children):
                chain = f"(.cons read{child} {chain})"
            grouped = ".obj" if obj else ".arr"
            code = preliminary + (
                f"def parts{index} : List CoreGroups.Child := [{','.join(source)}]\n"
                f"def vals{index} : List CoreGroups.Part := [{','.join(values)}]\n"
                f"def b{index} : Bytes := .group {string(first)} {string(last)} parts{index}\n"
                f"def v{index} : J := {grouped} [{','.join(decoded)}]\n"
                f"theorem children{index} : CoreGroups.Children parts{index} vals{index} := {chain}\n"
                f"theorem read{index} : CoreChunks.parse b{index} = some v{index} := "
                f"CoreGroups.result (xs := parts{index}) (ys := vals{index}) (v := v{index}) "
                f"{string(first)} {string(last)} children{index} ({formed})\n"
            )
        # The reads above must account byte-for-byte for this contiguous
        # subtree; the root is also compared with the original runner bytes.
        if "".join(tape) != data:
            raise ValueError("cut schedule changed source bytes")
        proposals.append(code)
        chunks.append(tape)
        seen[data] = index
        return index

    root = build(json.loads(raw))
    if "".join(chunks[root]).encode() != raw:
        raise ValueError(
            "emitted source fragments differ from the pinned canonical Core"
        )
    return (proposals, chunks, seen, shapes), root
