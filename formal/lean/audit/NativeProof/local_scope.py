"""Project the overlapping lifetimes of observed C descriptor objects.

This reader is specific to the pinned direct helpers. It walks the
instrumented statements in source order, entering a callee at the call
and ending a local's lifetime at the close of its declaring block.
Only pairs on the same observed path are used by the Lean replay.
"""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import header_capture
import local_capture
from retry_c import require
import transfer_capture

FUNCTIONS = {"main", "mk_fn22", "mk_fn24", "mk_fn28", "mk_fn29", "mk_fn30", "mk_fn31", "mk_fn32"}


def instrument(work):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        code = transfer_capture.prepare(folder, work)
        caller = (folder / "table_cases.c").read_text()
        parts = header_capture.prepare(folder, code, caller)
        return local_capture.prepare(folder, *parts)


def extract(code, caller):
    functions = {}
    for name in FUNCTIONS:
        source = caller if name == "main" else code
        pattern = rf"^(?:static \w+|int) {name}\(([^\n]*)\) \{{\n(.*?)^\}}$"
        matches = re.findall(pattern, source, re.M | re.S)
        require(len(matches) == 1, f"missing or repeated function {name}")
        functions[name] = matches[0]
    visited = set()
    pairs = {}

    def visit(fn, outer):
        require(fn not in visited, f"repeated call to {fn}")
        visited.add(fn)
        params, body = functions[fn]
        # Each name is declared once in the covered functions. A local
        # declared in an outer block may first be observed in an inner one.
        declared = {}
        seen = {}
        scopes = []
        pending = {}
        start = None

        def declare(name, pointer=False):
            require(name not in declared, f"duplicate local {fn}.{name}")
            declared[name] = (len(scopes), pointer)

        if params != "void":
            for param in params.split(", "):
                m = re.fullmatch(r"\w+ (\*(?:restrict )?)?(\w+)", param)
                require(m, f"unsupported parameter in {fn}")
                declare(m[2], bool(m[1]))

        for raw in body.splitlines():
            line = raw.strip()
            if line in ("}", "} else {"):
                require(scopes, f"unmatched brace in {fn}")
                start = scopes.pop()
                for var in list(declared):
                    if declared[var][0] > len(scopes):
                        del declared[var]
                        seen.pop(var, None)
                        pending.pop(var, None)
            if line.endswith("{"):
                # In the second arm the observations in the first
                # arm have not happened, even for function-wide locals.
                if line in ("else {", "} else {"):
                    require(start is not None, f"unmatched else in {fn}")
                    seen = start
                scopes.append(seen.copy())
                start = None
                continue
            if line == "}":
                continue
            start = seen.copy() if line.startswith("if (") else None
            decl = re.fullmatch(r"(?:MK_UNUSED_LOCAL )?mk_\w+ (\w+(?:, \w+)*)(?: = .*)?;", line)
            if decl:
                for var in decl[1].split(", "):
                    declare(var)
            for callee in re.findall(r"\b(mk_fn\d+)\(", line):
                if callee in FUNCTIONS:
                    visit(callee, outer | set(seen.values()))

            # A guarded assignment can copy a field out of a block
            # before the destination's first sample (r into old).
            copy = re.fullmatch(r"if \([^)]+\) (\w+) = (\w+)(?:\.\w+)+;", line)
            if copy:
                target, src = copy.groups()
                require(target in declared and src in seen, f"unbound guarded copy in {fn}")
                pending.setdefault(target, set()).add(seen[src])

            if not line.endswith(local_capture.MARK):
                continue
            sample = re.search(r"local_sample\((\d+), &\((\*?)(\w+)(?:\.\w+)*\), sizeof\(", line)
            require(sample, f"unsupported local observation in {fn}")
            site, deref, var = sample.groups()
            require(var in declared and declared[var][1] == bool(deref), f"unbound observation {fn}.{var}")
            # A dereference uses the caller's object. A second use of
            # a variable or a subfield belongs to its existing range.
            if deref or var in seen:
                continue
            site = int(site)
            require(site not in pairs, f"duplicate object site {site}")
            pairs[site] = sorted(outer | set(seen.values()) | pending.get(var, set()))
            seen[var] = site
        require(not scopes, f"unclosed block in {fn}")

    visit("main", set())
    require(visited == FUNCTIONS, "incomplete nested call projection")
    return dict(sorted(pairs.items()))


def project(work: Path) -> dict[int, list[int]]:
    return extract(*instrument(work))


def controls(work):
    code, caller = instrument(work)

    def edges(source, fixture):
        return {(i, j) for j, ids in extract(source, fixture).items() for i in ids}

    def edit(source, old, new):
        require(source.count(old) == 1, "ambiguous scope control")
        return source.replace(old, new)

    baseline = edges(code, caller)
    require(len(baseline) == 155, "changed scope count")
    # Declare the saved vector in the enclosing block. Its lifetime
    # now extends over all three observations after the inner block.
    save = "         {\n            mk_vec_uint8_t previous = v10.f1;"
    changed = edit(code, save, "        mk_vec_uint8_t previous;\n         {\n            previous = v10.f1;")
    require(edges(changed, caller) == baseline | {(33, 36), (33, 37), (33, 38)}, "missed extended scope")

    # The first sample of the enclosing argument now follows the call.
    probe, = [s for s in code.splitlines() if "local_sample(9," in s]
    call = "    v6 = mk_fn30(&((*v0).ptr[v5]), v2);"
    changed = edit(code, probe+"\n"+call, call+"\n"+probe)
    require(edges(changed, caller) == baseline - {(9, k) for k in (10, 11, 13, 14)}, "missed nested call")

    changed = edit(caller, "if (!error) old = r.u.v0.f0;", "")
    require(edges(code, changed) == baseline - {(23, 24)}, "missed guarded copy")

    for source, reason in [
        (edit(code, save, "         {"), "unbound observation mk_fn24.previous"),
        (edit(code, save, save+"\n            mk_vec_uint8_t previous;"), "duplicate local mk_fn24.previous"),
        (edit(code, "mk_s5 *v1) {\n    plain_begin(v0, v1);", "mk_s5 v1) {\n    plain_begin(v0, v1);"),
         "unbound observation mk_fn24.v1"),
    ]:
        try:
            extract(source, caller)
        except ValueError as exc:
            require(str(exc) == reason, "unexpected scope rejection")
        else:
            raise ValueError(f"accepted {reason}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    args = parser.parse_args()
    graph = project(args.history)
    require(len(graph) == 33, "changed descriptor count")
    controls(args.history)
    print("Projected 155 overlap pairs for 33 observed objects across eight C functions.")
    print("Detected three changed overlap sets and rejected three malformed declarations.")
