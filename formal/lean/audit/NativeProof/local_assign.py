"""Follow descriptor copies on the five direct paths in the pinned C.

A vector carries its most recent (probe, field) instead of its bytes.
A probe emits the incoming links and becomes the source for subsequent
copies. Each invocation gets its own bindings, including a borrowed key
whose observation does not overwrite the caller's last observation.
Scalar assignments and branches are projected alongside each copy.
"""
from pathlib import Path
import re

import local_capture
import local_control
import local_scope
from retry_c import require

KEY, VEC, ENTRY = "mk_s5", "mk_vec_uint8_t", "mk_s6"
OPTION, RESULT = "mk_opt_mk_vec_uint8_t", "mk_e8"
DESCRIPTORS = {KEY, VEC, ENTRY, OPTION, RESULT}
DROPS = {"mk_drop_" + t for t in (KEY, VEC, ENTRY)}
ROOT = ((0, 0),)
SCALARS = {"uint8_t", "uint32_t", "uint64_t", "mk_s7", "mk_e9", "mk_opt_uint64_t"}
SAMPLE = re.compile(r"local_sample\(([0-9]+), &\((\*?[\w.]+)\), sizeof\(\2\)\);" +
                    re.escape(local_capture.MARK))
DECL = re.compile(r"(?:MK_UNUSED_LOCAL )?(\w+) (\w+(?:, \w+)*)(?: = (.*))?;")


def functions(code, caller):
    result = {}
    for name in local_scope.FUNCTIONS | DROPS:
        source = caller if name == "main" else code
        pattern = rf"^(?:static )?(\w+) {name}\(([^\n]*)\) \{{\n(.*?)^\}}$"
        matches = re.findall(pattern, source, re.M | re.S)
        require(len(matches) == 1, f"missing or repeated function {name}")
        ty, params, body = matches[0]
        formals = []
        if name == "main":
            # Enter at the two caller inputs. Exclude the search oracle
            # and the ledger maintenance after the last caller drop.
            require(body.count("mk_s5 key = {input(&incoming.key)};") == 1 and
                    body.count("mk_vec_uint8_t value = {0};") == 1 and
                    body.count("if (insert) value = input(&incoming.value);") == 1,
                    "changed caller inputs")
            start = "mk_opt_mk_vec_uint8_t old = {0};"
            end = "if (insert) c->entries[at].value = incoming.value;"
            require(body.count(start) == body.count(end) == 1, "changed caller boundaries")
            body = body[body.index(start):body.index(end)] + "}"
        else:
            for part in params.split(", "):
                arg = re.fullmatch(r"(\w+) (\*(?:restrict )?)?(\w+)", part)
                require(arg, f"unsupported parameter in {name}")
                formals.append((arg[1], bool(arg[2]), arg[3]))
        result[name] = ty, formals, [line.strip() for line in body.splitlines()]
    return result


def path(bodies, control):
    visits, route = set(), []

    def run(fn, args):
        require(fn not in visits, f"recursive call to {fn}")
        visits.add(fn)
        result, params, lines = bodies[fn]
        types, values, pointers = {}, {}, set()
        blocks = [[]]

        def declare(name, ty):
            require(name not in types, f"duplicate {name} in {fn}")
            types[name] = ty
            blocks[-1].append(name)

        for ty, ptr, name in params:
            declare(name, ty)
            if ptr:
                pointers.add(name)
        values.update(args)
        if fn == "main":
            declare("key", KEY)
            declare("value", VEC)
            values.update(key=ROOT, value=ROOT)

        def read(expr, want):
            require(re.fullmatch(r"\w+(?:\.\w+)*|\*\w+|\w+->f[01]", expr),
                    f"unsupported operand {expr} in {fn}")
            parts = expr.replace("->", ".").removeprefix("*").split(".")
            name = parts[0]
            require(name in values, f"unavailable {name} in {fn}")
            require((name in pointers) == (expr.startswith("*") or "->" in expr),
                    f"bad pointer use in {fn}")
            ty, fields = types[name], values[name]
            suffix = ".".join(parts[1:])
            if suffix:
                if ty == ENTRY and suffix in ("f0", "f1"):
                    i = int(suffix[1])
                    ty, fields = (KEY, VEC)[i], (fields[i],)
                elif ty == KEY and suffix == "f0":
                    ty = VEC
                elif ty == RESULT and suffix == "u.v0.f0":
                    ty = OPTION
                elif (ty, suffix) in ((OPTION, "value"), (RESULT, "u.v0.f0.value")) and fields:
                    ty = VEC
                else:
                    raise ValueError(f"unsupported field {expr} in {fn}")
            require(ty == want, f"wrong type for {expr} in {fn}")
            return fields

        def call(callee, actuals, want):
            require(callee in bodies, f"unsupported call to {callee}")
            ty, formals, _ = bodies[callee]
            operands = actuals.split(", ")
            require(ty == want and len(formals) == len(operands), f"bad call to {callee}")
            bindings = {}
            for (ty, ptr, name), expr in zip(formals, operands, strict=True):
                # v0 points into the table or bucket. Its transfer
                # operands are checked separately by the byte replay.
                if name == "v0" or ty not in DESCRIPTORS:
                    continue
                if ptr:
                    require(expr.startswith("&"), f"expected address for {name}")
                    expr = expr[1:]
                    if expr.startswith("(") and expr.endswith(")"):
                        expr = expr[1:-1]
                bindings[name] = read(expr, ty)
            data = run(callee, bindings)
            visits.remove(callee)
            return data

        def evaluate(ty, rhs):
            invoke = re.fullmatch(r"(mk_fn\d+)\((.+)\)", rhs)
            if invoke and invoke[1] in bodies:
                return call(*invoke.groups(), ty)
            if ty not in DESCRIPTORS:
                # The scalar arithmetic is checked in the separate helper
                # projections. Exclude new calls and embedded assignments.
                require(ty in SCALARS and ";" not in rhs and
                        (not invoke or invoke[1] in ("mk_fn25", "mk_fn27")) and
                        ("=" not in rhs.replace("==", "") or rhs.startswith("(mk_e9){")),
                        f"unsupported scalar expression in {fn}")
                return None
            if (fn, ty, rhs) in (("mk_fn30", VEC, "(*v0).f1"), ("mk_fn24", VEC, "(mk_vec_uint8_t){0}")):
                return ROOT
            if (fn, ty, rhs) == ("mk_fn32", ENTRY, "((*v0)).ptr[at]"):
                return ((0, 0), (0, 1))
            pair = re.fullmatch(r"\(mk_s6\)\{ (\w+), (\w+) \}", rhs)
            if ty == ENTRY and pair:
                return read(pair[1], KEY) + read(pair[2], VEC)
            option = re.fullmatch(r"\(mk_opt_mk_vec_uint8_t\)\{ \.tag = 1, \.value = (\w+) \}", rhs)
            if ty == OPTION and option:
                return read(option[1], VEC)
            ok = re.fullmatch(r"\(mk_e8\)\{ \.tag = UINT32_C\(0\), \.u = \{ \.v0 = \{ (\w+) \} \} \}", rhs)
            if ty == RESULT and ok:
                return read(ok[1], OPTION)
            if ty == OPTION and rhs in ("{0}", "(mk_opt_mk_vec_uint8_t){0}"):
                return ()
            if ty == RESULT and rhs == "(mk_e8){ .tag = UINT32_C(1), .u = { .v1 = { v19 } } }":
                return ()
            return read(rhs, ty)

        active, stack, previous = True, [], None
        for line in lines:
            require(line.count(";") <= 1, f"multiple statements in {fn}")
            if line in ("}", "} else {"):
                require(stack, f"unmatched brace in {fn}")
                for name in blocks.pop():
                    del types[name]
                    values.pop(name, None)
                active, previous = stack.pop()
                if line == "}":
                    continue
            if line.endswith("{"):
                if line in ("else {", "} else {"):
                    require(previous is not None, f"unmatched else in {fn}")
                    take = not previous
                elif line == "{":
                    take = True
                else:
                    branch = re.fullmatch(r"if \((.*)\) \{", line)
                    require(branch, f"unknown branch in {fn}")
                    take = active and control.test(fn, branch[1])
                stack.append((active, take))
                blocks.append([])
                active = active and take
                previous = None
                continue
            previous = None
            if active and line.startswith("((*v0)).ptr = mk_vec_grow("):
                require(types.get("ok") == "uint8_t", "missing growth status")
                control.reserve(fn, line)
                continue
            if not active or ignored(line, fn):
                continue
            if line.startswith("if (") and (line.endswith(local_capture.MARK) or fn == "main"):
                test, _, line = line[4:].partition(") ")
                if not control.test(fn, test):
                    continue
            sample = SAMPLE.fullmatch(line)
            if sample:
                site, expr = int(sample[1]), sample[2]
                name = expr.removeprefix("*").split(".")[0]
                ty = VEC if "." in expr else types.get(name)
                require(ty == types.get(name) or types.get(name) in (OPTION, RESULT),
                        f"unsupported field observation in {fn}")
                fields = read(expr, ty)
                require(fields and ty in (ENTRY, KEY, VEC), f"bad descriptor observation in {fn}")
                route.append((site, list(fields)))
                control.sample(route[-1])
                values[name] = tuple((site, i) for i in range(len(fields)))
                continue
            drop = re.fullmatch(r"(mk_drop_\w+)\((.+)\);", line)
            if drop:
                call(*drop.groups(), "void")
                continue
            if line.startswith("return "):
                require(line.endswith(";"), f"malformed return in {fn}")
                data = evaluate(result, line[7:-1])
                control.assign(fn, "return", result, line[7:-1], types)
                return data
            decl = DECL.fullmatch(line)
            if decl:
                ty, names, rhs = decl.groups()
                require(ty in DESCRIPTORS | SCALARS and (rhs is None or "," not in names),
                        f"unsupported declaration in {fn}")
                for name in names.split(", "):
                    declare(name, ty)
                if rhs is None:
                    continue
                target = names
            else:
                assignment = re.fullmatch(r"(\w+(?:\.f1)?) = (.+);", line)
                require(assignment, f"unsupported statement in {fn}: {line}")
                target, rhs = assignment.groups()
                if target.endswith(".f1"):
                    name = target[:-3]
                    values[name] = read(name, ENTRY)[:1] + read(rhs, VEC)
                    continue
                require(target in types, f"undeclared target {target} in {fn}")
                ty = types[target]
            data = evaluate(ty, rhs)
            control.assign(fn, target, ty, rhs, types)
            if ty in DESCRIPTORS:
                values[target] = data
        require(fn == "main" or fn in DROPS, f"missing return in {fn}")
        require(not stack, f"missing closing brace in {fn}")
        if fn == "main":
            require(bool(values.get("old")) == control.hit, "wrong returned option")

    run("main", {})
    control.finish()
    return route


def ignored(line, fn):
    if line.endswith((" /* transfer observation */", " /* header observation */", " /* plain observation */")):
        return line.startswith(("transfer_", "header_", "plain_", "#"))
    if fn == "main":
        return line.startswith(("#", "CHECK(", "record_reply(", "check_bytes(", "printf(", "if (request) printf(",
                                "bytes(")) or line in ("inside = 1;", "inside = 0;")
    if line.startswith("(void)&"):
        return re.fullmatch(r"\(void\)&\w+;", line) is not None
    return line.startswith(("if (((*v0)).len >=", "if (at >= ",
                            "memmove(", "if (x->cap) mk_heap_free(")) or line in (
        "((*v0)).ptr[((*v0)).len] = v1;", "(*v0).f1 = v1;", "((*v0)).len += 1;", "((*v0)).len -= 1;")


def explore(code: str, caller: str):
    bodies = functions(code, caller)
    controls = [local_control.Control(*inputs) for inputs in local_control.INPUTS]
    paths = [path(bodies, c) for c in controls]
    return paths, local_control.tree([c.steps for c in controls])


def extract(code: str, caller: str):
    return explore(code, caller)[0]


def project(work: Path) -> list[list[tuple[int, list[tuple[int, int]]]]]:
    return extract(*local_scope.instrument(work))
