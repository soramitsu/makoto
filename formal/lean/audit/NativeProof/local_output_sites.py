"""Audit stdio redirection in the direct table harness using Clang's C AST.

Check every local function definition after preprocessing, including header
bodies, failure paths and generated functions outside the exercised paths.
Compare syntax and operands. The compiler, SDK, observer bodies and stdio
semantics remain trusted. This check makes no reachability inference.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import local_output
from retry_c import require

OBSERVER = "local_output_observe.c"
READBACK = "local_submission_observe.c"
ROUTES = {"plain_log": "plain.search", "lookup_log": "lookup.log", "transfer_log": "transfer.log"}
STANDARD = {"__stdoutp": "stdout", "__stderrp": "stderr", "__stdinp": "stdin"}
WRAPPED = {"fopen": "output_open", "fclose": "output_close", "fprintf": "output_fprintf",
           "fputs": "output_fputs", "fputc": "output_fputc", "fwrite": "output_fwrite"}
HELPERS = {*WRAPPED.values(), "output_record", "output_channel", "output_finish"}
READERS = {"destination", "save_submission", "readback_position", "readback_open", "readback_close",
           "readback_write", "readback_vfprintf", "readback_fputs", "readback_fputc", "readback_fwrite",
           "readback_finish"}
TOP = {"FunctionDecl", "StaticAssertDecl", "RecordDecl", "TypedefDecl", "VarDecl", "EnumDecl"}
# External calls remaining after expanding the SDK and sanitizer macros.
EXTERNAL = {
    "exit", "free", "malloc", "calloc", "memcmp", "memcpy", "memmove", "memset",
    "__builtin___memcpy_chk", "__builtin___memmove_chk", "__builtin___memset_chk",
    "__builtin_object_size", "__asan_poison_memory_region", "__asan_unpoison_memory_region",
}
NODES = set("""
ArraySubscriptExpr BinaryOperator BreakStmt C11NoReturnAttr CStyleCastExpr CallExpr
CharacterLiteral CompoundAssignOperator CompoundLiteralExpr CompoundStmt ConditionalOperator
ContinueStmt DeclRefExpr DeclStmt DoStmt ForStmt IfStmt ImplicitCastExpr ImplicitValueInitExpr
InitListExpr IntegerLiteral MemberExpr ParenExpr ParmVarDecl ReturnStmt StringLiteral
UnaryExprOrTypeTraitExpr UnaryOperator UnusedAttr VarDecl WhileStmt
""".split())


def children(node):
    return node.get("inner", ())


def peel(node):
    while node.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
        node, = children(node)
    return node


def target(node):
    ref = peel(children(node)[0]).get("referencedDecl", {})
    require(ref.get("kind") == "FunctionDecl", "indirect call in observed fixture")
    return ref["name"]


def literal(node):
    val = peel(node)
    require(val["kind"] == "StringLiteral", "expected a literal stdio argument")
    return val["value"]


def opening(args):
    path, mode = args
    name = literal(path)[1:-1]
    if name == "transfer.log":
        require(literal(mode) == '"a"', "wrong transfer mode")
    else:
        require(name in ("plain.search", "lookup.log"), "unknown output destination")
        choice = peel(mode)
        require(choice["kind"] == "ConditionalOperator", "wrong log opening")
        cond, start, more = children(choice)
        require(cond.get("opcode") == "==" and literal(start) == '"w"' and literal(more) == '"a"',
                "wrong output modes")
        left, right = map(peel, children(cond))
        require(left.get("referencedDecl", {}).get("name") == "row" and right.get("value") == "1",
                "wrong initial log row")
    return name


def bodies(tree):
    """Clang omits the current file until it changes. Use macro expansion locations."""
    current = None
    result = {}
    for decl in children(tree):
        loc = decl.get("loc", {})
        current = loc.get("expansionLoc", loc).get("file", current)
        if not current:
            continue
        path = Path(current)
        if path.is_absolute():
            require("/usr/include/" in current or "/lib/clang/" in current, "unrecognized SDK header")
            continue
        require(path.parent == Path(".") and decl["kind"] in TOP, "unexpected local declaration")
        if decl["kind"] != "FunctionDecl":
            continue
        for node in children(decl):
            require(node["kind"] != "AsmLabelAttr", "renamed local symbol")
            if node["kind"] != "CompoundStmt":
                continue
            name = decl["name"]
            require(name not in result, "unexpected local definition")
            result[name] = path.name, node
    return result


def helper_edges(functions, readback):
    """Check direct calls in the observers separately, in AST order.

    This covers the forwarding and logging sites, including the zero-size
    fwrite branch. It does not establish which branches execute.
    """
    edges = {
        "output_channel": "",
        "output_open": "fopen",
        "output_close": "output_channel ferror fclose",
        "output_record": "output_channel",
        "output_fprintf": "vfprintf output_record",
        "output_fputc": "fputc output_record",
        "output_fputs": "fputs output_record",
        "output_fwrite": "fwrite fwrite output_record",
        "output_finish": "fflush ferror fflush ferror fopen fwrite fclose",
    }
    if readback:
        edges["output_open"] = "readback_open"
        edges["output_close"] = "output_channel ferror readback_close"
        for op in ("vfprintf", "fputs", "fputc", "fwrite"):
            name = "output_"+op.removeprefix("v")
            edges[name] = edges[name].replace(op, "readback_"+op)
            edges["readback_"+op] = op+" readback_write"
        edges["output_record"] += " save_submission"
        edges["output_finish"] = edges["output_finish"].replace(" fclose", " readback_finish fclose")
        edges.update({
            "destination": "",
            "save_submission": "fileno",
            "readback_position": "fstat fileno fstat",
            "readback_open": "fopen fileno open readback_position save_submission",
            "readback_close": "destination readback_position save_submission fclose close",
            "readback_write": "destination fflush readback_position ftello pread save_submission",
            "readback_finish": "readback_position readback_position fopen fwrite fclose",
        })
    # Forwarding operands in the two sets of direct wrappers. The format
    # wrapper also supplies the va_list initialized from its caller's arguments.
    operands = {
        "output_open": "path mode", "output_close": "file", "output_fprintf": "file format args",
        "output_fputs": "text file", "output_fputc": "c file", "output_fwrite": "data size n file",
        "readback_open": "path mode", "readback_close": "f", "readback_vfprintf": "f fmt args",
        "readback_fputs": "s f", "readback_fputc": "c f", "readback_fwrite": "p width count f",
    }
    stdio = {"fopen", "fclose", "vfprintf", "fputs", "fputc", "fwrite"}
    other = EXTERNAL | {"strcmp", "strlen", "__builtin_va_start", "__builtin_va_end", "__builtin_va_copy",
                        "__builtin___vsnprintf_chk", "vsnprintf"}

    def visit(node):
        if node.get("kind") == "CallExpr":
            op = target(node)
            if op == "fprintf":
                _, handle, fmt, *_ = children(node)
                require(peel(handle).get("referencedDecl", {}).get("name") == "__stderrp"
                        and literal(fmt) == diagnostic, "unexpected raw observer write")
            elif op not in other:
                if fn in operands and (op in stdio or (fn in HELPERS and op in READERS)):
                    names = [peel(a).get("referencedDecl", {}).get("name") for a in children(node)[1:]]
                    require(names == operands[fn].split(), f"changed forwarding operands in {fn}")
                yield op
        for child in children(node):
            yield from visit(child)

    for fn, expected in edges.items():
        diagnostic = (r'"stdio readback line %d: %s\n"' if fn in READERS
                      else r'"output observer line %d: %s\n"')
        require(list(visit(functions[fn][1])) == expected.split(), f"changed observer calls in {fn}")


def typename(t):
    return t.get("desugaredQualType", t.get("qualType"))


def project(tree, redirected, readback=False):
    functions = bodies(tree)
    helpers = {n for n, (source, _) in functions.items() if source == OBSERVER}
    require(helpers == (HELPERS if redirected else set()), "wrong observer definitions")
    readers = {n for n, (source, _) in functions.items() if source == READBACK}
    require(readers == (READERS if readback else set()), "wrong readback definitions")
    if redirected:
        helper_edges(functions, readback)
    callers = set(functions) - helpers - readers
    require(callers.isdisjoint(EXTERNAL | WRAPPED.keys() | {"printf", "putchar", "fflush", "ferror", "scanf"}),
            "local function shadows library operation")
    require({"main", "store_entry", "lookup_begin", "plain_begin", "transfer_open"} <= callers,
            "incomplete table fixture")
    globals_ = {n["id"] for n in children(tree) if n.get("kind") == "VarDecl"}
    routes, opens, closes, clears, stdio = Counter(), Counter(), Counter(), Counter(), Counter()
    signatures = {}
    diagnostics = 0

    def stream(node):
        ref = peel(node).get("referencedDecl", {})
        name = ref.get("name")
        require(ref.get("id") in globals_ and name in ROUTES.keys() | STANDARD.keys(),
                "noncanonical stdio destination")
        return ROUTES.get(name, STANDARD.get(name))

    def call(node, parent):
        nonlocal diagnostics
        op = target(node)
        args = list(children(node)[1:])
        if op in callers or op in EXTERNAL:
            return op, args
        if op in ("fflush", "ferror", "scanf"):
            if op == "scanf":
                require(literal(args[0]) in ('"%zu"', '" %c"'), "unexpected input format")
            else:
                dst = stream(args.pop())
                require(dst == ("stdout" if op == "fflush" else "stdin"), "bad stream state")
            stdio[op] += 1
            return op, args
        if redirected:
            require(op in WRAPPED.values(), f"unredirected or unknown call {op}")
            op = next(k for k in WRAPPED if WRAPPED[k] == op)
        else:
            require(op in WRAPPED or op in ("printf", "putchar"), f"unknown output call {op}")
        if op == "fopen":
            dst = opening(args)
            require(parent.get("opcode") == "=" and stream(children(parent)[0]) == dst,
                    "log opened on wrong handle")
            opens[dst] += 1
        elif op == "fclose":
            dst = stream(args.pop())
            closes[dst] += 1
        else:
            if op in ("printf", "putchar"):
                op, dst = ("fprintf" if op == "printf" else "fputc"), "stdout"
            else:
                dst = stream(args.pop(0 if op == "fprintf" else -1))
            if op == "fprintf":
                fmt = literal(args[0])
                require(re.fullmatch(r'[^%]*(?:%(?:zu|lu|llu|[cuds])[^%]*)*', fmt)
                        and fmt.count("%") == len(args)-1, "unsupported output format")
                if fmt == r'"table call %zu line %d: %s\n"':
                    diagnostics += 1
                    # prepare adds one line after the includes in the main file.
                    # Clang folds CHECK's __LINE__ to a literal at its expansion.
                    if redirected and origin == "table_cases.c":
                        require(args[2]["kind"] == "IntegerLiteral", "missing diagnostic line")
                        args[2] = {**args[2], "value": str(int(args[2]["value"])-1)}
            routes[dst] += 1
        stdio[op] += 1
        return (op, dst), args

    def view(node, parent=None):
        if not node:
            return ()  # missing clause of a for-loop
        kind = node["kind"]
        require(kind in NODES and "array_filler" not in node, f"unsupported caller syntax {kind}")
        if kind == "ParenExpr":  # putchar(c) adds parentheses around c.
            return view(children(node)[0], node)
        if kind == "CallExpr":
            key, args = call(node, parent)
            return key, typename(node["type"]), tuple(view(a, node) for a in args)
        # Outside calls the only permitted stream uses are null checks,
        # initialization from the corresponding open, and clearing the handle.
        if kind == "ImplicitCastExpr" and parent.get("opcode") in ("!", "&&"):
            if peel(node).get("referencedDecl", {}).get("name") in ROUTES:
                return "test", stream(node)
        ref = node.get("referencedDecl", {})
        if ref.get("name") in ROUTES.keys() | STANDARD.keys():
            require(ref["name"] in ROUTES and parent.get("opcode") == "="
                    and children(parent)[0] is node, "unaccounted stream use")
            rhs = children(parent)[1]
            if rhs.get("castKind") == "NullToPointer":
                clears[stream(node)] += 1
            else:
                op = "output_open" if redirected else "fopen"
                require(rhs["kind"] == "CallExpr" and target(rhs) == op, "unaccounted stream assignment")
        require(ref.get("kind") != "FunctionDecl" or ref["name"] in callers,
                "function address in observed fixture")
        return (kind, typename(node.get("type", {})), ref.get("name"),
                typename(node.get("argType", {})), node.get("field", {}).get("name"),
                *(node.get(k) for k in ("name", "value", "opcode", "castKind", "isPostfix", "isArrow",
                                       "storageClass", "hasElse")),
                tuple(view(a, node) for a in children(node)))

    for fn in sorted(callers):
        origin, body = functions[fn]
        if redirected and fn == "main":
            *prefix, finish, end = children(body)
            require(finish["kind"] == "CallExpr" and target(finish) == "output_finish"
                    and end["kind"] == "ReturnStmt", "misplaced output_finish")
            body = {**body, "inner": [*prefix, end]}
        signatures[fn] = origin, view(body)
    require(opens == closes == clears == Counter(ROUTES.values()), "incomplete log lifecycle")
    require(set(routes) == {*ROUTES.values(), "stderr", "stdout"}, "missing output channel")
    return signatures, dict(functions=len(callers), observer_functions=len(helpers),
                            writes=sum(routes.values()), check_diagnostics=diagnostics,
                            readback_functions=len(readers), destinations=dict(routes), stdio=dict(stdio))


def parse(work, fixture, reuse, sanitize, redirected, readback=False):
    (work / "table_cases.c").write_text(fixture)
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS",
             "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS"]
    if reuse:
        flags.append("-DREUSE_ARENA")
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    flags += ["-Xclang", "-ast-dump=json", "-fsyntax-only", "table_cases.c"]
    ast = subprocess.check_output(flags, cwd=work)
    return project(json.loads(ast), redirected, readback)


def match(expected, actual):
    require(expected.keys() == actual.keys(), "changed caller definitions")
    for fn in expected:
        require(expected[fn] == actual[fn], f"changed caller AST in {fn}")


def audit(directory, layout, sanitize=False, *, readback=False, controls=False):
    """Check a fixture after local_guard_capture.install and any layout edits.

    Reproduce the installation in an isolated copy. Removing the two inserted
    lines gives the original table driver, including its original line numbers.
    Only the CHECK diagnostic line numbers in that driver are rebased.
    """
    require(layout in ("System", "Reuse", "Fresh"), "unknown layout")
    with tempfile.TemporaryDirectory(prefix="table-sites-") as tmp:
        work = Path(tmp)
        for src in directory.glob("*.c"):
            shutil.copyfile(src, work / src.name)
        installed = (work / "table_cases.c").read_text()
        original = installed.replace(local_output.INCLUDE, "").replace(local_output.FINISH, "")
        require(local_output.prepare(work, original) == installed, "wrong output observer placement")
        if readback:
            import local_submission_capture
            local_submission_capture.install(work)
        for name in [OBSERVER] + ([READBACK] if readback else []):
            require((work / name).read_bytes() == (directory / name).read_bytes(), f"changed {name}")
        fresh = "size_t i = owner - 1;" in (work / "arena_observe.c").read_text()
        require(fresh == (layout == "Fresh"), "wrong arena variant")
        reuse = layout != "System"
        before, _ = parse(work, original, reuse, sanitize, False)
        after, stats = parse(work, installed, reuse, sanitize, True, readback)
        match(before, after)
        # Pin the reviewed inventory, including dormant and failure branches.
        writes = {"System": 173, "Reuse": 179, "Fresh": 178}[layout]
        require(stats["functions"] == (114 if reuse else 110) and stats["writes"] == writes
                and stats["check_diagnostics"] == (96 if reuse else 91)
                and stats["destinations"] == {"stderr": writes-56, "stdout": 24, "plain.search": 8,
                                              "lookup.log": 12, "transfer.log": 12}
                and stats["stdio"] == {"fprintf": writes-38, "fputs": 13, "fputc": 19, "fwrite": 6,
                                      "fopen": 3, "fclose": 3, "fflush": 3, "scanf": 2, "ferror": 1},
                "review direct stdio inventory")
        if controls:
            stats["controls"] = mutations(work, before, reuse, sanitize, readback)
        return stats


def mutations(work, before, reuse, sanitize, readback):
    """Compile altered sources and require the expected rejection at the AST level."""
    edits = [
        (OBSERVER, "output_record(file, &b, 1);", "", "changed observer calls in output_fputc"),
        ("arena_observe.c", "e.id, e.address, e.size", "e.size, e.address, e.id",
         "changed caller AST in print_events"),
        ("plain_observe.c", 'fopen("plain.search"', 'fopen("lookup.log"', "log opened on wrong handle"),
        ("plain_observe.c", "static FILE *plain_log;", "#undef fprintf\nstatic FILE *plain_log;",
         "unredirected or unknown call fprintf"),
    ]
    for statement, reason in [
        ('puts("untracked");', "unredirected or unknown call puts"),
        ('stdout = stderr;', "unaccounted stream use"),
        ('void (*relay)(void) = print_events; relay();', "indirect call in observed fixture"),
        ('printf("%p", (void *)0);', "unsupported output format"),
    ]:
        edits.append(("table_cases.c", local_output.FINISH, statement+"\n"+local_output.FINISH, reason))

    for filename, anchor, replacement, reason in edits:
        path = work / filename
        source = path.read_text()
        require(source.count(anchor) == 1, f"review {filename} control")
        path.write_text(source.replace(anchor, replacement))
        try:
            changed, _ = parse(work, (work / "table_cases.c").read_text(), reuse, sanitize, True, readback)
            match(before, changed)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError(f"accepted altered C: {replacement}")
        finally:
            path.write_text(source)
    return len(edits)


def check(history, sanitize=False, controls=True, *, readback=False):
    import local_guard_capture as guard
    import plain_capture

    with tempfile.TemporaryDirectory(prefix="table-sites-run-") as tmp:
        directory = Path(tmp)
        source, fixture = guard.prepare(directory, history)
        guard.install(directory, guard.instrument(source), fixture)
        if readback:
            import local_submission_capture
            local_submission_capture.install(directory)
        results = {}
        for layout in ("System", "Reuse", "Fresh"):
            if layout == "Fresh":
                arena = directory / "arena_observe.c"
                arena.write_text(plain_capture.fresh_slots(arena.read_text()))
            results[layout] = audit(directory, layout, sanitize, readback=readback,
                                    controls=controls and layout == "System")
            print(layout, json.dumps(results[layout], sort_keys=True), flush=True)
        return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--readback", action="store_true")
    args = parser.parse_args()
    check(args.history, args.sanitize, args.controls, readback=args.readback)
