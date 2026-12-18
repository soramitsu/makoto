"""Check the shared event clock and observer state in the direct table TU.

Accept ordinary reads, plus the exact modifying and array-decay expressions
below. Reject other lvalue uses, including taking the address of a counter.
This is a structural check on this harness, not a C aliasing analysis.
"""
from retry_c import require


def walk(node, parent=None):
    yield node, parent
    for child in node.get("inner", ()):
        yield from walk(child, parent if node.get("kind") == "ParenExpr" else node)


def bodies(unit):
    return {fn["name"]: body["inner"] for fn in unit["inner"] if fn.get("kind") == "FunctionDecl"
            for body in fn.get("inner", ()) if body.get("kind") == "CompoundStmt"}


def check(unit, observed):
    from local_memory_sites import tree

    names = {"row": "size_t", "inside": "int", "event_count": "size_t", "events": "ArenaEvent[80]"}
    if observed:
        names.update(transfer_tick="size_t", transfer_width="size_t", transfer_log="FILE *",
                     lookup_log="FILE *", plain_log="FILE *")
    globals_ = {v["name"]: v for v in unit["inner"] if v.get("kind") == "VarDecl" and v.get("name") in names}
    require(globals_.keys() == names.keys(), "missing clock declaration")
    for name, decl in globals_.items():
        require(decl.get("storageClass") == "static" and decl["type"]["qualType"] == names[name]
                and not decl.get("inner"), f"changed clock declaration {name}")

    body = bodies(unit)
    allowed = set()

    def site(node, expected, label):
        require(tree(node) == expected, f"changed clock site {label}")
        allowed.update(id(n) for n, _ in walk(node) if n.get("kind") == "DeclRefExpr")

    # Validate both operations on events as well as the increment and reset.
    record = ("InitListExpr", "ArenaEvent", "op", (".", ("*", "b"), "id"),
              ("cast", "uintptr_t", (".", ("*", "b"), "ptr")), (".", ("*", "b"), "size"))
    capture, emit = body["capture_event"], body["print_events"]
    require(len(capture) == len(emit) == 2, "changed clock bodies")
    write = "output_fprintf" if observed else "fprintf"
    match tree(capture[0]):
        case ("DoStmt", ("CompoundStmt", ("IfStmt", ("!", ("<", "event_count", ("enum", "LIMIT"))),
              ("CompoundStmt", ("call", fn, "__stderrp", str(), "row", int(), str()), ("call", "exit", 1)))), 0):
            require(fn == write, "changed clock diagnostic")
        case _:
            raise ValueError("changed clock bound")
    site(capture[1], ("=", ("[]", "events", ("post++", "event_count")),
                      ("CompoundLiteralExpr", "ArenaEvent", record)), "append")
    output = ("call", write, "__stderrp", r'"%c %zu %lu %zu\n"',
              (".", "e", "op"), (".", "e", "id"), (".", "e", "address"), (".", "e", "size"))
    site(emit[0], ("ForStmt", ("VarDecl", "i", "size_t", 0), (None,), ("<", "i", "event_count"),
                   ("++", "i"), ("CompoundStmt", ("VarDecl", "e", "ArenaEvent", ("[]", "events", "i")), output)),
         "emit")
    site(emit[1], ("=", "event_count", 0), "reset")
    site(body["fresh"][-2], ("call", "capture_event", ord("A"), "b"), "allocation")
    site(body["release"][2], ("call", "capture_event", ord("F"), "b"), "release")

    main = body["main"]
    loops = [i for i, stmt in enumerate(main) if stmt.get("kind") == "ForStmt"]
    require(len(loops) == 1, "changed clock loop")
    loop = main[loops[0]]["inner"]
    site(loop[0], ("=", "row", 1), "first row")
    site(loop[2], ("<=", "row", "count"), "row bound")
    site(loop[3], ("++", "row"), "next row")
    run = loop[4]["inner"]
    site(run[24 if observed else 22], ("=", "inside", 1), "enter")
    site(run[30 if observed else 24], ("=", "inside", 0), "leave")
    site(run[-2], ("call", "print_events"), "row flush")
    site(main[loops[0]+7], ("call", "print_events"), "cleanup flush")
    if observed:
        site(body["transfer_begin"][2], ("=", "transfer_tick", "event_count"), "tick")
        site(body["transfer_begin"][3], ("=", "transfer_width", "n"), "width")
        mode = ("ConditionalOperator", "char *", ("==", "row", 1), '"w"', '"a"')
        for log, path, start, end in (
            ("transfer_log", '"transfer.log"', "transfer_open", "transfer_close"),
            ("lookup_log", '"lookup.log"', "lookup_begin", "lookup_end"),
            ("plain_log", '"plain.search"', "plain_begin", "plain_result"),
        ):
            site(body[start][1], ("=", log, ("call", "output_open", path, '"a"' if log == "transfer_log" else mode)), start)
            site(body[end][-1], ("=", log, ("cast", "void *", 0)), end)

    for node, parent in walk(unit):
        if node.get("kind") in ("VarDecl", "ParmVarDecl", "EnumConstantDecl") and node.get("name") in names:
            require(globals_[node["name"]] is node, "shadowed clock declaration")
        if node.get("kind") != "DeclRefExpr":
            continue
        decl = node["referencedDecl"]
        name = decl.get("name")
        if name in names:
            require(decl["id"] == globals_[name]["id"], "wrong clock binding")
            require(id(node) in allowed or parent.get("castKind") == "LValueToRValue",
                    f"unexpected clock lvalue {name}")
        if name in ("capture_event", "print_events"):
            require(id(node) in allowed, "extra clock operation")


def controls(unit, observed):
    """Mutate the parsed AST only, restoring every edit before the next check."""
    from copy import deepcopy

    body = bodies(unit)
    append = body["capture_event"][1]
    increment = next(n for n, _ in walk(append) if n.get("opcode") == "++")
    reset = next(n for n, _ in walk(body["print_events"][1]) if n.get("kind") == "IntegerLiteral")
    row = next(n for n in unit["inner"] if n.get("name") == "row")
    ref = next(n for n, _ in walk(append) if n.get("referencedDecl", {}).get("name") == "event_count")

    def reject(expected):
        try:
            check(unit, observed)
        except ValueError as error:
            if str(error) != expected:
                raise
        else:
            raise ValueError(f"accepted control for {expected}")

    insertions = [
        (increment, "unexpected clock lvalue event_count"),
        (dict(increment, opcode="&", isPostfix=False), "unexpected clock lvalue event_count"),
        (dict(row, id="shadow"), "shadowed clock declaration"),
        (body["fresh"][-2], "extra clock operation"),
    ]
    for stmt, reason in insertions:
        body["main"].append(deepcopy(stmt))
        try:
            reject(reason)
        finally:
            body["main"].pop()
    edits = [
        (increment, "isPostfix", False, "changed clock site append"),
        (reset, "value", "1", "changed clock site reset"),
        (ref["referencedDecl"], "id", row["id"], "wrong clock binding"),
    ]
    for node, key, value, reason in edits:
        old = node[key]
        node[key] = value
        try:
            reject(reason)
        finally:
            node[key] = old
    return len(insertions) + len(edits)
