"""Prepare the two checked System-layout C trees for the table interpreter."""
from pathlib import Path
import tempfile

import local_c_layout as layout
import local_memory_sites as sites
from retry_c import require


CONSTANTS = {"ROWS": 35, "LIMIT": 80, "MAX_BYTES": 8, "MAX_CHAIN": 8, "size": 0, "old_size": 0}


def constants(unit):
    bindings = {}
    for decl in unit["inner"]:
        if decl["kind"] != "EnumDecl":
            continue
        for item in decl.get("inner", ()):
            name = item.get("name")
            if name in CONSTANTS:
                expr = item.get("inner", ())
                require(name not in bindings and item["kind"] == "EnumConstantDecl"
                        and item["type"]["qualType"] == "int" and len(expr) == 1
                        and expr[0]["kind"] == "ConstantExpr" and expr[0].get("value") == str(CONSTANTS[name]),
                        f"changed table constant {name}")
                bindings[name] = item["id"]
    require(bindings.keys() == CONSTANTS.keys(), "missing table constants")
    return bindings


def walk(node):
    yield node
    for child in node.get("inner", ()):
        yield from walk(child)


def select(unit, parsed):
    """Preserve source order and Clang IDs. Stdio internals are separate primitives."""
    bindings = constants(unit)
    reached, _ = sites.closure(parsed[0])
    names = {f for f in reached if not f.startswith(("readback_", "output_"))
             and f not in ("destination", "save_submission")}
    functions = {d["id"] for d in unit["inner"] if d["kind"] == "FunctionDecl" and d["name"] in names
                 and any(n["kind"] == "CompoundStmt" for n in d.get("inner", ()))}
    require(len(functions) == len(names), "missing table function definition")
    referenced = set()
    for fn in unit["inner"]:
        if fn.get("id") not in functions:
            continue
        for n in walk(fn):
            kind = n.get("kind")
            if kind == "DeclRefExpr":
                ref = n["referencedDecl"]
                if ref["kind"] == "VarDecl":
                    referenced.add(ref["id"])
                if ref["kind"] == "EnumConstantDecl":
                    require(bindings.get(ref["name"]) == ref["id"], "unknown or shadowed table constant")
            elif kind in ("VarDecl", "ParmVarDecl", "InitListExpr"):
                layout.sizeof(n["type"]["qualType"])
            elif kind == "MemberExpr":
                base = n["inner"][0]["type"]["qualType"]
                layout.offset(base.rsplit("*", 1)[0] if n["isArrow"] else base, n["name"])
            elif kind == "UnaryExprOrTypeTraitExpr" and "argType" in n:
                layout.sizeof(n["argType"]["qualType"])

    declarations = []
    for d in unit["inner"]:
        if d["kind"] == "VarDecl" and d["id"] in referenced:
            layout.sizeof(d["type"]["qualType"])
            declarations.append(d)
        elif d.get("id") in functions:
            declarations.append(d)
    return declarations, {"functions": len(functions), "globals": len(declarations) - len(functions),
                          "reachable": len(reached), "constants": len(bindings)}


def build(history: Path, live=None) -> tuple[list, list, dict]:
    with tempfile.TemporaryDirectory(prefix="table-c-trees-") as temp:
        plain, observed = sites.prepare_sources(Path(temp), history, readback=True)
        stats, trees, parsed = {}, [], []
        for name, directory in (("plain", plain), ("observed", observed)):
            checks = layout.verify(directory)
            unit = sites.clang_unit(directory)
            model = sites.parse_unit(unit, observed=name == "observed")
            declarations, counts = select(unit, model)
            stats[name] = {**counts, "layout_assertions": checks}
            trees.append(declarations)
            parsed.append(model)
        _, _, reads = sites.check(*parsed, reuse=False, readback=True)
        stats["projection"] = dict(reads)
        if live is not None:
            live(plain, observed)
        return trees[0], trees[1], stats
