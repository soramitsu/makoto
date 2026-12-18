"""Check direct table memory sites in the preprocessed C used by the fixture.

Compare the original table harness with its observed version. This is a
syntactic projection of a fixed set of calls and assignments, using names
and comparing lvalue reads before erasing other implicit casts. The
compiler, helper semantics and observational purity of ancillary probes
remain trusted.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import local_clock_sites
import local_guard_capture as guards
import local_submission_capture
import plain_capture
from retry_c import require

HERE = Path(__file__).resolve().parent


def tree(node, typed=False):
    """Keep control structure, named operands, operators and explicit casts."""
    kind = node.get("kind")
    require("array_filler" not in node, "unsupported aggregate initializer")
    args = tuple(tree(child, typed) for child in node.get("inner", []))
    if typed and node.get("castKind") == "LValueToRValue":
        source = node["inner"][0]["type"]["qualType"]
        require("volatile" not in source and "_Atomic" not in source, "observable read in projection")
        return ("load", source, node["type"]["qualType"], args[0])
    if kind in ("ImplicitCastExpr", "ParenExpr"):
        return args[0]
    if kind == "DeclRefExpr":
        decl = node["referencedDecl"]
        if decl["kind"] == "FunctionDecl":
            return ("fn", decl["name"])
        if decl["kind"] == "EnumConstantDecl":
            return ("enum", decl["name"])
        return decl["name"]
    if kind == "CallExpr":
        callee, *params = args
        require(isinstance(callee, tuple) and callee[0] == "fn", "indirect call in table fixture")
        name = callee[1]
        # Darwin's fortified headers pass the destination to object_size.
        if name in ("__builtin___memcpy_chk", "__builtin___memmove_chk"):
            require(len(params) == 4 and params.pop() == ("call", "__builtin_object_size", params[0], 0),
                    "unexpected checked copy bound")
            name = "memcpy" if name == "__builtin___memcpy_chk" else "memmove"
        call = ("call", name, *params)
        if typed and name in ("lookup_read", "lookup_bucket", "lookup_candidate"):
            # These three wrappers replace an implicit load with a read
            # through a pointer parameter. Check the original object type
            # under the address operator and the actual wrapper return type.
            addr = node["inner"][-1]
            while addr["kind"] in ("ParenExpr", "ImplicitCastExpr"):
                addr = addr["inner"][0]
            require(addr.get("opcode") == "&", "unexpected lookup operand")
            return ("load", addr["inner"][0]["type"]["qualType"], node["type"]["qualType"], call)
        return call
    if kind in ("CharacterLiteral", "IntegerLiteral"):
        return int(node["value"])
    if kind == "StringLiteral":
        return node["value"]
    if kind == "UnaryExprOrTypeTraitExpr":
        return (node["name"], node["argType"]["qualType"] if "argType" in node else args[0])
    if kind == "MemberExpr":
        return (".", ("*", args[0]) if node["isArrow"] else args[0], node["name"])
    if kind == "ArraySubscriptExpr":
        return ("[]", *args)
    if kind == "CStyleCastExpr":
        return ("cast", node["type"]["qualType"], *args)
    if kind == "DeclStmt" and len(args) == 1:
        return args[0]
    if "opcode" in node:
        return (("post" if node.get("isPostfix") else "") + node["opcode"], *args)
    require(kind in (None, "BreakStmt", "CompoundLiteralExpr", "CompoundStmt", "ConditionalOperator",
                     "ContinueStmt", "DeclStmt", "DoStmt", "ForStmt", "IfStmt", "ImplicitValueInitExpr",
                     "InitListExpr", "ReturnStmt", "UnusedAttr", "VarDecl", "WhileStmt"),
            f"unreviewed C syntax {kind}")
    attrs = []
    if "name" in node:
        attrs.append(node["name"])
    if "type" in node:
        attrs.append(node["type"]["qualType"])
    if "field" in node:
        attrs.append(node["field"]["name"])
    return (kind, *attrs, *args)


def byte_loads(node):
    """Inventory direct one-byte lvalue reads before dropping implicit casts.

    Taking a subscript's address is different from reading it. Look at
    Clang's conversion of the lvalue, including uses nested in expressions.
    This does not expand aggregate copies or library implementations.
    """
    if node.get("castKind") == "LValueToRValue":
        ty = node["type"]
        kind = ty.get("desugaredQualType", ty["qualType"])
        if kind in ("char", "unsigned char", "signed char"):
            expr = tree(node)
            if isinstance(expr, tuple) and expr[0] in ("[]", "*"):
                yield kind, expr
    for child in node.get("inner", ()):
        yield from byte_loads(child)


def load_sites(original, measured, before, after, observed, readback):
    """Separate table reads, driver diagnostics, and reads introduced by the probes."""
    generated = ("[]", (".", (".", ("*", "v0"), "f0"), "ptr"), "v2")
    hash_byte = ("[]", (".", (".", "key", "f0"), "ptr"), "i")
    sample = ("[]", (".", ("*", "f"), "bytes"), "j")
    byte = "unsigned char"

    def images(data, alphabet):
        return [(char, access) for op, mask in ((">>", 4), ("&", 15)) for char, access in
                (("char", ("[]", alphabet, (op, data, mask))), (byte, data))]

    common = {"mk_fn33": [(byte, generated)], "bytes": [(byte, ("[]", (".", "v", "ptr"), "i"))],
              "little": [(byte, ("[]", "raw", "i"))], "print_fields": images(sample, "hex")}
    baseline = {**common, "main": [(byte, hash_byte)]}
    traced = {**common, "lookup_read": [(byte, ("*", "p"))],
              "lookup_candidate": [(byte, ("[]", (".", ("*", "v"), "ptr"), "i"))],
              "output_record": [(byte, ("[]", "bytes", "i"))]*2,
              "transfer_hex": images(("[]", "p", "i"), "alphabet")}
    if readback:
        traced["readback_open"] = [("char", ("[]", "mode", 0))]
    for loads, reached, expected in ((original, before, baseline), (measured, after, traced)):
        actual = {name: loads[name] for name in reached if loads[name]}
        changed = {k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k)}
        require(not changed, f"changed byte loads in {sorted(changed)}")

    require(observed["mk_fn33"][-3:] == (("=", "v3", generated),
            ("call", "plain_load", "v0", "v1", "v2", "v3"), ("ReturnStmt", "v3")),
            "changed generated byte observation")
    site = observed["plain_load"]
    require(len(site) == 4 and site[1:3] == (("call", "plain_site", ord("R")), ("call", "plain_key", "key")),
            "changed generated load marker")
    checked_write(site[3], "plain_log", " %llu %llu %u\n", "requested", "actual",
                  ("cast", "unsigned int", "value"))

    calls = [x for x in nodes(observed["main"]) if x[:2] == ("call", "lookup_read")]
    require(calls == [("call", "lookup_read", "i", ("&", hash_byte))], "changed lookup byte address or index")
    site = observed["lookup_read"]
    require(len(site) == 5 and site[1:3] == (("VarDecl", "byte", "uint8_t", ("*", "p")),
            ("call", "lookup_site", ord("H"))) and site[4] == ("ReturnStmt", "byte"),
            "changed caller byte observation")
    checked_write(site[3], "lookup_log", " %zu %lu %u", "i", ptr("p"), ("cast", "unsigned int", "byte"))


def clang_unit(directory, reuse=False, sanitize=False):
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS",
             "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS"]
    if reuse:
        flags.append("-DREUSE_ARENA")
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    result = subprocess.run([*flags, "-fsyntax-only", "-Xclang", "-ast-dump=json", "table_cases.c"],
                            cwd=directory, stdout=subprocess.PIPE, check=True)
    return json.loads(result.stdout)


def parse(directory, reuse, sanitize, *, observed=True, clock_controls=False):
    return parse_unit(clang_unit(directory, reuse, sanitize), observed=observed, clock_controls=clock_controls)


def parse_unit(unit, *, observed=True, clock_controls=False):
    """Check the actual syntax tree that will also be used by the interpreter."""
    funcs, signatures, zeros, loads, bodies = {}, {}, {}, {}, {}
    local_clock_sites.check(unit, observed)
    if clock_controls:
        count = local_clock_sites.controls(unit, observed)
        variant = "observed" if observed else "original"
        print(f"Rejected {count} mutations of {variant} clock syntax.", flush=True)
    for decl in unit["inner"]:
        if decl["kind"] == "EnumDecl":
            for item in decl.get("inner", []):
                if item.get("name") in ("size", "old_size"):
                    zeros[item["name"]] = item["inner"][0].get("value")
        if decl["kind"] != "FunctionDecl":
            continue
        for body in decl.get("inner", []):
            # A declaration can have attributes after its body.
            if body["kind"] == "CompoundStmt":
                name = decl["name"]
                require(name not in funcs, "duplicate C definition")
                loads[name] = list(byte_loads(body))
                funcs[name] = tree(body)
                bodies[name] = body
                params = tuple(c.get("name") for c in decl["inner"] if c["kind"] == "ParmVarDecl")
                signatures[name] = decl["type"]["qualType"], params
    require(zeros == {"size": "0", "old_size": "0"}, "nonzero release fallback")
    reached, _ = closure(funcs)
    typed = {n: tree(bodies[n], typed=True) for n in reached
             if n.startswith("mk_") or n in ("main", "checked_release", "release")}
    return funcs, signatures, loads, typed


def nodes(expr):
    if isinstance(expr, tuple):
        yield expr
        for sub in expr[1:]:
            yield from nodes(sub)


LIBRARY = set("""
    calloc malloc free memcpy memcmp memmove memset strcmp strlen exit scanf printf putchar fopen fclose ferror
    fprintf fputc fputs fwrite vfprintf vsnprintf fflush open close ftello fileno fstat pread __builtin_object_size
    __builtin_va_start __builtin_va_end __builtin_va_copy __builtin___vsnprintf_chk __builtin___memset_chk
    __asan_poison_memory_region __asan_unpoison_memory_region
""".split())


def closure(funcs):
    """Visit calls inside arguments and conditions, including both branches."""
    reached, pending = set(), ["main"]
    calls = Counter()
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        for node in nodes(funcs[name]):
            if node[0] == "call":
                calls[name, node[1]] += 1
                if node[1] in funcs:
                    pending.append(node[1])
                else:
                    require(node[1] in LIBRARY, f"unreviewed external operation {node[1]}")
    return reached, calls


def inventory(calls, observed, reuse, readback=False):
    # Distinguish harness checks and the journal itself from generated moves.
    expected = Counter({("capture_field", "memcpy"): 1, ("input", "memcpy"): 1,
                        ("check_bytes", "memcmp"): 1, ("checked_release", "release"): 1,
                        ("finish_arena" if reuse else "release", "free"): 1,
                        ("mk_heap_free", "checked_release"): 1, ("mk_heap_realloc", "checked_release"): 1})
    if readback:
        expected["save_submission", "memcpy"] = 1
    if observed:
        expected.update({("transfer_copy", "memcpy"): 1, ("transfer_copy", "memmove"): 1,
                         ("transfer_copy", "transfer_begin"): 1, ("transfer_copy", "transfer_end"): 1,
                         ("lookup_compare", "memcmp"): 1, ("main", "lookup_compare"): 1,
                         ("output_record", "memcpy"): 1, ("mk_heap_realloc", "transfer_copy"): 1,
                         ("mk_fn32", "transfer_copy"): 1, ("mk_heap_realloc", "transfer_free"): 1,
                         ("mk_heap_free", "transfer_free"): 1})
        for f, count in [("mk_fn28", 1), ("mk_fn30", 2), ("mk_fn32", 1)]:
            expected[f, "transfer_begin"] = expected[f, "transfer_end"] = count
    else:
        expected.update({("mk_heap_realloc", "memcpy"): 1, ("mk_fn32", "memmove"): 1, ("main", "memcmp"): 1})
    watched = {name for _, name in expected}
    found = Counter({k: v for k, v in calls.items() if k[1] in watched})
    require(expected == found, f"memory site mismatch: missing {expected-found}, extra {found-expected}")


def brackets(name, block):
    """Verify probe adjacency inside the same compound statement before erasure."""
    for i, site in enumerate(block):
        match site:
            case ("call", "transfer_begin", code, ("&", src), ("sizeof", width)):
                require(i+2 < len(block), "missing transfer statement")
                match block[i+1]:
                    case ("=", dst, value):
                        size = value
                    case ("VarDecl", dst, typ, value):
                        size = typ if code == 3 else value
                    case _:
                        raise ValueError("missing bracketed assignment")
                require(src == value and size == width and block[i+2] == ("call", "transfer_end", ("&", dst)),
                        "wrong assignment observation")
                require((name, code, dst) in (
                    ("mk_fn28", 1, ("[]", (".", ("*", "v0"), "ptr"), (".", ("*", "v0"), "len"))),
                    ("mk_fn30", 2, (".", ("*", "v0"), "f1")), ("mk_fn30", 5, "previous"),
                    ("mk_fn32", 3, "removed")), "wrong assignment kind")
                yield name, code
            case ("call", "transfer_free", code, p, extent, align):
                old = name == "mk_heap_realloc"
                size = ("+", ("enum", "size"), "old_size") if old else ("+", "size", ("enum", "old_size"))
                require((code, p, extent, align) == (0 if old else 1, "p", "old_size" if old else "size", "align")
                        and i+1 < len(block) and block[i+1] == ("call", "checked_release", p, size, align),
                        "release and observer disagree")
                yield name, code


PROBES = {"local_sample", "header_word", "header_image", "plain_begin", "plain_hash", "plain_result",
          "plain_bucket", "plain_compare", "plain_load", "transfer_search", "transfer_begin", "transfer_end",
          "transfer_free", "lookup_begin", "lookup_hash", "lookup_end", "output_finish"}


def erasable(*operands):
    """Reject nested calls, assignments, increments and all unfamiliar syntax."""
    allowed = {"load", "&", "*", ".", "[]", "sizeof", "cast", "enum", "!", "&&", "<="}
    require(all(n[0] in allowed for arg in operands for n in nodes(arg)), "unsupported erased operand")


def project(name, x):
    if not isinstance(x, tuple):
        return x
    match x:
        case ("CompoundStmt", *body):
            kept = [project(name, stmt) for stmt in body]
            if len(body) == 2 and body[1] in (("call", "lookup_hash", "slot"),
                                             ("call", "lookup_hash", ("load", "size_t", "size_t", "slot"))):
                return kept[0]
            return ("CompoundStmt", *(s for s in kept if s is not None))
        case ("IfStmt", condition, ("call", "local_sample", *args)):
            # These five whole if statements disappear, including their tests.
            match condition:
                case ("call", "local_guard", 7 | 9, ("!", ("!", test))):
                    erasable(test, *args)
                case _:
                    erasable(condition, *args)
            return None
        case ("call", fn, *args) if fn in PROBES:
            erasable(*args)
            return None
        case ("call", "local_guard" | "local_limit", *metadata, ("!", ("!", test))):
            erasable(*metadata)
            return project(name, test)
        case ("call", "lookup_predicate", *metadata, test):
            erasable(*metadata)
            return project(name, test)
        case ("call", "lookup_read" | "lookup_candidate" | "lookup_bucket", *metadata, ("&", obj)):
            erasable(*metadata)
            return obj
        case ("call", "lookup_compare", *args):
            return ("call", "memcmp", *args)
        case ("call", "transfer_copy", kind, dst, src, width):
            require((name, kind) in (("mk_heap_realloc", 0), ("mk_fn32", 4)), "wrong move kind")
            return ("call", "memcpy" if kind == 0 else "memmove", dst, src, width)
        case ("call", "output_fprintf", "__stdoutp" | "stdout" | ("load", _, _, "__stdoutp" | "stdout"), *args):
            return ("call", "printf", *args)
        case ("call", "output_fputc", arg, "__stdoutp" | "stdout" | ("load", _, _, "__stdoutp" | "stdout")):
            return ("call", "putchar", arg)
        case ("call", "output_fputs", *args):
            return ("call", "fputs", *args)
        case ("call", "output_fprintf" | "fprintf", sink, fmt, row, int(), text) if row in (
                "row", ("load", "size_t", "size_t", "row")):
            return ("diagnostic", sink, fmt, row, text)
    return tuple(project(name, sub) for sub in x)


def projected_reads(raw, observed, names):
    """Compare the positions and types of reads, including inside larger expressions."""
    counts = Counter()
    for name in sorted(names):
        original = project(name, raw[name])
        traced = project(name, observed[name])
        require(original == traced, f"changed typed reads in {name}")
        for op in nodes(original):
            if op[0] == "load":
                counts["loads"] += 1
                if isinstance(op[-1], tuple) and op[-1][0] in (".", "*", "[]"):
                    counts["memory"] += 1
            elif op[0] in ("++", "--", "post++", "post--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", ">>=", "<<="):
                counts["updates"] += 1
    return counts


def checked(stmt):
    """Require the whole CHECK control path, including exit on failure."""
    match stmt:
        case ("DoStmt", ("CompoundStmt", ("IfStmt", ("!", test), ("CompoundStmt",
                ("call", "output_fprintf", "__stderrp" | "stderr", _, "row", int(), str()),
                ("call", "exit", 1)))), 0):
            return test
        case _:
            raise ValueError("missing observer check")


def checked_write(stmt, sink, fmt, *args):
    # The Darwin SDK expands PRIuPTR to lu and PRIu64 to llu.
    require(checked(stmt) == (">", ("call", "output_fprintf", sink, json.dumps(fmt), *args), 0),
            "changed emitted operands")


def ptr(name):
    return ("cast", "uintptr_t", name)


def hex_writer(body):
    """Account for both nibbles of each indexed byte, including empty images."""
    require(len(body) == 8 and body[1:4] == (
        ("VarDecl", "p", "const unsigned char *", "data"),
        ("VarDecl", "alphabet", "const char[17]", '"0123456789abcdef"'),
        ("VarDecl", "buf", "char[769]")), "changed image storage")
    require(checked(body[4]) == ("<=", "n", ("*", ("sizeof", "mk_s6"), ("enum", "MAX_CHAIN"))),
            "changed image bound")
    offset, byte = ("*", 2, "i"), ("[]", "p", "i")
    writes = ("CompoundStmt",
              ("=", ("[]", "buf", offset), ("[]", "alphabet", (">>", byte, 4))),
              ("=", ("[]", "buf", ("+", offset, 1)), ("[]", "alphabet", ("&", byte, 15))))
    require(body[5] == ("ForStmt", ("VarDecl", "i", "size_t", 0), (None,), ("<", "i", "n"), ("++", "i"), writes)
            and body[6] == ("=", ("[]", "buf", ("*", 2, "n")), 0), "changed image byte loop")
    payload = ("ConditionalOperator", "char *", "n", "buf", '"-"')
    require(checked(body[7]) == (">=", ("call", "output_fputs", payload, "transfer_log"), 0), "changed image sink")


def decision_sites(observed, reached):
    """Keep decisions tied to the original values, including the three short-circuit operands."""
    def bit(x):
        return ("||", ("==", x, 0), ("==", x, 1))

    def truth(x):
        return ("!", ("!", x))

    guard = observed["local_guard"]
    limit = observed["local_limit"]
    pred = observed["lookup_predicate"]
    within = ("<=", "row", ("enum", "ROWS"))
    require(len(guard) == 6 and checked(guard[1]) == ("&&", ("&&", "row", within), bit("taken"))
            and guard[2] == ("call", "transfer_open")
            and guard[4:] == (("call", "transfer_close"), ("ReturnStmt", "taken")), "changed guard wrapper")
    checked_write(guard[3], "transfer_log", "G %zu %zu %u %d", "row", "event_count", "site", "taken")
    require(len(limit) == 3 and limit[1][:2] == ("IfStmt", within) and len(limit[1]) == 3
            and limit[2] == ("ReturnStmt", "taken"), "changed limit wrapper")
    body = limit[1][2]
    require(len(body) == 5 and checked(body[1]) == ("&&", "row", bit("taken"))
            and body[2] == ("call", "transfer_open") and body[4] == ("call", "transfer_close"),
            "changed limit recording")
    checked_write(body[3], "transfer_log", "D %zu %zu %u %llu %llu %d",
                  "row", "event_count", "site", "left", "right", "taken")
    bound = ("enum", "MAX_BYTES")
    require(len(pred) == 6 and checked(pred[1]) == (
            "&&", ("&&", ("<", "index", ("enum", "MAX_CHAIN")), ("<=", 1, "site")), ("<=", "site", 3))
            and checked(pred[2]) == ("&&", ("&&", ("<=", "stored", bound), ("<=", "query", bound)), bit("truth"))
            and pred[3] == ("call", "lookup_site", ord("P")) and pred[5] == ("ReturnStmt", "truth"),
            "changed predicate wrapper")
    checked_write(pred[4], "lookup_log", " %zu %u %llu %llu %d\n", "index", "site", "stored", "query", "truth")

    length = (".", ("*", "v0"), "len")
    capacity = (".", ("*", "v0"), "cap")
    dropped = (".", ("*", "x"), "cap")
    stored, query = (".", "k", "len"), (".", (".", "key", "f0"), "len")
    comparison = ("call", "lookup_compare", (".", "k", "ptr"), (".", (".", "key", "f0"), "ptr"), stored)
    tests = [("==", stored, query), ("!", stored), ("!", comparison)]
    arms = [
        ("main", "insert"), ("mk_fn22", (".", "v6", "tag")), ("mk_fn24", (".", "v5", "tag")),
        ("mk_fn28", "v4"), ("mk_fn29", ("==", (".", "v5", "tag"), 1)), ("mk_fn22", "v18"),
        ("main", ("&&", ("!", "error"), (".", (".", (".", (".", "r", "u"), "v0"), "f0"), "tag"))),
        ("main", ("!", "error")), ("main", (".", "old", "tag")), ("main", ("!", "insert")), ("main", "hit")]
    expected = [(fn, ("call", "local_guard", site, truth(test))) for site, (fn, test) in enumerate(arms, 1)]
    expected += [
        ("mk_fn28", ("call", "local_limit", 28, length, capacity, truth((">=", length, capacity)))),
        ("mk_fn31", ("call", "local_limit", 31, "v1", length, truth(("<", "v1", length)))),
        ("mk_fn32", ("call", "local_limit", 32, "at", length, truth((">=", "at", length)))),
        ("mk_drop_mk_vec_uint8_t", ("call", "local_limit", 41, dropped, 0, truth(dropped)))]
    expected += [("main", ("call", "lookup_predicate", "at", site, stored, query, test))
                 for site, test in enumerate(tests, 1)]
    actual = [(fn, op) for fn in reached for op in nodes(observed[fn])
              if op[0] == "call" and op[1] in ("local_guard", "local_limit", "lookup_predicate")]
    require(Counter(actual) == Counter(expected), "wrong decision site or operands")


def descriptor_sites(observed):
    """Validate descriptor returns and prints down to the indexed candidate bytes."""
    p, length, capacity = ((".", ("*", "v"), k) for k in ("ptr", "len", "cap"))
    vec = (ptr("v"), ptr(p), length, capacity)
    fmt = " %lu %lu %llu %llu"
    vector = observed["lookup_vector"]
    require(len(vector) == 3 and checked(vector[1]) == (
            "&&", ("&&", ("<=", length, ("enum", "MAX_BYTES")), ("==", length, capacity)),
            ("||", ("!", length), p)), "changed vector guard")
    checked_write(vector[2], "lookup_log", fmt, *vec)
    key = observed["plain_key"]
    require(len(key) == 3 and key[1] == ("VarDecl", "v", "const mk_vec_uint8_t *",
            ("&", (".", ("*", "key"), "f0"))), "changed plain descriptor")
    checked_write(key[2], "plain_log", fmt, *vec)

    bucket, candidate = observed["lookup_bucket"], observed["lookup_candidate"]
    ret = ("ReturnStmt", ("*", "v"))
    require(len(bucket) == 4 and bucket[1] == ("call", "lookup_site", ord("B")) and bucket[3] == ret,
            "changed bucket descriptor")
    checked_write(bucket[2], "lookup_log", fmt+"\n", *vec)
    require(len(candidate) == 7 and candidate[1] == ("call", "lookup_site", ord("K"))
            and candidate[3] == ("call", "lookup_vector", "v") and candidate[6] == ret,
            "changed candidate descriptor")
    checked_write(candidate[2], "lookup_log", " %zu", "at")
    loop = candidate[4]
    require(loop[:-1] == ("ForStmt", ("VarDecl", "i", "size_t", 0), (None,), ("<", "i", length), ("++", "i")),
            "changed candidate loop")
    checked_write(loop[-1], "lookup_log", " %u", ("cast", "unsigned int", ("[]", p, "i")))
    require(checked(candidate[5]) == ("!=", ("call", "output_fputc", 10, "lookup_log"), ("-", 1)),
            "changed candidate terminator")
    calls = [op for op in nodes(observed["main"]) if op[:2] == ("call", "lookup_candidate")]
    source = (".", (".", ("[]", (".", "before", "ptr"), "at"), "f0"), "f0")
    require(calls == [("call", "lookup_candidate", "at", ("&", source))], "changed candidate index")

    lookup, plain = observed["lookup_site"], observed["plain_site"]
    within = ("<=", "row", ("enum", "ROWS"))
    require(len(lookup) == 6 and checked(lookup[1]) == (
            "&&", ("&&", ("&&", ("!", "inside"), "row"), within), "lookup_log")
            and lookup[2] == ("call", "transfer_open") and lookup[4] == ("call", "transfer_close"),
            "changed lookup marker")
    checked_write(lookup[3], "transfer_log", "U %zu %zu %c", "row", "event_count", "tag")
    checked_write(lookup[5], "lookup_log", "%c %zu %zu", "tag", "row", "event_count")
    require(len(plain) == 3 and checked(plain[1]) == (
            "&&", ("&&", ("&&", "inside", (">=", "row", 1)), within), "plain_log"), "changed search marker")
    checked_write(plain[2], "plain_log", "%c %zu %zu", "kind", "row", "event_count")


def wrappers(observed, signatures):
    params = {
        "local_guard": ("int (unsigned int, int)", ("site", "taken")),
        "local_limit": ("int (unsigned int, uint64_t, uint64_t, int)", ("site", "left", "right", "taken")),
        "lookup_predicate": ("int (size_t, unsigned int, uint64_t, uint64_t, int)",
                             ("index", "site", "stored", "query", "truth")),
        "lookup_read": ("uint8_t (size_t, const uint8_t *)", ("i", "p")),
        "lookup_vector": ("void (const mk_vec_uint8_t *)", ("v",)),
        "lookup_bucket": ("mk_vec_mk_s6 (const mk_vec_mk_s6 *)", ("v",)),
        "lookup_candidate": ("mk_vec_uint8_t (size_t, const mk_vec_uint8_t *)", ("at", "v")),
        "lookup_site": ("void (char)", ("tag",)),
        "plain_key": ("void (const mk_s5 *)", ("key",)),
        "plain_site": ("void (char)", ("kind",)),
        "plain_load": ("void (const mk_s5 *, uint64_t, uint64_t, uint8_t)", ("key", "requested", "actual", "value")),
        "transfer_copy": ("void *(unsigned int, void *, const void *, size_t)", ("kind", "dst", "src", "n")),
        "transfer_begin": ("void (unsigned int, const void *, size_t)", ("kind", "src", "n")),
        "transfer_end": ("void (const void *)", ("dst",)),
        "transfer_hex": ("void (const void *, size_t)", ("data", "n")),
        "transfer_free": ("void (unsigned int, void *, uint64_t, uint64_t)", ("site", "p", "extent", "alignment")),
        "lookup_compare": ("int (const uint8_t *, const uint8_t *, size_t)", ("left", "right", "n")),
    }
    for fn, args in params.items():
        require(signatures[fn] == args, f"changed parameters in {fn}")
    hex_writer(observed["transfer_hex"])
    copy = ("ConditionalOperator", "void *", ("==", "kind", 0),
            ("call", "memcpy", "dst", "src", "n"), ("call", "memmove", "dst", "src", "n"))
    require(observed["transfer_copy"] == ("CompoundStmt", ("call", "transfer_begin", "kind", "src", "n"),
            ("VarDecl", "result", "void *", copy), ("call", "transfer_end", "dst"), ("ReturnStmt", "result")),
            "copy wrapper changed")
    compare = observed["lookup_compare"]
    require(len(compare) == 6 and compare[2:4] == (
        ("VarDecl", "result", "int", ("call", "memcmp", "left", "right", "n")), ("call", "lookup_site", ord("C")))
        and compare[-1] == ("ReturnStmt", "result"), "comparison wrapper changed")
    require(checked(compare[1]) == ("&&", ("&&", ("&&", "left", "right"), "n"), ("<=", "n", ("enum", "MAX_BYTES"))),
            "changed comparison guard")
    checked_write(compare[4], "lookup_log", " %lu %lu %zu %d\n", ptr("left"), ptr("right"), "n",
                  ("ConditionalOperator", "int", "result", 1, 2))
    begin, end, free = (observed[f] for f in ("transfer_begin", "transfer_end", "transfer_free"))
    require(len(begin) == 7 and begin[2:5] == (("call", "transfer_open"), ("=", "transfer_tick", "event_count"),
            ("=", "transfer_width", "n")) and begin[6] == ("call", "transfer_hex", "src", "n") and
            len(end) == 5 and end[3:] == (("call", "transfer_hex", "dst", "transfer_width"), ("call", "transfer_close")),
            "changed image operands")
    require(len(free) == 4 and free[1] == ("call", "transfer_open") and free[3] == ("call", "transfer_close"),
            "wrong release recording order")
    require(checked(begin[1]) == ("&&", ("&&", "inside", ("<=", "row", ("enum", "ROWS"))), "src")
            and checked(end[1]) == ("&&", ("&&", "transfer_log", ("==", "transfer_tick", "event_count")), "dst"),
            "changed transfer guard")
    checked_write(begin[5], "transfer_log", "T %zu %zu %u %lu %zu ", "row", "transfer_tick", "kind", ptr("src"), "n")
    checked_write(end[2], "transfer_log", " %lu ", ptr("dst"))
    checked_write(free[2], "transfer_log", "F %zu %zu %u %lu %llu %llu",
                  "row", "event_count", "site", ptr("p"), "extent", "alignment")


def check(original, measured, reuse, readback=False):
    raw, baseline, prior, original_sites = original
    observed, signatures, current, traced_sites = measured
    before, unmarked = closure(raw)
    after, traced = closure(observed)
    inventory(unmarked, False, reuse)
    inventory(traced, True, reuse, readback)
    generated = {f for f in before if f.startswith("mk_")}
    require(generated == {f for f in after if f.startswith("mk_")} and len(generated) == 27,
            "changed reachable generated functions")
    pairs = Counter(pair for f in generated for block in nodes(observed[f]) if block[0] == "CompoundStmt"
                    for pair in brackets(f, block[1:]))
    require(pairs == Counter([("mk_fn28", 1), ("mk_fn30", 2), ("mk_fn30", 5), ("mk_fn32", 3),
                              ("mk_heap_realloc", 0), ("mk_heap_free", 1)]), "missing adjacent observer")
    names = generated | {"main", "checked_release", "release"}
    for name in sorted(names):
        require(baseline[name] == signatures[name] and project(name, raw[name]) == project(name, observed[name]),
                f"changed projected body of {name}")
    wrappers(observed, signatures)
    load_sites(prior, current, before, after, observed, readback)
    descriptor_sites(observed)
    decision_sites(observed, after)
    counts = projected_reads(original_sites, traced_sites, names)
    return len(before), len(after), counts


def mutations(directory, original, sanitize, readback):
    """Reparse one altered System translation unit per control. Never execute it."""
    generated, transfer, lookup = "process.c", "transfer_observe.c", "local_lookup_observe.c"
    free = "transfer_free(1, p, size, align); /* transfer observation */"
    edits = [
        (generated, "uint8_t tag; mk_vec_uint8_t value;", "volatile uint8_t tag; mk_vec_uint8_t value;",
         "observable read in projection"),
        (generated, "uint8_t tag; mk_vec_uint8_t value;", "unsigned char tag; mk_vec_uint8_t value;",
         "changed typed reads"),
        ("plain_observe.c", "uint64_t requested, uint64_t actual", "uint64_t actual, uint64_t requested",
         "changed parameters in plain_load"),
        ("table_cases.c", "local_guard(1, !!(insert))", "local_guard(8, !!(insert))", "wrong decision site"),
        ("local_guard_observe.c", "return taken;", "taken = !taken; return taken;", "changed guard wrapper"),
        ("local_limit_observe.c", "site, left, right, taken", "site, right, left, taken", "changed emitted operands"),
        (generated, "local_limit(41, x->cap, 0,", "local_limit(41, x->len, 0,", "wrong decision site"),
        ("table_cases.c", "lookup_predicate(at, 2,", "lookup_predicate(at, 1,", "wrong decision site"),
        ("local_predicate_observe.c", "index, site, stored, query", "index, site, query, stored", "changed emitted operands"),
        (lookup, "return *v;\n}\n\nstatic int lookup_compare",
         "return (mk_vec_uint8_t){0};\n}\n\nstatic int lookup_compare", "changed candidate descriptor"),
        (lookup, "i < v->len", "i < v->cap", "changed candidate loop"),
        ("table_cases.c", "lookup_candidate(at, &before", "lookup_candidate(slot, &before", "changed candidate index"),
        (lookup, "row, event_count, tag", "event_count, row, tag", "changed emitted operands"),
        (generated, "plain_load(v0, v1, v2, v3)", "plain_load(v0, v2, v1, v3)",
         "changed generated byte observation"),
        ("plain_observe.c", "requested, actual, (unsigned)value", "actual, requested, (unsigned)value",
         "changed emitted operands"),
        ("table_cases.c", "lookup_read(i, &key.f0.ptr[i])", "lookup_read(slot, &key.f0.ptr[i])",
         "changed lookup byte address or index"),
        (lookup, "byte = *p;", "byte = *p + (*p & 1);", "changed byte loads"),
        (lookup, "return byte;", "return !byte;", "changed caller byte observation"),
        (lookup, "(unsigned)v->ptr[i]", "(unsigned)v->ptr[0]", "changed byte loads"),
        ("table_cases.c", "local_guard(9, !!(old.tag))", "local_guard(9, !!(++slot && old.tag))",
         "unsupported erased operand"),
        ("table_cases.c", "local_guard(1, !!(insert))", "local_guard(++slot, !!(insert))",
         "unsupported erased operand"),
        ("table_cases.c", "local_sample(24, &(old.value)", "local_sample(24 + (slot = 1), &(old.value)",
         "unsupported erased operand"),
        (generated, "if (q && p)", "if (q || p)", "changed projected body of mk_heap_realloc"),
        (generated, "transfer_copy(4,", "transfer_copy(0,", "wrong move kind"),
        (generated, "old_size < new_size ?", "old_size > new_size ?", "changed projected body of mk_heap_realloc"),
        (generated, "transfer_begin(1, &v1,", "transfer_begin(1, &v0->ptr[0],", "wrong assignment observation"),
        (generated, "transfer_begin(5,", "transfer_begin(2,", "wrong assignment kind"),
        (generated, "transfer_end(&removed);", "", "memory site mismatch"),
        (generated, "transfer_end(&previous);", "transfer_end(&v1);", "wrong assignment observation"),
        (generated, free, "transfer_free(1, p, align, size);", "release and observer disagree"),
        (generated, free + "\n    free(p);", "free(p);\n    " + free, "release and observer disagree"),
        (transfer, "kind == 0 ?", "kind != 0 ?", "copy wrapper changed"),
        (transfer, "memmove(dst, src, n)", "memmove(dst, src, n - 1)", "copy wrapper changed"),
        (transfer, "transfer_hex(dst, transfer_width)", "transfer_hex(dst, transfer_tick)", "changed image operands"),
        (transfer, "memcpy(dst, src, n)", "memcpy(dst, src, n + (memcmp(dst, src, n) != 0))",
         "('transfer_copy', 'memcmp'): 1"),
        (transfer, "memmove(dst, src, n)", "(kind ? memmove : memcpy)(dst, src, n)", "indirect call"),
        ("table_cases.c", "|| lookup_predicate(at, 3", "&& lookup_predicate(at, 3", "changed projected body of main"),
        (lookup, "memcmp(left, right, n)", "memcmp(right, left, n)", "comparison wrapper changed"),
        (lookup, "result ? 1 : 2", "result ? 2 : 1", "changed emitted operands"),
        (lookup, "return result;", "return !result;", "comparison wrapper changed"),
        (lookup, "CHECK(left && right && n && n <= MAX_BYTES);", "if (n) return 0;", "missing observer check"),
        (transfer, "alphabet[p[i] >> 4]", "alphabet[p[0] >> 4]", "changed image byte loop"),
        (transfer, 'n ? buf : "-"', 'n ? buf : ""', "changed image sink"),
    ]
    for file, old, new, reason in edits:
        path = directory / file
        source = path.read_text()
        require(source.count(old) == 1, f"ambiguous control: {old}")
        path.write_text(source.replace(old, new))
        try:
            check(original, parse(directory, False, sanitize), False, readback)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError(f"accepted altered C: {old}")
        finally:
            path.write_text(source)
    return len(edits)


def prepare_sources(directory, history, readback):
    raw, observed = directory / "raw", directory / "observed"
    raw.mkdir()
    observed.mkdir()
    code, harness = guards.prepare(observed, history)
    guards.install(observed, guards.instrument(code), harness)
    if readback:
        local_submission_capture.install(observed)
    shutil.copyfile(history / "process.c", raw / "process.c")
    for file in ("table_cases.c", "payload_observe.c", "arena_observe.c"):
        shutil.copyfile(HERE / file, raw / file)
    return raw, observed


def audit(history, readback=False, sanitize=False, controls=False):
    with tempfile.TemporaryDirectory(prefix="table-memory-") as tmp:
        raw, observed = prepare_sources(Path(tmp), history, readback)
        for layout in ("System", "Reuse", "Fresh"):
            reuse = layout != "System"
            if layout == "Fresh":
                for directory in (raw, observed):
                    path = directory / "arena_observe.c"
                    path.write_text(plain_capture.fresh_slots(path.read_text()))
            clock = controls and layout == "System"
            original = parse(raw, reuse, sanitize, observed=False, clock_controls=clock)
            measured = parse(observed, reuse, sanitize, clock_controls=clock)
            before, after, counts = check(original, measured, reuse, readback)
            print(f"{layout} matched {counts['loads']} lvalue conversions including {counts['memory']} "
                  f"member, subscript or dereference reads, plus {counts['updates']} updates.", flush=True)
            print(f"{layout} reached {before} original and {after} observed C definitions. "
                  "Matched 27 generated bodies, main and both release helpers.", flush=True)
            loads = [sum(len(t[name]) for name in closure(f)[0]) for f, _, t, _ in (original, measured)]
            print(f"Checked {loads[0]} original and {loads[1]} observed byte-load sites, "
                  "including the generated load and the caller's hash byte.", flush=True)
            if layout == "System" and controls:
                count = mutations(observed, original, sanitize, readback)
                print(f"Rejected {count} changed System translation units.", flush=True)
    print("Checked shared clocks, descriptor returns, 11 guard sites, four limits and three predicate operands.")
    print("Checked two library moves, four bracketed assignments, two release sites and "
          "one caller comparison per layout.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--readback", action="store_true", help="include the stdio readback probe")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    audit(args.history, args.readback, args.sanitize, args.controls)
