"""Read both complete exception classifiers up to and including their IL calls."""
import re

from decode_syntax import flatten, require
from top_reader import ControlReader
from top_variant_reader import IL, evaluate, lit


def compact(s):
    return re.sub(r"\s+", "", s)


def declarations(base, code, unreachable):
    source = re.findall(r"^enum Exception = \{([^}]+)\}", base, re.M)
    require(len(source) == 1, "Exception declaration")
    names = [k.strip() for k in source[0].split(",")]
    require(len(names) == len(set(names)) == 41 and
            all(re.fullmatch(r"Exception_\w+", k) for k in names), "Exception ordering")
    tags = {k: i for i, k in enumerate(names)}
    generated = {"z" + k.replace("z", "zz"): i for k, i in tags.items()}
    require(code.count(("enum zException { " + ", ".join(generated) + " };").encode()) == 1,
            "C Exception representation")
    require("let EL2 : bits(2) = 0b10" in base, "Sail EL2 encoding")
    el2 = re.search(rb"uint64_t zEL2;\s+static void (create_letbind_\d+)\(void\) \{\s+"
                    rb"uint64_t (zgsz3\d+);\s+\2 = UINT64_C\(0b10\);\s+zEL2 = \2;\s+"
                    rb"let_end_\d+: ;\s*\}", code)
    require(el2 and code.count(b"\n  " + el2[1] + b"();") == 1, "C EL2 encoding")
    require("function Unreachable () = {\n    assert(false)\n}" in base, "Sail assertion")
    rd = ControlReader(unreachable, True)
    symbol = rd.c_head()
    require(symbol[:2] == ("unit", "zUnreachable") and
            tuple(t for t, _ in symbol[2]) == ("unit",), "Unreachable ABI")
    first, call, ret, other = flatten(rd.block())
    require(rd.peek() == "<end>" and first[0] == "declare" and first[2] == "unit" and
            call[:2] == ("assign", first[1]) and call[2][:2] == ("call", "sail_assert")
            and len(call[2][2]) == 2 and call[2][2][0] == ("var", "false")
            and call[2][2][1][0] == "string" and ret == ("return", ("var", first[1]))
            and other == ("return", ("var", "UNIT")), "Unreachable always fails")
    return tags, generated


def sail(body, name, tags):
    text = compact(body)
    a64 = name == IL[1]
    head = ("functionAArch64_ExceptionClass(exceptype,target_el)={"
            "il_is_valid:bool=true;letfrom_32:bool=UsingAArch32();"
            if a64 else "functionAArch32_ExceptionClassexceptype={il_is_valid:bool=true;")
    head += "ec:int=undefined;matchexceptype{"
    require(text.startswith(head), "exception source header " + name)
    arms, tail = text[len(head):].split("_=>{Unreachable()}};")
    rules = []
    while arms:
        m = re.match(r"(Exception_\w+)=>\{ec=UInt\((0x[0-9A-F]+)\)"
                     r"(;il_is_valid=false)?(?:;assert\((from_32|not_bool\(from_32\))\))?\},", arms)
        require(m and m[1] in tags, "exception arm " + arms[:90])
        origin = {None: "either", "from_32": "a32", "not_bool(from_32)": "a64"}[m[4]]
        rules.append((tags[m[1]], int(m[2], 16), not bool(m[3]), origin))
        arms = arms[m.end():]
    require(len({x[0] for x in rules}) == len(rules), "duplicate source match")
    guards = {
        "target_el==PSTATE.EL": ("eq", ("targetEL",), ("currentEL",)),
        "PSTATE.EL==EL2": ("eq", ("currentEL",), lit(2)),
        "not_bool(from_32)": ("eq", ("from32",), lit(0)),
    }
    adjustments = []
    while tail.startswith("if("):
        m = re.match(r"if\(((?:ec==UInt\(0x[0-9A-F]+\)\|?)+)\)&(.+?)then\{ec=ec\+(\d+)\};", tail)
        require(m and m[2] in guards, "source class adjustment " + tail[:85])
        arm = ("choose", guards[m[2]], ("plus", ("x",), lit(int(m[3]))), ("x",))
        result = ("x",)
        for test in reversed(m[1].split("|")):
            value = re.fullmatch(r"ec==UInt\((0x[0-9A-F]+)\)", test)
            require(value, "class comparison")
            result = ("choose", ("eq", ("x",), lit(int(value[1], 16))), arm, result)
        adjustments.append(result)
        tail = tail[m.end():]
    # The following IL statements are separately checked by source_inputs.
    require(tail.startswith("let'ec=ec;il:bits(1)=undefined;"), "source local EC binding")
    return rules, adjustments


def integer(op, ec):
    require(op[0] == "eval" and op[1][:2] == ("call", "CONVERT_OF:sail_int:mach_int"),
            "constant EC assignment")
    out, constant = op[1][2]
    require(out == ("ref", ec) and constant[:2] == ("call", "INT64_C"), "EC destination")
    n, = constant[2]
    require(n[0] == "lit", "expected EC literal")
    return int(n[1], 0)


def c_arm(code, ec, result, a64):
    """Resolve the matched path, all integer stores and the origin assertion."""
    number = integer(code[0], ec)
    valid = True
    origin = "either"
    seen = {}
    for op in code[1:]:
        target = op[1]
        if op[0] == "declare":
            require(target not in seen and target != result and re.fullmatch(r"zg[as]z3\d+", target)
                    and op[2] in ("unit", "bool"), "arm temporary")
            seen[target] = (op[2], False)
            continue
        require(op[0] == "assign", "unsupported class arm")
        rhs = op[2]
        if target == "zil_is_valid":
            require(valid and rhs == ("var", "false"), "class validity update")
            valid = False
        elif target == result:
            require(target not in seen, "multiple results")
            if rhs != ("var", "UNIT"):
                require(a64 and rhs[:2] == ("call", "sail_assert"), "class assertion")
                arg, msg = rhs[2]
                require(msg[0] == "string" and arg[0] == "var", "assertion argument")
                if arg[1] == "zfrom_32":
                    origin = "a32"
                else:
                    require(seen.get(arg[1]) == ("bool", True), "origin flag")
                    origin = "a64"
            seen[target] = ("unit", True)
        else:
            require(target in seen and not seen[target][1], "arm local assignment")
            kind = seen[target][0]
            check = ("call", "not", (("var", "zfrom_32"),))
            require(rhs == (check if kind == "bool" else ("var", "UNIT")), "origin negation")
            seen[target] = (kind, True)
    require(code[-1][1] == result and seen.get(result) == ("unit", True), "missing arm result")
    return number, valid, origin


def selector(code, tags, ec, a64):
    """Require the discriminator chain, false jumps, common join and fallback."""
    require(code[0][0] == "declare" and code[0][2] == "unit", "selector result")
    result = code[0][1]
    end = len(code) - 2
    j = 1
    rules = []
    while code[j][0] == "test":
        _, pred, yes = code[j]
        require(pred[0] == "!=" and pred[1][0] == "var" and pred[1][1] in tags
                and pred[2] == ("var", "zexceptype"), "exception discriminator")
        mismatch = code[j+1]
        require(mismatch[0] == "jump" and yes == j+3 and code[j+2] == ("jump", yes),
                "selector comparison edge")
        nxt = mismatch[1]
        require(yes < nxt < end and code[nxt-1] == ("jump", end), "selector common join")
        rules.append((tags[pred[1][1]], *c_arm(code[yes:nxt-1], ec, result, a64)))
        j = nxt
    fallback = ("assign", result, ("call", "zUnreachable", (("var", "UNIT"),)), False)
    require(code[j:end] == (fallback, ("jump", end)), "fallback")
    require(code[end][0] == "declare" and code[end][2] == "unit"
            and code[end+1] == ("assign", code[end][1], ("var", result), False), "join result")
    return rules


def generated(body, name, tags):
    a64 = name == IL[1]
    tuple_type = "ztuple_z8z5izCz0z5bv1z9"
    first, tail = body.split("  struct " + tuple_type + " ", 1)
    rd = ControlReader(first, True)
    result, symbol, args = rd.c_head()
    params = (("struct " + tuple_type + "*", args[0][1]), ("enum zException", "zexceptype"))
    if a64:
        params += (("uint64_t", "ztarget_el"),)
    require(result == "void" and symbol == name and args == params, "class signature")
    rd.take("{")
    require(rd.peek() == "__label__" and not rd.c_stmt(), "function labels")
    rd.expect("bool zil_is_valid ; zil_is_valid = true ;")
    if a64:
        rd.expect("bool zfrom_32 ; zfrom_32 = zUsingAArch32 ( UNIT ) ;")
    rd.expect("RECREATE ( sail_int ) ( &")
    ec = rd.ident()
    require(re.fullmatch(r"zghz3\d+", ec), "EC register")
    rd.expect(") ;")
    require(integer(rd.c_stmt()[0], ec) == 0, "EC initializer")
    code = flatten(rd.block())
    rules = selector(code, tags, ec, a64)
    adjustments = []
    while rd.peek() == "{":
        env = {ec: ("sail_int", ("x",)), "zPSTATE.zEL": ("uint64_t", ("currentEL",))}
        if a64:
            env.update({"ztarget_el": ("uint64_t", ("targetEL",)), "zfrom_32": ("bool", ("from32",))})
        else:
            env["zEL2"] = ("uint64_t", lit(2))
        (expr,), _ = evaluate(flatten(rd.block()), env, ec)
        adjustments.append(expr)
    require(rd.peek() == "<end>", "unexpected adjustment")
    before, after = tail.split("uint64_t zil;")
    copy = re.fullmatch(r"(zgsz3\d+);CREATE\(" + tuple_type + r"\)\(&\1\);\{"
                        r"__label__cleanup_\d+,end_cleanup_\d+;"
                        r"RECREATE\(sail_int\)\(&(zghz3\d+)\);"
                        r"COPY\(sail_int\)\(&\2," + ec + r"\);", compact(before))
    require(copy and copy[2] != ec and after.count(copy[2]) == 1
            and re.search(r"COPY\(sail_int\)\(&\(\(&zgsz3\d+\)->ztup0\)," + copy[2] + r"\);",
                          compact(after)), "EC result component")
    return rules, adjustments


def recover(s, c, tags):
    out = {}
    for i, name in enumerate(IL):
        source = sail(s[name[1:]], name, tags[0])
        target = generated(c[name], name, tags[1])
        expected = ((22, 1), (39, 2))[i]
        require(tuple(map(len, source)) == tuple(map(len, target)) == expected,
                "class coverage " + name)
        out[name] = {"sail": source, "c": target}
    return out


def lean(data, scalar):
    lines = []
    for symbol, pair in data.items():
        for which, (rules, adjustments) in pair.items():
            name = "Live." + which + symbol[1:]
            lines += ["", f"def {name} : Live.Classifier where", "  rules := ["]
            arms = [f"    ⟨{tag}, {ec}, {str(valid).lower()}, .{origin}⟩"
                    for tag, ec, valid, origin in rules]
            lines.extend([",\n".join(arms) + "]", "  adjustments := ["])
            lines.append(",\n".join("    " + scalar(e) for e in adjustments) + "]")
    return lines


def controls(bodies, data, tags, replace_one):
    edits = [
        ("class selector", IL[0], r"zException_SupervisorCall !=", "zException_HypervisorCall !="),
        ("class number", IL[1], r"INT64_C\(17\)", "INT64_C(18)"),
        ("origin assertion", IL[1], r"not\(zfrom_32\)", "zfrom_32"),
        ("class join", IL[0], r"goto finish_match_\d+;", ""),
        ("EL2 comparison", IL[0], r" == zEL2", " == zPSTATE.zEL"),
        ("target EL", IL[1], r"\(ztarget_el == ", "(zPSTATE.zEL == "),
        ("class adjustment", IL[1], r"INT64_C\(4\)(?=\);\s+add_int)", "INT64_C(3)"),
        ("class fallback", IL[1], r"zUnreachable\(UNIT\)", "UNIT"),
        ("class return", IL[0], r"(->ztup0\), )zghz3\d+", r"\1zSEE"),
    ]
    results = {}
    for title, name, pattern, replacement in edits:
        changed = replace_one(bodies[name], pattern, replacement)
        try:
            result = generated(changed, name, tags)
        except ValueError as exc:
            results[title] = {"symbol": name, "reader_rejection": str(exc)}
        else:
            require(result != data[name]["c"], "undetected class mutation " + title)
            results[title] = {"symbol": name, "changed_control_or_data": True}
    return results
