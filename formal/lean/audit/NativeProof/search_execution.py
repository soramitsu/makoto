"""Project the reviewed Core search statements to executable Lean code.

The caller first checks the complete executable block shapes and signatures
including both string accessors. Preserve operand choices in the projection
so the same driver can run the four changed bodies as counterexamples.
"""
from get_allocation import BUCKET, FIND, name, require


def projection(program, item, label, equal):
    fn, = (f for f in program["fns"] if name(f) == item)
    top = [s["kind"] for s in fn["body"] if "Ghost" not in s["kind"]]
    loop_at, = (i for i, s in enumerate(top) if "While" in s)
    loop = top[loop_at]["While"]
    test, = loop["head"]
    guard = test["kind"]["Let"]["rv"]["Binary"]
    cursor = guard["lhs"]["Copy"]
    limit = guard["rhs"]["Copy"]
    require(guard["op"] == "Lt" and loop["cond"] == {"Copy": test["kind"]["Let"]["dst"]},
            "expected a strict forward scan")
    init, length, save_length, set_cursor = top[loop_at - 4:loop_at]
    require(save_length["Let"]["dst"] == limit and set_cursor["Let"]["dst"] == cursor,
            "unexpected loop register bindings")

    def number(operand):
        data = operand["Const"]["Int"]
        require(data["ty"] == "Usize" and str(int(data["value"])) == data["value"]
                and 0 <= int(data["value"]) < 2**64, "invalid index literal")
        return data["value"]

    start = number(init["Let"]["rv"]["Use"])
    save, add, assign, *body = [s["kind"] for s in loop["body"] if "Ghost" not in s["kind"]]
    increment = add["Let"]["rv"]["Binary"]
    require(increment["op"] == "Add" and increment["lhs"] == {"Copy": cursor}
            and save["Let"]["rv"] == {"Use": {"Copy": cursor}}
            and assign["Assign"]["place"] == {"local": cursor, "proj": []}
            and assign["Assign"]["src"] == {"Copy": add["Let"]["dst"]}, "changed cursor update")
    delta = number(increment["rhs"])
    names = {cursor: "next", save["Let"]["dst"]: "saved"}
    if item == BUCKET:
        params, values, state, ty = "(key : Bytes)", ["key"], "acc", "Nat"
        names[top[0]["Let"]["dst"]] = state
        initial = number(top[0]["Let"]["rv"]["Use"])
    elif item == FIND:
        params, values, state, ty = "(xs : Chain) (key : Bytes)", ["xs", "key"], "_state", "(Option Nat)"
        initial = "none"
    else:
        params, values, state, ty = "(a b : Bytes)", ["a", "b"], "_state", "Bool"
        initial = str(top[-1]["Return"]["value"]["Const"]["Bool"]).lower()
    names.update(enumerate(values))

    def operand(op):
        return names[op["Copy"]] if "Copy" in op else number(op)

    lines = []
    exits = None
    for s in body:
        if "Let" in s:
            bind = s["Let"]
            rv = bind["rv"]
            if "Cast" in rv:
                expr = "widen " + operand(rv["Cast"]["arg"])
            else:
                op = rv["Binary"]
                a, b = operand(op["lhs"]), operand(op["rhs"])
                if op["op"] == "Ne":
                    names[bind["dst"]] = f"{a} ≠ {b}"
                    continue
                if op["op"] == "Rem":
                    require("Const" in op["rhs"] and int(b) > 0, "remainder by zero")
                    expr = f"some ({a} % {b})"
                else:
                    symbol = {"Mul": "*", "Add": "+"}[op["op"]]
                    expr = f"word ({a} {symbol} {b})"
        elif "BoundsCheck" in s:
            bind = s["BoundsCheck"]
            expr = f"{names[bind['place']['local']]}[{operand(bind['index'])}]?"
        elif "Call" in s:
            bind = s["Call"]
            left, right = bind["args"]
            call = name(program["fns"][bind["callee"]["Fn"]])
            if call == equal:
                index = left["Shared"]["proj"][0]["Index"]
                expr = f"sameKey {names[index]}.1 {names[right['Shared']['local']]}"
            else:
                require(call == "string::string::String::byte_at", "unsupported accessor")
                expr = f"{names[left['Shared']['local']]}[{operand(right['Value'])}]?"
        elif "Assign" in s:
            target = s["Assign"]["place"]["local"]
            names[target] = operand(s["Assign"]["src"])
            exits = f"return .inl {names[target]}"
            continue
        elif "If" in s:
            cond = operand(s["If"]["cond"])
            branch = s["If"]["then_block"]
            if item == FIND:
                result = operand(branch[0]["kind"]["Let"]["rv"]["Some"])
                exits = f"if {cond} then return .inr (some {result}) else return .inl none"
            else:
                result = str(branch[0]["kind"]["Return"]["value"]["Const"]["Bool"]).lower()
                exits = f"if {cond} then return .inr {result} else return .inl {initial}"
            continue
        else:
            raise ValueError(f"unsupported executable statement {s}")
        local = f"v{bind['dst']}"
        names[bind["dst"]] = local
        lines.append(f"  let {local} ← {expr}")
    require(exits is not None, "missing loop result")
    source = "saved" if any("saved" in row for row in lines + [exits]) else "_saved"
    advanced = "next" if any("next" in row for row in lines + [exits]) else "_next"
    if "Let" in length:
        owner = length["Let"]["rv"]["Len"]["local"]
    else:
        owner = length["Call"]["args"][0]["Shared"]["local"]
    bound = values[owner] + ".length"
    driver = f"drive {delta} ({label}Body {' '.join(values)}) {bound} ({bound} + 1) {start} {initial}"
    if item not in (BUCKET, FIND):
        left, right = (values[row["Call"]["args"][0]["Shared"]["local"]] for row in top[:2])
        early = top[3]["If"]["then_block"][0]["kind"]["Return"]["value"]["Const"]["Bool"]
        driver = f"if {left}.length ≠ {right}.length then some {str(early).lower()} else\n  {driver}"
    return "\n".join([
        f"def {label}Body {params} ({source} {advanced} : Nat) ({state} : {ty}) :",
        f"    Option (Sum {ty} {ty}) := do",
        *lines, f"  {exits}", "",
        f"def {label} {params} : Option {ty} :=", "  " + driver, "",
    ])


def render(template, program, changed, equal):
    names = {BUCKET: "hash", equal: "sameKey", FIND: "locate"}
    bodies = "\n".join(projection(program, item, label, equal) for item, label in names.items())
    # Re-evaluate the same altered operands that the exact shape guard refused.
    cases = [
        (BUCKET, "wrongHash", "[1, 0]", "some 3", "some 2"),
        (equal, "selfCompare", "[0] [1]", "some false", "some true"),
        (FIND, "advancedRead", "[([0], [])] [0]", "some (some 0)", "none"),
        (FIND, "advancedHit", "[([0], [])] [0]", "some (some 0)", "some (some 1)"),
    ]
    mutants = []
    for (item, label, args, good, bad), (which, edit) in zip(cases, changed, strict=True):
        require(which == item, "wrong control order")
        mutants.extend([
            projection(edit, item, label, equal),
            f"theorem {label}_witness : {names[item]} {args} = {good} ∧",
            f"    {label} {args} = {bad} := by decide +kernel",
            f"run_cmd checkNativeProofAxioms \x60\x60{label}_witness",
        ])
    require(template.count("@bodies@") == template.count("@mutants@") == 1, "changed search proof slots")
    return template.replace("@bodies@", bodies).replace("@mutants@", "\n".join(mutants))
