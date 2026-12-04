"""Execute the fixed loops of canonical SHA compression Core over symbolic words."""

from macho import require
from sha_terms import op, variable


def checkpoints(core, fid, bits):
    f = core["fns"][fid]
    require(
        not f["requires"]
        and not f["effects"]
        and f["ret"] == "Unit"
        and f["params"] == [{"local": 0, "mode": "RefMut"}, {"local": 1, "mode": "Ref"}],
        "unexpected ABI",
    )
    state = [variable(f"s{i}") for i in range(8)]
    block = [variable(f"b{i}") for i in range(bits * 2)]
    reg = {0: state, 1: block}
    names = {v["origin"]["Source"]["name"]: i for i, v in enumerate(f["locals"]) if "Source" in v["origin"]}
    rounds = 64 if bits == 32 else 80

    def operand(reg, v):
        if "Const" in v:
            return int(v["Const"]["Int"]["value"])
        return reg[v["Copy"] if "Copy" in v else v["Move"]]

    def statements(fn, reg, ss):
        for st in ss:
            k, v = next(iter(st["kind"].items()))
            if k == "Let":
                tag, x = next(iter(v["rv"].items()))
                if tag == "Binary":
                    a, b = operand(reg, x["lhs"]), operand(reg, x["rhs"])
                    act = x["op"]
                    if act in ("Add", "Sub", "Mul", "Div", "Lt"):
                        require(isinstance(a, int) and isinstance(b, int), "symbolic loop control")
                        val = {
                            "Add": lambda: a + b,
                            "Sub": lambda: a - b,
                            "Mul": lambda: a * b,
                            "Div": lambda: a // b,
                            "Lt": lambda: a < b,
                        }[act]()
                        require(0 <= val < 1 << 64, "Core checked arithmetic fault")
                    else:
                        k1 = {
                            "Shl": "shl",
                            "ShlWrap": "shl",
                            "Shr": "shr",
                            "AddWrap": "add",
                            "BitOr": "or",
                            "BitAnd": "and",
                            "BitXor": "xor",
                        }[act]
                        if k1 in ("shr", "shl"):
                            require(isinstance(b, int) and 0 <= b < bits, "out of range shift")
                        val = op(k1, a, b)
                elif tag == "Load":
                    require(len(x["proj"]) <= 1, "unsupported load")
                    val = reg[x["local"]]
                    if x["proj"]:
                        val = val[reg[x["proj"][0]["Index"]]]
                elif tag == "Use":
                    val = operand(reg, x)
                elif tag == "Repeat":
                    val = [operand(reg, x["elem"])] * x["len"]
                elif tag == "Array":
                    val = [operand(reg, a) for a in x]
                elif tag == "Cast":
                    require(x["to"] == "U" + str(bits) and not x["wrapping"], "unmodeled cast")
                    val = operand(reg, x["arg"])
                elif tag == "Unary":
                    require(x["op"] == "BitNot", "unexpected unary")
                    val = op("not", operand(reg, x["arg"]))
                else:
                    raise ValueError("unknown Core SHA rvalue " + tag)
                reg[v["dst"]] = val
            elif k == "BoundsCheck":
                ix = operand(reg, v["index"])
                p = v["place"]
                require(
                    not p["proj"] and isinstance(ix, int) and 0 <= ix < len(reg[p["local"]]),
                    "Core bounds fault",
                )
                reg[v["dst"]] = ix
            elif k == "Assign":
                p = v["place"]
                val = operand(reg, v["src"])
                if p["proj"]:
                    reg[p["local"]][reg[p["proj"][0]["Index"]]] = val
                else:
                    reg[p["local"]] = val
            elif k == "Call":
                callee = core["fns"][v["callee"]["Fn"]]
                require(
                    callee["name"] == {"module": f["name"]["module"], "name": "rotate_right"},
                    "unmodeled call",
                )
                args = {i: operand(reg, x["Value"]) for i, x in enumerate(v["args"])}
                require(0 < args[1] < bits, "Core rotate precondition failed")
                reg[v["dst"]] = statements(callee, args, callee["body"])
            elif k == "Return":
                return operand(reg, v["value"]) if v["value"] else None
            else:
                raise ValueError("unsupported Core statement " + k)

    loop = 0
    for st in f["body"]:
        if "While" not in st["kind"]:
            statements(f, reg, [st])
            continue
        v = st["kind"]["While"]
        loop += 1
        count = 0
        while True:
            statements(f, reg, v["head"])
            cond = operand(reg, v["cond"])
            require(isinstance(cond, bool), "symbolic SHA loop")
            if not cond:
                break
            statements(f, reg, v["body"])
            count += 1
            require(count <= max(bits * 2, rounds), "Core SHA loop failed to terminate")
            if loop == 2:
                i = reg[names["i"]] - 1
                yield ("schedule", i), [reg[names["schedule"]][i]]
                reg[names["schedule"]][i] = variable(f"w{i}")
            if loop == 3:
                i = reg[names["i"]] - 1
                yield ("round", i), [reg[names[x]] for x in "abcdefgh"]
                for x in "ae":
                    reg[names[x]] = variable(f"{x}{i}")
        if loop == 1:
            yield ("load", 0), reg[names["schedule"]][:16]
            for j in range(16):
                reg[names["schedule"]][j] = variable(f"w{j}")
    require(loop == 3, "changed compression loop structure")
    yield ("result", 0), state
