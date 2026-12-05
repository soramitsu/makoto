"""Check the actual Core loop and preconditions against the byte-copy induction rule."""

from macho import require


def verify(fn):
    locals_ = [local["ty"] for local in fn["locals"]]
    octets, index = {"Slice": {"Int": "U8"}}, {"Int": "Usize"}
    require(
        fn["params"]
        == [{"local": 0, "mode": "RefMut"}, {"local": 1, "mode": "Value"}, {"local": 2, "mode": "Ref"}]
        and fn["ret"] == "Unit"
        and locals_
        == [octets, index, octets, index, index, "Bool", index, index, index, {"Int": "U8"}, index, index],
        "copy loop ABI or local type changed",
    )

    def spec(node):
        kind, value = next(iter(node["kind"].items()))
        if kind in ("Lift", "View"):
            return spec(value)
        if kind == "Local":
            return value
        if kind == "SeqLen":
            return ("len", spec(value))
        if kind == "Binary":
            op, a, b = value
            return (op, spec(a), spec(b))
        raise ValueError("unexpected copy precondition")

    require(
        [spec(r["prop"]) for r in fn["requires"]]
        == [("And", ("Le", 1, ("len", 0)), ("Le", ("len", 2), ("Sub", ("len", 0), 1)))],
        "copy loop preconditions changed",
    )

    def ops(block):
        return [next(iter(s["kind"].items())) for s in block if "Ghost" not in s["kind"]]

    def cp(i):
        return {"Copy": i}

    def const(i):
        return {"Const": {"Int": {"ty": "Usize", "value": str(i)}}}

    def place(i, ix=None):
        return {"local": i, "proj": [] if ix is None else [{"Index": ix}]}

    def let(i, op, rhs):
        return ("Let", {"dst": i, "rv": {op: rhs}})

    def binary(i, op, a, b):
        return let(i, "Binary", {"op": op, "lhs": a, "rhs": b})

    def check(dst, ix, obj):
        return ("BoundsCheck", {"dst": dst, "index": cp(ix), "place": place(obj)})

    def assign(obj, arg, ix=None):
        return ("Assign", {"place": place(obj, ix), "src": cp(arg)})

    body = ops(fn["body"])
    require(
        len(body) == 3
        and body[0] == let(3, "Use", const(0))
        and body[1][0] == "While"
        and body[2] == ("Return", {"value": None}),
        "unexpected copy loop entry or exit",
    )
    loop = body[1][1]
    require(
        ops(loop["head"]) == [let(4, "Len", place(2)), binary(5, "Lt", cp(3), cp(4))]
        and loop["cond"] == cp(5),
        "unexpected copy loop condition",
    )
    require(
        ops(loop["body"])
        == [
            binary(6, "Add", cp(1), cp(3)),
            check(7, 6, 0),
            check(8, 3, 2),
            let(9, "Load", place(2, 8)),
            assign(0, 9, 7),
            let(10, "Load", place(3)),
            binary(11, "Add", cp(10), const(1)),
            assign(3, 11),
        ],
        "unexpected Core byte access or loop update",
    )
