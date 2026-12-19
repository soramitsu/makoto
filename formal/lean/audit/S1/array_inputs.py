"""Source fixtures and independent expected Core shapes for projected array calls."""

from flow_terms import items, quote


def fixture(order="abx", sizes="lo mid hi", pre=("lo < mid", "mid < hi", "hi <= 8"),
            a="lo..mid", b="mid..hi", c="", d="", exclusive=False,
            pos=0, read="x", index=0):
    """Describe the source once, predicting the slots the checked Core must use."""
    names = [*sizes.split(), "x"]
    if "z" in order:
        names.append("z")
    slots = {name: i for i, name in enumerate(names, 1)}
    kinds = {"x": "byte", "z": "box"}
    types = {"x": "u8", "z": "Box<u8>"}
    inputs = [f'({quote(k)}, .{kinds.get(k, "size")})' for k in names]
    conditions = []
    for test in pre:
        left, op, right = test.split()
        bound = f".reg {slots[right]}" if right in slots else f".lit {int(right)}"
        conditions.append(f"⟨{str(op == '<').lower()}, {slots[left]}, {bound}⟩")

    base = len(names) + 1
    t = 0
    steps, args, formals, actuals = [], [], [], []

    def operand(expr):
        nonlocal t
        if expr in slots:
            return slots[expr]
        key, op, amount = expr.split()
        dst = base + t
        opcode = {"+": "add", "-": "sub"}[op]
        steps.append(f".{opcode} {dst} {slots[key]} {int(amount)} {t}")
        t += 1
        return dst

    places = {"a": a, "b": b, "c": c, "d": d}
    for k in order:
        if k in kinds:
            formals.append(f"{k}: {types[k]}")
            actuals.append(k)
            args.append(f'({quote(k)}, .{kinds[k]} {slots[k]})')
            continue
        mutable = k == "a" or (k == "c" and exclusive)
        mode = "&mut " if mutable else "&"
        actuals.append(f"{mode}p[{places[k]}]")
        ends = [operand(part) for part in places[k].split("..")]
        sliced = len(ends) == 2
        formals.append(f"{k}: {mode}{'[u8]' if sliced else 'u8'}")
        steps.append(f".{'range' if sliced else 'index'} {base+t} {' '.join(map(str, ends))} {t}")
        args.append(f'({quote(k)}, .{"slice" if sliced else "elem"} {str(mutable).lower()} {base+t})')
        t += len(ends)

    needs = [k for k in "ab" if k in order]
    if read not in needs and read not in kinds:
        needs.append(read)
    helper = "".join(f"    requires {k}.len() > 0\n" for k in needs)
    parameters = ", ".join(f"{k}: {types.get(k, 'usize')}" for k in names)
    clauses = "".join(f"    requires {test}\n" for test in pre)
    if "z" in order:
        if read == "z":
            rhs, source = "*z", f".take {order.index('z')}"
        elif read == "x":
            rhs, source = "x", f".drop {order.index('x')} {order.index('z')}"
        else:
            raise ValueError("unsupported boxed helper")
    elif read == "x":
        rhs, source = "x", f".value {order.index('x')}"
    else:
        rhs, source = f"{read}[{index}]", f".get {order.index(read)} {index}"
    src = f"""fn put({', '.join(formals)})
{helper}{{
    a[{pos}] = {rhs};
}}

fn fill(p: &mut [u8; 8], {parameters})
{clauses}{{
    put({', '.join(actuals)});
}}

fn main() {{}}
"""
    required = [order.index(k) for k in needs]
    shape = (f"⟨8, {items(inputs)}, {items(conditions)}, {items(steps)}, {items(args)}, "
             f"{required}, {order.index('a')}, {pos}, {source}⟩")
    return src.encode(), shape


# Use one countermodel per edited program. Integers and zero-list lengths
# follow binder order. The helper probes use singleton byte slices.
def case(name, count, digest, controls=(), **options):
    src, shape = fixture(**options)
    edits = []
    for edit, old, new, changed, failed, ints, overrides in controls:
        other, expected = fixture(**{**options, **overrides})
        if src.count(old) != 1 or src.replace(old, new) != other:
            raise ValueError(f"unexpected mutation for {name}.{edit}")
        lengths = [1 if failed.startswith("put#") else 8] * len(ints)
        edits.append((edit, old, new, list(changed), "main::" + failed, ints, lengths, expected))
    return name, src, count, digest, edits, shape


def computed(order, count, digest, controls=(), read="x"):
    return case("Calc" + order.upper(), count, digest, controls, order=order,
                sizes="lo mid", pre=("lo < mid", "mid < 8"), b="mid..mid + 1",
                read=read)


CASES = (
    case("Simple", 4, "c5b2c810ec1c55f8edbb0db94615ed3579c71d350b88cf5b9032f051d632f6d3",
         order="ax", sizes="lo hi", pre=("lo < hi", "hi <= 8"), a="lo..hi"),
    case("Mixed", 8, "76968d1cccc073d0b9b748a39bf35509769cf0c278c24caa438ebf137553f3d6", (
        ("Overlap", b"lo..mid", b"lo..hi", range(2, 9), "fill#s2.disjoint.1",
         [0, 0, 1, 2, 0, 0, 2, 1, 2], dict(a="lo..hi")),
        ("Empty", b"lo < mid", b"lo <= mid", range(2, 9), "fill#s2.precondition.1",
         [0, 0, 0, 1, 0, 0, 0, 0, 1], dict(pre=("lo <= mid", "mid < hi", "hi <= 8"))),
        ("Other", b"mid < hi", b"mid <= hi", range(2, 9), "fill#s2.precondition.2",
         [0, 0, 1, 1, 0, 0, 1, 1, 1], dict(pre=("lo < mid", "mid <= hi", "hi <= 8"))),
        ("Long", b"hi <= 8", b"hi <= 9", range(2, 9), "fill#s1.bounds.2",
         [0, 0, 1, 9, 0, 0, 1], dict(pre=("lo < mid", "mid < hi", "hi <= 9"))),
        ("Store", b"a[0]", b"a[1]", [1], "put#s0.bounds.1", [0, 0, 0], dict(pos=1)),
    )),
    case("Reverse", 8, "af7408e37d8486773a30088b45abcd1d01d68feb8036f86a4b242c22622b6ebc", (
        ("Alias", b"mid..hi", b"lo..hi", [2, 4, 5, 6, 7, 8], "fill#s2.disjoint.1",
         [0, 0, 1, 2, 0, 0, 2, 0, 1], dict(b="lo..hi")),
    ), order="bxa"),
    case("Load", 9, "c2f8fac5816c06941083b6602d393f17d33556bfa1b9f46b4e17f1ed1fa7b670", (
        ("Read", b"b[0]", b"b[1]", [2], "put#s1.bounds.1", [0, 0, 0, 0], dict(index=1)),
    ), read="b"),
    case("Separate", 8, "dfc41447ad9ce18f9e2665841156d63841fe89a695623dba577cf5c135f47bb3",
         sizes="lo mid start hi", b="start..hi",
         pre=("lo < mid", "mid <= start", "start < hi", "hi <= 8")),
    case("Four", 13, "46563c21dfdd26f7c4bcb43f7cd341434a647e5f5a71b05d6c8c95a1a1a565af", (
        ("Alias", b"x, &p[mid..hi]", b"x, &p[lo..mid]", range(7, 14), "fill#s3.disjoint.2",
         [0, 0, 1, 2, 0, 0, 1, 1, 2, 0, 1], dict(c="lo..mid")),
    ), order="abxc", c="mid..hi", read="c"),
    case("Index", 10, "61de32c578ff49186eb9450811099fcc2c6e0db9dcb600ea51552dcbd996044d", (
        ("Inside", b"&p[mid]", b"&p[lo]", range(6, 11), "fill#s3.disjoint.2",
         [0, 0, 1, 2, 0, 0, 1, 1, 2, 0], dict(c="lo")),
    ), order="abxc", c="mid"),
    case("IndexMut", 11, "cb6f7efda00784773df554efba7f658b5a32c81c686effc6dc67ef791b9c2023", (
        ("Inside", b"&mut p[hi]", b"&mut p[mid]", range(6, 12), "fill#s3.disjoint.3",
         [0, 0, 1, 2, 0, 0, 1, 1, 2, 1], dict(c="mid")),
    ), order="abxc", c="hi", exclusive=True, pre=("lo < mid", "mid < hi", "hi < 8")),
    case("PairIndex", 14, "2c95d98abf4e7b9c5f3f4ab6509d3089a05ecca752da4bab74526c2395e4dc6f", (
        ("Alias", b"&p[mid]", b"&p[hi]", range(7, 15), "fill#s4.disjoint.5",
         [0, 0, 1, 2, 0, 0, 1, 1, 2, 2, 2], dict(d="hi")),
    ), order="abxcd", c="hi", d="mid", exclusive=True, pre=("lo < mid", "mid < hi", "hi < 8")),
    case("EmptyRange", 12, "b1c2ab246f23caff7d697347f95e6a1b4d09471bc703abb269a74a50e9741959",
         order="abxc", c="hi..hi", exclusive=True),
    case("Subtract", 9, "5cc9accdcf9270aaf0a15cc77b923a2ad77ae8df9ea0b29399d905af84032bbc", (
        ("Underflow", b"lo - 0", b"lo - 1", range(2, 10), "fill#s0.overflow.1",
         [0, 0, 1, 2, 0], dict(a="lo - 1..mid")),
    ), a="lo - 0..mid"),
    computed("abx", 9, "614caa0835babfd9581b98728455b62f984c8d60392f2e30e594b3c99116ff29", (
        ("Overflow", b"+ 1", b"+ 18446744073709551615", range(4, 10), "fill#s1.overflow.1",
         [0, 0, 1, 0, 0, 1], dict(b="mid..mid + 18446744073709551615")),
        ("Long", b"+ 1", b"+ 2", range(4, 10), "fill#s2.bounds.2",
         [0, 0, 7, 0, 0, 7, 9], dict(b="mid..mid + 2")),
        ("Empty", b"+ 1", b"+ 0", range(4, 10), "fill#s3.precondition.2",
         [0, 0, 1, 0, 0, 1, 1, 1, 1], dict(b="mid..mid + 0")),
    )),
    computed("axb", 10, "199a5908b4add29a4744705b05d664f597daef9c7faa11418b48a6c2b27bed27", read="b"),
    computed("bax", 9, "ac65eabef9a01846bbc9da0eb3873cda584400113107a0404b29cafb680bdacd"),
    computed("bxa", 10, "f500cdb34334c0a826fa5153a53a94c08c3d7af9b44662bc40fd3b5ac88fc4b8", read="b"),
    computed("xab", 9, "134e3ff88928856269d597b43434da17260f2c4a48bc2f088df3cedaf3c6e928"),
    computed("xba", 10, "e25b952d943ba663d88bce8408153f88938da97458cdff6ebd1e89bc5cf5ea9e", read="b"),
    # The drop and unbox variants have identical goal digests. Their
    # separate Core pins and expected shapes distinguish their effects.
    case("Box", 8, "7555387aedbb81d2d58d2fd08baba75c7b9ae3ea138e8fbe17af65c07fa60a90", (
        ("Store", b"a[0]", b"a[1]", [1], "put#s0.bounds.1", [0, 0, 0, 0], dict(pos=1)),
    ), order="abxz"),
    case("Dereference", 8, "fea64745dc369229d171259cf5cca260e8302ee635c3be5df695b83015c4fd89", (
        ("Overlap", b"lo..mid", b"lo..hi", range(2, 9), "fill#s2.disjoint.1",
         [0, 0, 1, 2, 0, 0, 0, 2, 1, 2], dict(a="lo..hi")),
    ), order="abxz", read="z"),
    case("CalcBox", 9, "0162e328de1bb2a73c462f1bfd357c7865899c5183cd37c4f0d41fd748a38fa0", (
        ("Long", b"+ 1", b"+ 2", range(4, 10), "fill#s2.bounds.2",
         [0, 0, 7, 0, 0, 0, 7, 9], dict(b="mid..mid + 2")),
    ), order="abxz", sizes="lo mid", pre=("lo < mid", "mid < 8"), b="mid..mid + 1"),
    case("TakeBox", 9, "ae04c5ee19374e74815887b880fc3403480f6a1be5b35dabf5646dfdee4ec4e0", (
        ("Empty", b"+ 1", b"+ 0", range(4, 10), "fill#s3.precondition.2",
         [0, 0, 1, 0, 0, 0, 1, 1, 1, 1], dict(b="mid..mid + 0")),
    ), order="abxz", sizes="lo mid", pre=("lo < mid", "mid < 8"), b="mid..mid + 1", read="z"),
)
