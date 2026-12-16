"""Bind the batch rule to the executable Core of the verified NiuePay release.

The caller must run kamotsu verify on this same frozen package. We independently
recompute the source inventory and artifact identities, then compare all three
reachable bodies (including local types, operands and write order) to the
patterns below. Proof annotations, source locations, site IDs and non-parameter
names are erased for that comparison. The full Core identity also covers those.
"""

import hashlib
import json
from collections import Counter
from contextlib import contextmanager
from pathlib import Path


PACKAGE = "niue_fee_reconciliation"
TREE = "sha256:36471a8398efdba82735fe3975c389848454f4c59122de44cf6441c20a34d595"
CORE = "sha256:bdc78ba91d5510bbc145efbe2d310919f59f361be107365c20a22fe8093545cb"
SOURCES = {
    "Kamotsu.toml": "manifest",
    "src/reconciliation.mkt": "module",
    "src/reconciliation.proof.mkt": "proof",
    "src/reconciliation.spec.mkt": "spec",
}
GOALS = {"add_wide": 19, "record_one": 279, "record_batch": 276}
ADD, ONE, BATCH = 13, 6, 7
U8, U64, SIZE = ({"Int": ty} for ty in ("U8", "U64", "Usize"))
WIDE, TOTALS, OUTCOME = ({"Struct": n} for n in (0, 1, 3))
OPTION = {"Option": WIDE}
COLUMNS = [
    ("kind", U8), ("scheduled", U64), ("collected", U64), ("waived", U64),
    ("count", U64), ("assessed_count", U64), ("assessed_fee", U64), ("flags", U8),
]
FIELDS = [
    ("maintenance_receipts", U64), ("maintenance_scheduled", WIDE),
    ("maintenance_collected", WIDE), ("maintenance_waived", WIDE),
    ("payment_receipts", U64), ("qualifying_payments", WIDE), ("payment_collected", WIDE),
]


def canonical(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def digest(domain, data):
    return "sha256:" + hashlib.sha256(f"makoto.{domain}.v1\0".encode() + data).hexdigest()


def expect(label, actual, expected):
    # Python equality alone accepts True for 1, False for 0, and 1.0 for 1.
    if canonical(actual) != canonical(expected):
        raise ValueError(f"reconciliation {label} changed")


def qualified(name):
    return {"module": "reconciliation", "name": name}


def executable(block):
    out = []
    for statement in block:
        if set(statement) != {"kind", "site", "span"}:
            raise ValueError("unexpected Core statement fields")
        kind = statement["kind"]
        if set(kind) == {"Ghost"}:
            continue
        if set(kind) == {"If"}:
            branch = dict(kind["If"])
            for key in ("then_block", "else_block"):
                branch[key] = executable(branch[key])
            kind = {"If": branch}
        elif set(kind) == {"Switch"}:
            switch = dict(kind["Switch"])
            switch["arms"] = [dict(a, body=executable(a["body"])) for a in switch["arms"]]
            kind = {"Switch": switch}
        elif set(kind) == {"While"}:
            loop = dict(kind["While"])
            del loop["invariants"], loop["decreases"]
            for key in ("head", "body"):
                loop[key] = executable(loop[key])
            kind = {"While": loop}
        out.append(kind)
    return out


def integer(n, ty=U64):
    return {"Const": {"Int": {"ty": ty["Int"], "value": str(n)}}}


MAX = integer(2**64 - 1)


def place(value, field=None):
    return {"local": value["Copy"], "proj": [] if field is None else [{"Field": field}]}


class Pattern:
    """Construct the expected Core, assigning local numbers in declaration order."""

    def __init__(self, params):
        self.params = params
        self.locals = []
        self.args = [self.local(ty) for _, ty, _ in params]
        self.body = []

    def local(self, ty, mutable=False, ghost=False):
        self.locals.append((ty, mutable, ghost))
        return {"Copy": len(self.locals) - 1}

    def let(self, ty, rv, mutable=False):
        dst = self.local(ty, mutable)
        self.body.append({"Let": {"dst": dst["Copy"], "rv": rv}})
        return dst

    def binary(self, op, a, b, ty="Bool"):
        return self.let(ty, {"Binary": {"op": op, "lhs": a, "rhs": b}})

    def struct(self, ty, first, second, mutable=False):
        return self.let(ty, {"Struct": {"ty": ty["Struct"], "fields": [first, second]}}, mutable)

    def call(self, ty, callee, args):
        dst = self.local(ty)
        self.body.append({"Call": {"callee": {"Fn": callee}, "args": args,
                                   "dst": dst["Copy"], "ghost_args": []}})
        return self.let(ty, {"Use": dst})

    @contextmanager
    def block(self, body):
        outer, self.body = self.body, body
        try:
            yield
        finally:
            self.body = outer

    def when(self, cond):
        branch = {"cond": cond, "then_block": [], "else_block": []}
        self.body.append({"If": branch})
        return self.block(branch["then_block"])

    def result(self, value):
        self.body.append({"Return": {"value": value}})

    def assign(self, dst, value):
        self.body.append({"Assign": {"place": dst, "src": value}})

    def reject(self, cond, code):
        with self.when(cond):
            self.result(integer(code, U8))


def add_wide():
    p = Pattern([("x", WIDE, "Value"), ("v", U64, "Value")])
    x, v = p.args
    hi = p.let(U64, {"Load": place(x, 0)})
    lo = p.let(U64, {"Load": place(x, 1)})
    with p.when(p.binary("Le", lo, p.binary("Sub", MAX, v, U64))):
        wide = p.struct(WIDE, hi, p.binary("Add", lo, v, U64))
        p.result(p.let(OPTION, {"Some": wide}))
    with p.when(p.binary("Eq", hi, MAX)):
        p.result(p.let(OPTION, "None"))
    excess = p.binary("Sub", lo, p.binary("Sub", MAX, v, U64), U64)
    low = p.binary("Sub", excess, integer(1), U64)
    wide = p.struct(WIDE, p.binary("Add", hi, integer(1), U64), low)
    p.result(p.let(OPTION, {"Some": wide}))
    return p


def commit(p, totals, counter, additions, *, grouped=False):
    """Check the count, stage every sum, then commit. No early exit writes totals."""
    count = place(totals, counter)
    p.reject(p.binary("Eq", p.let(U64, {"Load": count}), MAX), 4)
    staged = [p.struct(WIDE, integer(0), integer(0), mutable=True) for _ in additions]
    def calculate(i, amount):
        old = p.let(WIDE, {"Load": place(totals, i)})
        return p.call(OPTION, ADD, [{"Value": old}, {"Value": amount}])

    ready = [calculate(counter + 1 + i, value) for i, value in enumerate(additions)] if grouped else []
    for i, (amount, dest) in enumerate(zip(additions, staged)):
        option = ready[i] if grouped else calculate(counter + 1 + i, amount)
        value = p.local(WIDE)
        arms = [
            {"pattern": "None", "body": [{"Return": {"value": integer(5, U8)}}]},
            {"pattern": {"Some": value["Copy"]},
             "body": [{"Assign": {"place": place(dest), "src": value}}]},
        ]
        p.body.append({"Switch": {"scrutinee": option, "arms": arms}})
    p.assign(count, p.binary("Add", p.let(U64, {"Load": count}), integer(1), U64))
    for i, value in enumerate(staged, counter + 1):
        p.assign(place(totals, i), value)
    p.result(integer(0, U8))


def record_one():
    names = ("k", "s", "c", "w", "n", "ac", "af", "f")
    p = Pattern([("t", TOTALS, "RefMut")] +
                [(name, ty, "Value") for name, (_, ty) in zip(names, COLUMNS)])
    t, kind, scheduled, collected, waived, count, ac, af, flags = p.args
    p.reject(p.binary("Gt", collected, p.binary("Sub", MAX, waived, U64)), 1)
    p.reject(p.binary("Ne", p.binary("Add", collected, waived, U64), scheduled), 1)
    bits = []
    for divisor in (1, 2, 4, 8):
        x = flags if divisor == 1 else p.binary("Div", flags, integer(divisor, U8), U8)
        bits.append(p.binary("Eq", p.binary("Rem", x, integer(2, U8), U8), integer(1, U8)))

    def missing(i):
        return p.let("Bool", {"Unary": {"op": "Not", "arg": bits[i]}})

    with p.when(p.binary("Eq", kind, integer(0, U8))):
        p.reject(bits[0], 2)
        p.reject(bits[1], 2)
        p.reject(p.binary("Ne", count, integer(0)), 2)
        p.reject(missing(2), 2)
        commit(p, t, 0, [scheduled, collected, waived])
    with p.when(p.binary("Eq", kind, integer(1, U8))):
        p.reject(missing(1), 3)
        p.reject(missing(0), 3)
        p.reject(bits[2], 3)
        p.reject(p.binary("Ne", waived, integer(0)), 3)
        p.reject(p.binary("Eq", count, integer(0)), 3)
        p.reject(missing(3), 3)
        p.reject(p.binary("Ne", ac, count), 3)
        p.reject(p.binary("Ne", af, collected), 3)
        commit(p, t, 4, [count, collected])
    p.result(integer(6, U8))
    return p


def record_batch():
    p = Pattern([("t", TOTALS, "RefMut")] +
                [(name, {"Slice": ty}, "Ref") for name, ty in COLUMNS])
    totals, *columns = p.args
    length = p.let(SIZE, {"Len": place(columns[0])})
    for column in columns[1:]:
        with p.when(p.binary("Ne", p.let(SIZE, {"Len": place(column)}), length)):
            p.result(p.struct(OUTCOME, integer(0), integer(7, U8)))
    with p.when(p.binary("Gt", length, integer(65535, SIZE))):
        p.result(p.struct(OUTCOME, integer(0), integer(7, U8)))

    p.local(TOTALS, ghost=True)  # snapshot t0
    acc = p.let(TOTALS, {"Use": totals}, mutable=True)
    index = p.let(SIZE, {"Use": integer(0, SIZE)}, mutable=True)

    def finish(accepted, code):
        for i, (_, ty) in enumerate(FIELDS):
            p.assign(place(totals, i), p.let(ty, {"Load": place(acc, i)}))
        cast = p.let(U64, {"Cast": {"arg": accepted, "to": "U64", "wrapping": False}})
        p.result(p.struct(OUTCOME, cast, code))

    loop = {"head": [], "body": []}
    p.body.append({"While": loop})
    with p.block(loop["head"]):
        loop["cond"] = p.binary("Lt", index, length)
    with p.block(loop["body"]):
        args = [{"Mut": place(acc)}]
        for col, (_, ty) in zip(columns, COLUMNS):
            checked = p.local(SIZE)["Copy"]
            p.body.append({"BoundsCheck": {"dst": checked, "index": index, "place": place(col)}})
            element = {"local": col["Copy"], "proj": [{"Index": checked}]}
            args.append({"Value": p.let(ty, {"Load": element})})
        code = p.call(U8, ONE, args)
        with p.when(p.binary("Ne", code, integer(0, U8))):
            finish(index, code)
        old = p.let(SIZE, {"Load": place(index)})
        p.assign(place(index), p.binary("Add", old, integer(1, SIZE), SIZE))
    finish(length, integer(0, U8))
    return p


def project(core):
    """Require exact executable shape independently of any digest check."""
    expect("package", core["package"], PACKAGE)
    for ty, name, fields in (
        (WIDE, "Wide", [("hi", U64), ("lo", U64)]),
        (TOTALS, "Totals", FIELDS),
        (OUTCOME, "Outcome", [("accepted", U64), ("code", U8)]),
    ):
        decl = core["types"][ty["Struct"]]["Struct"]
        expect(name, [decl["name"], decl["copy"], decl["fields"]],
               [qualified(name), True, [{"name": k, "ty": t} for k, t in fields]])
    for i, make in ((ADD, add_wide), (ONE, record_one), (BATCH, record_batch)):
        name = make.__name__
        f, p = core["fns"][i], make()
        expect(name + " index", [j for j, fn in enumerate(core["fns"])
                                if fn["name"] == qualified(name)], [i])
        expect(name + " identity", [f["name"], f["public"], f["test"], f["intrinsic"]],
               [qualified(name), i != ADD, False, None])
        expect(name + " conditions", [f["requires"], f["effects"], f["decreases"]], [[], [], []])
        expect(name + " result", f["ret"], {ADD: OPTION, ONE: U8, BATCH: OUTCOME}[i])
        expect(name + " parameters", f["params"],
               [{"local": j, "mode": mode} for j, (_, _, mode) in enumerate(p.params)])
        expect(name + " arguments", [a["origin"] for a in f["locals"][:len(p.params)]],
               [{"Source": {"name": key, "shadow": 0}} for key, _, _ in p.params])
        expect(name + " locals", [(a["ty"], a["mutable"], a["ghost"]) for a in f["locals"]], p.locals)
        expect(name + " executable Core", executable(f["body"]), p.body)


def check(package: Path):
    path = package / "target" / "release" / PACKAGE
    raw = path.read_bytes()
    receipt = path.with_suffix(".ofuda").read_bytes()
    ofuda = json.loads(receipt)
    if canonical(ofuda) != receipt:
        raise ValueError("noncanonical Ofuda")
    files = [{"path": k, "role": v, "digest": digest("source", (package / k).read_bytes())}
             for k, v in SOURCES.items()]
    expect("source tree", digest("source-tree", canonical(files)), TREE)
    expect("source inventory", ofuda["sources"], {"files": files, "tree": TREE})
    expect("artifact", ofuda["artifact"],
           {"name": PACKAGE, "size": len(raw), "digest": digest("artifact", raw)})
    expect("release", [ofuda["stage"], ofuda["package"], ofuda["toolchain"]["saniwa_profile"]],
           ["S0", {"kind": "lib", "name": PACKAGE, "version": "0.1.0"}, "makoto-linear/4"])
    expect("assumptions", [ofuda["assumptions"], ofuda["partial"], ofuda["intrinsics"]], [[], [], []])
    expect("proof summary", ofuda["summary"], {"assumed": 0, "open": 0, "proved": 844, "total": 844})
    proofs = ofuda["obligations"]
    expect("unique goals", [len(proofs), len({p["id"] for p in proofs})], [844, 844])
    for proof in proofs:
        expect(proof["id"], [proof["status"], proof["axioms"]], ["proved", []])
    counts = Counter(p["id"].split("#")[0] for p in proofs)
    expect("function goals", {key: counts["reconciliation::" + key] for key in GOALS}, GOALS)
    project(json.loads(raw))
    expect("Core", [digest("core", raw), ofuda["core"]], [CORE, CORE])
    return {
        "source_tree": TREE, "core": CORE, "artifact": ofuda["artifact"]["digest"],
        "ofuda_sha256": hashlib.sha256(receipt).hexdigest(),
        "proved": len(proofs), "function_obligations": GOALS,
        "abi": {
            "target": "Darwin ARM64 little-endian",
            "totals": {"argument": "x0", "bytes": 96, "offsets": dict(zip(
                (name for name, _ in FIELDS), [0, 8, 24, 40, 56, 64, 80]))},
            "wide_offsets": {"hi": 0, "lo": 8},
            "slice_offsets": {"data": 0, "len": 8},
            "slices": [{"name": name, "stride": 1 if ty == U8 else 8,
                        "argument": f"x{i}" if i < 8 else "[sp]"}
                       for i, (name, ty) in enumerate(COLUMNS, 1)],
            "outcome": {"accepted": "x0", "code": "x1[7:0]", "unobserved_padding_bytes": 7,
                        "offsets": {"accepted": 0, "code": 8}},
        },
        "requires": [
            "Exclusive initialized 8-byte-aligned Totals disjoint from descriptors and data",
            "Stable readable 8-byte-aligned 16-byte descriptors with u64 element counts",
            "Live naturally aligned data even for empty slices, readable over each declared "
            "range without address wrap or concurrent mutation",
            "16-byte-aligned entry SP with a readable flags pointer at [sp], 112 private "
            "writable bytes below SP disjoint from caller objects, valid return address",
        ],
    }
