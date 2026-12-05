"""Compose release span and collection operations with the same image's get_prefix proof."""

from core_binding import binding_digest
from itertools import product

from collection_calls import Ptr, State, bytes_of, kernel, option, prove
from macho import require
from utf8 import Routine


SPANS = {"get_span", "read_field", "read_bytes"}
OPEN = {"open_entries", "open_map", "open_sequence"}
ITER = {"next_element", "next_entry"}


class ReleaseState(State):
    def __init__(self, kind, layout, map_, prefix_ok, second_ok, first_rel, second_rel, zero, at_end, left):
        self.prefix_ok = (prefix_ok, second_ok)
        self.bounds = (first_rel, second_rel)
        # These are the abstract results of the inlined span calls in the Core
        # iterators. A complete span needs both a prefix and sufficient room.
        first = prefix_ok and (kind not in ITER or first_rel <= 0)
        second = second_ok and second_rel <= 0
        super().__init__(kind, layout, map_, first, second, first_rel, zero, at_end, left)
        if kind in SPANS:
            self.span = True
            self.sizes["out"] = 24

    def callee(self):
        out = self.x[8]
        require(out.area == "stack" and self.read(self.x[0], 16) == self.read(Ptr("desc"), 16),
                "incorrect prefix slice or private result")
        index = self.count
        require(index < (2 if self.kind == "next_entry" else 1), "extra release prefix call")
        start, next_, last = self.pointers[index]
        if self.kind == "get_span":
            mode = self.map
        elif self.kind in ITER or self.kind == "read_field":
            mode = self.layout != 0
        else:
            mode = self.layout == 2
        require((self.x[1], self.x[2], self.x[3]) == (start, "end", mode), "wrong prefix arguments")
        tag = int(self.prefix_ok[index])
        # Allow arbitrary count and next even on a failed prefix, bounded only
        # by next≤end. The release callee writes zero to both on that path.
        self.store(out, bytes_of(tag, 8) + bytes_of(("count", index), 8) + bytes_of(next_, 8))
        self.count += 1
        self.x = {j: v for j, v in self.x.items() if 19 <= j <= 29 or j == 31}
        self.x[30] = "continuation"
        self.q = {}
        self.cmp = None

    def order(self, a, b):
        if isinstance(a, tuple) and a[0] == "count":
            index = a[1]
            if b == ("room", index) or b == ("limit", self.stride_shift()) and self.kind in OPEN:
                return self.bounds[index]
            if b == 0:
                return int(not self.zero)
        return super().order(a, b)

    def extra(self, w):
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        if w & 0xffc00000 == 0xd1000000:
            base = self.ptr(n)
            require(isinstance(base, Ptr) and base.area == "stack", "unexpected SUB immediate")
            self.x[d] = base.plus(-(w >> 10 & 4095))
        elif w & 0xffe0fc00 == 0xcb000000:
            index = self.count - 1
            require(index >= 0 and self.x[n] == "end" and self.x[m] == self.pointers[index][1],
                    "wrong available bytes")
            self.x[d] = ("room", index) if self.kind not in OPEN else "room"
        elif w & 0xffe0fc00 == 0x8b000000:
            index = self.count - 1
            require(index >= 0 and self.x[n] == self.pointers[index][1]
                    and self.x[m] == ("count", index), "wrong span end")
            self.x[d] = self.pointers[index][2] if self.bounds[index] <= 0 else "discarded-wrapped-sum"
        elif w & 0xffe0fc00 == 0x6a000000:  # ANDS Wd,Wn,Wm, only Z consumed.
            require(self.x[n] in (0, 1) and self.x[m] in (0, 1), "nonboolean span predicate")
            self.x[d] = self.x[n] & self.x[m]
            self.cmp = 0 if self.x[d] == 0 else 1
            self.logical_flags = True
        else:
            return False
        return True

    def cc(self, c):
        if getattr(self, "logical_flags", False):
            require(c in (0, 1), "unmodeled logical predicate flags")
        return super().cc(c)

    def verify(self):
        # Use the normal collection output verifier with the symbolic names
        # used for the concrete prefix return.
        if self.kind in OPEN:
            expected = option(self.layout, "next", "end", ("count", 0), self.map)
            ok = self.ok and self.rel <= 0 and (not self.zero or self.at_end)
            require(self.count == 1 and self.read(Ptr("out"), 48) == (expected if ok else [0]*48),
                    "incorrect release collection result")
        else:
            super().verify()


def check(image, core, out, available, domains=None):
    """Require get_prefix from this qualification before composing any caller."""
    require("payload::get_prefix" in available, "missing release get_prefix callee proof")
    mods = {"collections": OPEN | ITER | {"can_advance"}, "payload": SPANS | {"read_length", "read_count"}}
    fns = [f for f in core["fns"] if f["name"]["name"] in mods.get(f["name"]["module"], set())]
    types = [t for t in core["types"] if any(t.get(k, {}).get("name", {}).get("name") in
             ("Entries", "Entry", "Span", "Word", "Layout", "Option") for k in ("Struct", "Enum"))]
    require(binding_digest(core, [fns, types]) == "2f198d40f7ddd20bfa8006b9849e775df5c6e79ad4088faa784bb4cc19886e2a",
            "Core collection operations or data types changed")
    entries = image.core_entries(core)
    by_name = {f["name"]["name"]: entries[i] for i, f in enumerate(core["fns"])
               if f["name"]["module"] in mods and (f in fns or f["name"]["name"] == "get_prefix")}
    rows, kernels = {}, []
    for name in sorted(SPANS | OPEN | ITER):
        r = Routine(*by_name[name])
        module = "payload" if name in SPANS else "collections"
        maps = (0,) if name == "open_sequence" else (1,) if name == "open_map" else (0, 1)
        axes = (range(1 if name == "get_span" else 3), maps, (0, 1),
                (0, 1) if name == "next_entry" else (0,), (-1, 0, 1) if name not in ITER else (0,),
                (0, 1) if name in OPEN else (0,), (0, 1), (0, 1, 2) if name in ITER else (0,))
        observations = []
        for layout, map_, first, second, rel, zero, at_end, left in product(*axes):
            # For an iterator, expand each inlined span failure into failure
            # of the prefix OR a successfully decoded length exceeding room.
            def span_cases(ok):
                return [(1, -1), (1, 0)] if ok else [(0, -1), (0, 0), (0, 1), (1, 1)]
            one = span_cases(first) if name in ITER else [(first, rel)]
            two = span_cases(second) if name == "next_entry" else [(0, 0)]
            projected = set()
            for (prefix_ok, rel_one), (second_ok, rel_two) in product(one, two):
                s = ReleaseState(name, layout, map_, prefix_ok, second_ok, rel_one, rel_two,
                                 zero, at_end, left)
                if domains:
                    domains.trace(module+"::"+name, s, r, by_name["get_prefix"][0])
                else:
                    s.exec(r, by_name["get_prefix"][0])
                s.verify()
                projected.add(s.read(Ptr("out"), 1)[0] + 2*s.count)
            require(len(projected) == 1, "span failure cause leaked into Core result")
            observations.append(projected.pop())
        kernels.append(kernel(name, axes, observations, "get_span" if name in SPANS else name))
        require(len(r.seen) == len(r.words), "uninterpreted collection instruction in " + name)
        rows[module + "::" + name] = len(r.seen)
    prove(out, kernels)
    return rows
