"""Compose optimized tag readers with the release prefix decoder."""

from collection_calls import Ptr, bytes_of
from itertools import product
from macho import require
from tagged_read import Tagged, run


class ReleaseTagged(Tagged):
    def __init__(self, args, prefix_ok, room_order):
        super().__init__(*args)
        self.prefix_ok = prefix_ok
        self.room_order = room_order

    def callee(self):
        out = self.x[8]
        require(self.count == 0 and out.area == "stack" and
                self.read(self.x[0], 16) == self.read(Ptr("desc"), 16), "invalid release prefix call")
        require((self.x[1], self.x[2], self.x[3]) == ("afterTag", "end", self.layout != 0),
                "incorrect tag reader prefix arguments")
        # All source digits are unconstrained. The prefix proof bounds
        # fieldStart by end, including the zeroed payload on prefix failure.
        self.store(out, bytes_of(self.prefix_ok, 8) + bytes_of("wordCount", 8) + bytes_of("fieldStart", 8))
        self.count += 1
        self.x = {i: v for i, v in self.x.items() if 19 <= i <= 29 or i == 31}
        self.x[30] = "continuation"
        self.q = {}
        self.cmp = None

    def extra(self, w):
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        if w & 0xffe0fc00 == 0xcb000000:
            require((self.x[n], self.x[m]) == ("end", "fieldStart"), "wrong field bound subtraction")
            self.x[d] = "availableBytes"
        elif w & 0xffe0fc00 == 0x8b000000:
            require((self.x[n], self.x[m]) == ("fieldStart", "wordCount"), "wrong field extent")
            self.x[d] = "fieldEnd" if self.room_order <= 0 else "discarded-field-end"
        else:
            return super().extra(w)
        return True

    def order(self, a, b):
        if (a, b) == ("wordCount", "availableBytes"):
            return self.room_order
        return super().order(a, b)


def tagged_case(r, target, args, domains=None):
    _, _, _, first, bound, tag, span_ok = args
    if first >= 0 or bound > 0 or tag >= 2:
        cases = [(0, 0)]  # In every such case the prefix call must be absent.
    else:
        cases = [(p, c) for p, c in product((0, 1), (-1, 0, 1)) if (p and c <= 0) == span_ok]
    observations = set()
    for prefix_ok, room_order in cases:
        state = ReleaseTagged(args, prefix_ok, room_order)
        if domains:
            domains.trace("payload::"+args[0], state, r, target)
        else:
            state.exec(r, target)
        observations.add(state.verify())
    require(len(observations) == 1, "prefix failure cause changed tagged result")
    return observations.pop()


def check(image, core, out, available, domains=None):
    require("payload::get_prefix" in available, "release tagged readers require the release prefix proof")
    return run(image, core, out, lambda r,t,a: tagged_case(r,t,a,domains), "get_prefix")
