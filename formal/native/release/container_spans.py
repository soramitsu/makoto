"""Compose release string, tagged span and encoder forwarding with proved callees."""

import encoder_calls
from collection_calls import Ptr, bytes_of
from itertools import product
from length_write import prove
from macho import require
from span_calls import Caller, bind, checked_case, wrappers
from utf8 import Routine


class StringRead(Caller):
    def __init__(self, args, prefix_ok, room_order):
        super().__init__("payload", "read_string", *args)
        self.prefix_ok, self.room_order = prefix_ok, room_order

    def branch_link(self, address, targets):
        if address != targets["get"]:
            return super().branch_link(address, targets)
        x = self.x
        require(not self.events and self.read(x[0], 16) == self.read(Ptr("desc"), 16)
                and (x[1], x[2], x[3]) == ("pos", "end", self.layout != 0), "wrong string prefix call")
        out = x[8]
        require(out.area == "stack", "invalid string prefix result slot")
        self.store(out, bytes_of(self.prefix_ok, 8) + bytes_of("count", 8) + bytes_of("fieldStart", 8))
        self.x = {i:v for i, v in x.items() if 19 <= i <= 29 or i == 31}
        self.x[30] = "continuation"
        self.q = {}
        self.cmp = None
        self.count += 1
        self.events.append("span")

    def extra(self, w):
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        if w & 0xffe0fc00 == 0xcb000000:
            require((self.x[n], self.x[m]) == ("end", "fieldStart"), "wrong available string size")
            self.x[d] = "room"
        elif w & 0xffe00c1f == 0xfa400002 and w >> 12 & 15 == 1:
            require((self.x[n], self.x[m]) == ("count", "room"), "wrong string bound")
            self.cmp = self.room_order if self.cc(1) else 1  # NZCV=2 has C=1,Z=0.
        elif w & 0xffe0fc00 == 0x8b000000:
            require(self.prefix_ok and self.room_order <= 0 and
                    (self.x[n], self.x[m]) == ("fieldStart", "count"), "unbounded UTF-8 span")
            self.x[d] = "fieldEnd"
        else:
            return super().extra(w)
        return True


def release_case(mod, name, args, r, targets, domains=None):
    if name != "read_string":
        return checked_case(mod, name, args, r, targets)
    observations = set()
    for p, rel in product((0, 1), (-1, 0, 1)):
        if (p and rel <= 0) == args[4]:
            state = StringRead(args, p, rel)
            if domains:
                domains.trace("payload::read_string", state, r, targets)
            else:
                state.exec(r, targets)
            observations.add(state.verify())
    require(len(observations) == 1, "string outcome differs by prefix failure cause")
    return observations.pop()


def check(image, core, out, available, domains=None):
    needed = {"payload::get_prefix", "payload::put_span", "simdutf8::valid_utf8", "text::write"}
    require(needed <= available, "missing release span or text callee: " + str(needed-available))
    ids = bind(core)
    encoder_calls.bind(core)
    entries = image.core_entries(core)
    def routine(mod, name):
        return Routine(*entries[ids[mod, name]])
    rows = wrappers(routine, out / "spans", lambda *args: release_case(*args, domains=domains), "get_prefix")
    r, target = routine("encoder", "write_text"), routine("text", "write").base
    values = []
    for args in product(range(3), range(2), range(2), range(2), range(2)):
        values.append(encoder_calls.trace(r, "write_text", target, *args))
    require(len(r.seen) == len(r.words), "uninterpreted text writer forwarding instruction")
    prove([f"""
def textRows : Array Nat := #{values}
theorem textForwarding : ∀ (l : Fin 3) (failed marked success flag : Bool),
  textRows[(((l.val*2+failed.toNat)*2+marked.toNat)*2+success.toNat)*2+flag.toNat]! =
    ((!failed && success).toNat + 2*(failed || !success).toNat +
     4*(marked || (!failed && success && l.val==1)).toNat + 8*(!failed).toNat) := by decide +kernel
"""], out / "text-forwarding")
    rows["encoder::write_text"] = len(r.seen)
    return rows
