"""Negative controls for closed caller loans and proof identity/dependency binding."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

from closed_text import initialized
from core_arm import run as execute
from core_expr import Terms, boolean
from coverage_audit import proof_inventory
from flow import linkage
from macho import Image, require
from package_closed import PackageCalls
from utf8 import Routine


def evidence_controls(image, core, entries, ids):
    names = ["payload::get_span", "collections::next_entry", "simdutf8::valid_utf8",
             "literal::prefix_crc", "literal::format"]
    rows = []
    for name in names:
        i = ids[name]
        addr, data = entries[i]
        rows.append({"name":name, "id":i, "address":addr, "bytes":len(data),
                     "machine_sha256":sha256(data).hexdigest(), "requires_entries":[]})
    rows[1]["requires_entries"] = [names[0]]
    fixture = {"first":rows, "corroboration":[{"name":names[0]}]}
    _, callees = proof_inventory(image, core, fixture)
    require(callees[names[1]] == [names[0]] and set(callees[names[4]]) == set(names[2:4]),
            "lost direct call or helper-transitive call")
    mutations = [(0, "name", names[1]), (0, "id", -1), (0, "address", 0), (0, "bytes", 1),
                 (0, "machine_sha256", "0"*64), (0, "requires_entries", ["payload::put_span"]),
                 (2, "requires_entries", [names[2]])]
    for index, key, bad in mutations:
        altered = deepcopy(fixture)
        altered["first"][index][key] = bad
        try:
            proof_inventory(image, core, altered)
        except ValueError:
            continue
        raise ValueError(f"proof identity accepted altered {key}")
    return len(mutations)


def check(image, core, *, literals_only=False):
    entries = image.core_entries(core)
    ids = {f["name"]["module"]+"::"+f["name"]["name"]:i for i,f in enumerate(core["fns"])}
    controls = 0 if literals_only else evidence_controls(image, core, entries, ids)
    class Cached(PackageCalls):
        helper_total = True
    cases = [
        ("collections::empty_and_multi_element_sequences", 0x30, 0x910803e0, "slice descriptor outside stack"),
        ("collections::map_entry_boundaries", 0x58, 0x9100e3e8, "overlapping iterator return and descriptor"),
        ("literal::literal_roundtrip_and_capacity", 0x98, 0xaa0303e4, "aliased two writable caches"),
        ("literal::literal_spelling_and_invalid_text", 0x90, 0xd10203a8, "return overlaps input descriptor"),
        ("text::owns_validated_bytes_and_preserves_failures", 0x70, 0xb101414a, "wrong zero-loop increment"),
        ("text::owns_validated_bytes_and_preserves_failures", 0x90, 0xb90ffd1f, "overrun zero-loop tail"),
    ]
    if literals_only:
        cases = [case for case in cases if case[0].startswith("literal::")]
    for name, off, word, label in cases:
        i = ids[name]
        addr, data = entries[i]
        mutant = bytearray(image.data)
        pos = image.text.offset + addr - image.text.addr + off
        require(struct.unpack_from("<I",mutant,pos)[0] != word, "ineffective mutation: " + label)
        struct.pack_into("<I", mutant, pos, word)
        with TemporaryDirectory(prefix="closed-loan-control-") as temporary:
            file = Path(temporary)/"mutant.dylib"
            file.write_bytes(mutant)
            changed = Image(file)
            addr, data = changed.core_entries(core)[i]
            if name.startswith("text::"):
                try:
                    initialized(Routine(addr,data),changed,*linkage(changed))
                except ValueError:
                    continue
                raise ValueError("accepted " + label)
            t = Terms()
            t.concrete_stack = True
            calls = Cached(core, changed, t, set(ids))
            paths, _ = execute(data,{},t,boolean(True),1,True,addr,changed,calls=calls)
            require(not paths, "accepted " + label)
    return len(cases)+controls


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path)
    p.add_argument("core",type=Path)
    a = p.parse_args()
    print(f"{check(Image(a.image),json.loads(a.core.read_bytes()))} closed-proof and identity mutations rejected.")
