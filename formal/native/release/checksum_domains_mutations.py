"""Run counterexamples through the release checksum call-site domain verifier."""
import argparse
import json
from pathlib import Path
import struct
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_expr import Terms
from macho import Image, require
from release import checksum_domains as domains
from release.checksum_domains_fixtures import Caller


def check(imagefile, corefile):
    original = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    transfers = domains.inventory(original, core)
    edits = [
        ("seal_frame", -8, 0xd2800000, 0xd2800020, "unexpected CRC destination"),
        ("write_frame", -4, 0xaa1303e2, 0x92800002, "CRC span exceeds its source or destination"),
        ("open_frame", -8, 0x8b1802e1, 0xcb1802e1, "CRC span exceeds its source or destination"),
        ("crc64_xz", 0, None, None, "incomplete caller set"),
        ("checksum_and_alignment", -4, 0xd2800000, 0xd2800020, "invalid fixture CRC loan"),
    ]
    rejected = []
    with tempfile.TemporaryDirectory() as directory:
        for name, offset, expected, replacement, reason in edits:
            pc, branch = transfers[name][0]
            location = pc + offset
            byte = original.text.offset + location - original.text.addr
            data = bytearray(original.data)
            previous, = struct.unpack_from("<I", data, byte)
            require(previous == (branch if expected is None else expected), "wrong mutation site")
            struct.pack_into("<I", data, byte, previous ^ 1 if replacement is None else replacement)
            file = Path(directory)/"changed.dylib"
            file.write_bytes(data)
            mutated = Image(file)
            try:
                if name == "crc64_xz":
                    domains.inventory(mutated, core)
                elif name == "checksum_and_alignment":
                    funcs = {addr: core["fns"][i]["name"]["name"] for i,(addr,_) in mutated.core_entries(core).items()
                             if core["fns"][i]["name"]["module"] == "frame"}
                    funcs[mutated.address(domains.HELPER)] = "crc"
                    start = next(k for k,v in funcs.items() if v == name)
                    state = domains.Closed(mutated, funcs)
                    state.observed = {}
                    state.check(mutated.function(start)[0])
                else:
                    reader = name == "open_frame"
                    mod = domains.frame_read if reader else domains.frame_write
                    syms, ids = mod.bind(mutated, core)
                    state = (domains.Reader if reader else domains.Writer)(mutated, ids, Terms(), name, mod.Sample())
                    state.observed, state.copy = set(), name == "write_frame"
                    state.result(syms[name])
            except ValueError as error:
                require(reason in str(error), f"unrelated rejection at {location:#x}: {error}")
            else:
                raise ValueError(f"accepted {name} mutation at {location:#x}")
            rejected.append(dict(caller=name, pc=location, reason=reason))
        entries = original.core_entries(core)
        idx = next(i for i,f in enumerate(core["fns"]) if f["name"] == {"module":"frame", "name":"checksum_and_alignment"})
        symbol = f"_mk_fn{idx}"
        start, body = entries[idx]
        insns = domains.words(body)
        for old, reason in ((0x910303e8, "unaligned private Header result"),
                            (0x910203e0, "unaligned slice descriptor")):
            offset = 4*insns.index(old)
            data = bytearray(original.data)
            at = original.text.offset + start - original.text.addr + offset
            struct.pack_into("<I",data,at,old + (1<<10))
            file.write_bytes(data)
            changed = Image(file)
            funcs = {a:core["fns"][i]["name"]["name"] for i,(a,_) in entries.items()
                     if core["fns"][i]["name"]["module"] == "frame"}
            funcs[changed.address(domains.HELPER)] = "crc"
            state = Caller(changed,funcs)
            state.observed = {}
            try:
                state.check(symbol)
            except ValueError as error:
                require(reason in str(error), f"unrelated private ABI rejection at {at:#x}: {error}")
            else:
                raise ValueError(f"accepted misaligned private ABI argument at {at:#x}")
            rejected.append(dict(caller="checksum_and_alignment",pc=start+offset,reason=reason))
    return rejected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.image, a.core), indent=2))
