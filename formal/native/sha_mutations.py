"""Verify that actual SHA state, schedule, rounds and ABI faults fail replay."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from macho import Image, require
import sha_compress
import sha_initial
import sha_final
import sha_update
import sha_digest


def check(path, core):
    img = Image(path)
    core = json.loads(core.read_bytes())
    cases = [
        ("_mk_fn6", 0x4C, 1 << 10, sha_initial, "initial length field"),
        ("_mk_fn18", 0x40, 1 << 10, sha_initial, "SHA512 variant constant address"),
        ("_mk_fn12", 0xC8, 1 << 10, sha_compress, "small sigma rotate"),
        ("_mk_fn12", 0x170, 1 << 5, sha_compress, "choice register"),
        ("_mk_fn23", 0x108, 1 << 10, sha_compress, "round constant address or state input"),
        ("_mk_fn23", 0x198, 1 << 5, sha_compress, "round loop target"),
        ("_mk_fn20", 0xDC, 1 << 10, sha_final, "SHA-512 final block boundary"),
        ("_mk_fn7", 0x74, 1 << 10, sha_update, "SHA-256 streaming compression threshold"),
        ("_mk_fn144", 0xB8, 1 << 10, sha_digest, "schema-hash block fill"),
    ]
    for sym, off, mask, checker, reason in cases:
        addr = img.address(sym) + off
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "check"
            candidate = root / "candidate.dylib"
            content = bytearray(img.data)
            pos = img.text.offset + addr - img.text.addr
            require(0 <= off < len(img.symbol(sym)[1]), "mutation outside target function")
            (w,) = struct.unpack_from("<I", content, pos)
            struct.pack_into("<I", content, pos, w ^ mask)
            candidate.write_bytes(content)
            try:
                checker.run(Image(candidate), core, out)
            except subprocess.CalledProcessError:
                if checker is sha_digest:
                    raise
                print("Rejected", reason, flush=True)
            except (ValueError, KeyError, IndexError, TypeError):
                print("Rejected", reason, flush=True)
            else:
                raise ValueError("accepted " + reason)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    a = p.parse_args()
    check(a.image, a.core)
