"""Verify that actual SHA state, schedule, rounds and ABI faults fail replay."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from macho import Image, check_compression, check_initial, check_update, require
import sha_final
import sha_digest
import sha_test_entries


def check(path, core):
    img = Image(path)
    core = json.loads(core.read_bytes())
    cases = [
        ("_mk_fn6", 0x4C, 1 << 10, check_initial, "initial length field"),
        ("_mk_fn18", 0x40, 1 << 10, check_initial, "SHA512 variant constant address"),
        ("_mk_fn12", 0xC8, 1 << 10, check_compression, "small sigma rotate"),
        ("_mk_fn12", 0x170, 1 << 5, check_compression, "choice register"),
        ("_mk_fn23", 0x108, 1 << 10, check_compression, "round constant address or state input"),
        ("_mk_fn23", 0x198, 1 << 5, check_compression, "round loop target"),
        ("_mk_fn20", 0xDC, 1 << 10, sha_final.run, "SHA-512 final block boundary"),
        ("_mk_fn7", 0x74, 1 << 10, check_update, "SHA-256 streaming compression threshold"),
        ("_mk_fn144", 0xB8, 1 << 10, sha_digest.run, "schema-hash block fill"),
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
                checker(Image(candidate), core, out)
            except subprocess.CalledProcessError:
                if checker is sha_digest.run:
                    raise
                print("Rejected", reason, flush=True)
            except (ValueError, KeyError, IndexError, TypeError):
                print("Rejected", reason, flush=True)
            else:
                raise ValueError("accepted " + reason)


def check_release(path, corefile):
    """Change valid machine instructions and require the specific failed obligation."""
    img = Image(path)
    core = json.loads(corefile.read_bytes())
    entries = {core["fns"][i]["name"]["module"] + "::" + core["fns"][i]["name"]["name"]: row
               for i, row in img.core_entries(core).items()}
    cases = [
        ("sha2::compress", 0xC4, 0x138C1D8E, 1 << 10, check_compression, "counterexample to SHA compression"),
        ("sha512::compress", 0xA4, 0x93CC058E, 1 << 11, check_compression, "counterexample to SHA compression"),
        ("sha2::update", 0x68, 0x92401509, 1 << 10, check_update, "unexpected instruction"),
        ("sha512::finalize", 0xDC, 0xF101C2FF, 1 << 10, sha_final.run, "native SHA finalizer differs"),
        ("sha2::digest", 0x88, 0x94000074, 1, sha_digest.run, "compressor or block argument mismatch"),
        ("sha256::schema_hash", 0xBC, 0xF101011F, 1 << 10, sha_digest.run, "incorrect block fill"),
        ("sha256::schema_digest_block_boundaries", 0xF4, 0x52800000, 1 << 5, sha_test_entries.run,
         "unproved closed test return or callee"),
    ]
    for name, offset, original, change, proof, diagnostic in cases:
        addr, raw = entries[name]
        observed, = struct.unpack_from("<I", raw, offset)
        if name == "sha2::digest":
            # Both recorded link orders call the retained compressor here.
            target = entries["sha2::compress"][0]
            displacement = target - (addr + offset)
            require(observed in (original, 0x97FFFEDB) and displacement % 4 == 0
                    and -(1 << 27) <= displacement < (1 << 27)
                    and observed == 0x94000000 | ((displacement // 4) & 0x3ffffff),
                    "stale release SHA mutation site")
            original = observed
        require(observed == original, "stale release SHA mutation site")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            candidate = root / "fault.dylib"
            data = bytearray(img.data)
            struct.pack_into("<I", data, img.text.offset + addr - img.text.addr + offset, original ^ change)
            candidate.write_bytes(data)
            try:
                args = [Image(candidate), core, root / "proof"]
                if proof is sha_test_entries.run:
                    args.append(set(entries))
                proof(*args)
            except ValueError as exc:
                require(diagnostic in str(exc), "unexpected rejection: " + str(exc))
                print(f"Rejected {name}+{offset:#x}: {exc}", flush=True)
            else:
                raise ValueError("accepted release SHA mutation in " + name)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("--release", action="store_true")
    a = p.parse_args()
    (check_release if a.release else check)(a.image, a.core)
