#!/usr/bin/env python3
"""Exercise machine-, Core- and proof-level rejection on a real linked Norito image."""

import argparse
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from core_lrat import replay
from macho import Image


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", required=True, type=Path)
    parser.add_argument("--object", required=True, type=Path)
    args = parser.parse_args()
    core = json.loads(args.core.read_bytes())
    image = Image(args.object)
    funcs = image.core_entries(core)
    fid = next(i for i in funcs if core["fns"][i]["name"] == {"module": "payload", "name": "fits"})
    start, body = funcs[fid]
    text = image.text
    with tempfile.TemporaryDirectory(prefix="makoto-native-mutations-") as tmp:
        d = Path(tmp)
        patched = d / "mutant.dylib"
        source = d / "core.json"
        output = d / "results"

        def refuse(name, selected="payload::fits"):
            result = subprocess.run(
                [
                    sys.executable,
                    str(Path(__file__).with_name("core_verify.py")),
                    "--core",
                    str(source),
                    "--object",
                    str(patched),
                    "--only",
                    selected,
                    "--output",
                    str(output),
                ],
                check=False,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if result.returncode == 0 or (output / "core-results.json").exists():
                raise ValueError("accepted " + name)
            expected = (
                "Unsupported:",
                "`grind` failed",
                "unsolved goals",
                "counterexample",
                "tactic 'bv_decide' failed",
            )
            if not any(reason in result.stdout for reason in expected):
                raise ValueError(f"unexpected failure for {name}: {result.stdout}")
            print("Rejected", name, flush=True)

        source.write_bytes(args.core.read_bytes())
        for name, off, word in [
            ("constant return", 0, 0x52800000),
            ("altered carry condition", 4, int.from_bytes(body[4:8], "little") ^ 0x1000),
            ("reachable unsupported instruction", 0, 0xD4200000),
            ("return through a different register", len(body) - 4, 0xD65F0000),
        ]:
            changed = bytearray(image.data)
            pos = text.offset + start - text.addr + off
            changed[pos : pos + 4] = word.to_bytes(4, "little")
            patched.write_bytes(changed)
            refuse(name)
        changed = copy.deepcopy(core)
        op = changed["fns"][fid]["body"][0]["kind"]["Let"]["rv"]["Binary"]
        assert op["op"] == "Le"
        op["op"] = "Lt"
        source.write_text(json.dumps(changed))
        patched.write_bytes(image.data)
        refuse("strict Core fit boundary")

        source.write_bytes(args.core.read_bytes())
        for fqn, original, mask, name in [
            ("payload::write_bool", 0x38216909, 1 << 5, "wrong byte-store base"),
            ("payload::write_bool", 0x38216909, 9 ^ 31, "always store false"),
            ("payload::read_bool", 0xA900A909, 9 ^ 10, "return the cursor as the boolean value"),
            ("payload::read_char", 0x52800083, 1 << 5, "pass an incorrect width to read_word"),
            ("payload::read_char", 0x97FFFDB7, 1, "call a different linked target"),
            ("payload::read_char", 0xA9434FF4, 1, "restore a different callee-saved register"),
            ("payload::read_signed", 0xB3401D0C, 1 << 10, "wrong sign-extension bitfield"),
            ("payload::write_signed", 0xEB23807F, 1 << 13, "widen signed byte input range"),
            ("payload::read_word", 0xD378DD4A, 1 << 16, "change little-endian word assembly"),
            ("encoder::start", 0x39006109, 9 ^ 31, "clear the writer failure flag"),
            ("payload::write_wide", 0xF8216902, 2 ^ 3, "store the high half in both halves"),
            ("payload::read_wide", 0xA900A50D, 13 ^ 9, "return the high half in both fields"),
            ("payload::read_tag", 0x4F7F5421, 1 << 16, "use a different SIMD mask shift"),
            ("payload::write_tag", 0x9400048A, 1, "call a different mutable prefix target"),
            ("frame::write_word", 0x39000122, 2 ^ 31, "drop first byte of frame word"),
            ("frame::read_word", 0xB940012A, 1 << 10, "read a different four-byte window"),
        ]:
            index = next(
                i
                for i in funcs
                if core["fns"][i]["name"]["name"] == fqn.split("::")[1]
                and core["fns"][i]["name"]["module"] == fqn.split("::")[0]
            )
            addr, instructions = funcs[index]
            offset = instructions.index(original.to_bytes(4, "little"))
            pos = text.offset + addr - text.addr + offset
            changed = bytearray(image.data)
            changed[pos : pos + 4] = (original ^ mask).to_bytes(4, "little")
            patched.write_bytes(changed)
            refuse(name, fqn)

        from core_copy_source import verify as verify_copy_source

        src_copy = next(
            copy.deepcopy(f)
            for f in core["fns"]
            if f["name"] == {"module": "payload", "name": "copy_bytes"}
        )
        store = next(
            row["kind"]["Assign"]
            for row in src_copy["body"][1]["kind"]["While"]["body"]
            if "Assign" in row["kind"] and row["kind"]["Assign"]["place"]["proj"]
        )
        store["place"]["proj"][0]["Index"] = 8
        try:
            verify_copy_source(src_copy)
        except ValueError as e:
            if "Core byte access" not in str(e):
                raise
            print("Rejected different Core copy destination", flush=True)
        else:
            raise ValueError("accepted different copy destination")

        verify = [
            sys.executable,
            str(Path(__file__).with_name("core_verify.py")),
            "--core",
            str(args.core),
            "--object",
            str(args.object),
            "--only",
            "sha2::rotate_right",
        ]
        archive = d / "archive"
        subprocess.run(
            [*verify, "--output", str(archive)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=True,
        )
        report = archive / "core-results.json"
        record = json.loads(report.read_bytes())
        recheck = [*verify, "--replay", str(report)]
        subprocess.run(
            [*recheck, "--output", str(d / "replayed")],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=True,
        )
        lrat = (
            archive
            / record["proof_directory"]
            / f"CoreNative{record['entries'][0]['id']}"
            / "refutation.lrat"
        )
        lrat.write_bytes(b"")
        for issue, marker in (
            ("missing archived refutation", "proof contains no empty clause"),
            ("mismatched replay image identity", "replay artifact identity mismatch"),
        ):
            if issue.startswith("mismatched"):
                record["image_sha256"] = "0" * 64
                report.write_text(json.dumps(record))
            run = subprocess.run(
                [*recheck, "--output", str(d / "invalid-replay")],
                text=True,
                capture_output=True,
                check=False,
            )
            if (
                not run.returncode
                or marker not in run.stdout + run.stderr
                or (d / "invalid-replay/core-results.json").exists()
            ):
                raise ValueError(f"unexpected replay outcome: {run.stdout}{run.stderr}")
            print("Rejected", issue, flush=True)
        cnf, lrat = d / "problem.cnf", d / "proof.lrat"
        cnf.write_text("p cnf 1 2\n1 0\n-1 0\n")
        lrat.write_text("3 0 1 2 0\n")
        replay(cnf, lrat)
        for name, proof in [
            ("nonconflicting LRAT hint", "3 0 1 0\n"),
            ("missing LRAT clause", "3 0 1 7 0\n"),
            ("no empty LRAT clause", "3 1 0 1 0\n"),
        ]:
            lrat.write_text(proof)
            try:
                replay(cnf, lrat)
            except ValueError:
                print("Rejected", name)
            else:
                raise ValueError("accepted " + name)


if __name__ == "__main__":
    main()
