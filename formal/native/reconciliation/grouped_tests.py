#!/usr/bin/env python3
"""Independent negative checks for the grouped source, adapters and matching controls.

Only edit scratch copies. No archived executable or embedded script runs.
The full acceptance checks are separate in grouped_run and grouped_verify.
"""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import grouped_verify as audit, room_tests
else:
    import grouped_verify as audit
    import room_tests

import grouped_runs
import mixes

verify, require = audit.verify, audit.require
source = audit.room_verify.source
edited = room_tests.edited


def check(bundle):
    run = bundle / "grouped-run"
    previous, base = bundle / "room-run", bundle / "run"
    verify.inputs(run, bundle / "tools", expected_obligations=audit.grouped_run.TOTAL)
    fixture = mixes.grouped_fixture(run)
    raw = mixes.check_inputs(run, fixture)
    report = verify.wrapper.check_mutations(run / "measure")
    rejected = []

    @contextmanager
    def reject(label, reason):
        try:
            yield
        except ValueError as e:
            require(reason in str(e), f"wrong rejection for {label}: {e}")
            rejected.append(label)
        else:
            raise ValueError(f"accepted changed {label}")

    # Test the binding independently of the Python wrapper decoder, even
    # if the change still encodes a well-formed ARM64 instruction.
    _, _, wrapper = verify.wrapper.linked(run / "measure")
    audit.bind_words(wrapper, audit.HERE)
    for module, _, first, end in audit.PARTS:
        for pc in range(first, end):
            altered = bytearray(wrapper)
            altered[pc * 4] ^= 1
            with reject(f"{module} word {pc}", module + " linked words"):
                audit.bind_words(altered, audit.HERE)
        altered = bytearray(wrapper)
        for pc in range(first, end):
            altered[pc * 4:pc * 4 + 4] = altered[pc * 4:pc * 4 + 4][::-1]
        with reject(module + " endian", module + " linked words"):
            audit.bind_words(altered, audit.HERE)

    with tempfile.TemporaryDirectory(prefix="grouped-controls-") as tmp:
        work = Path(tmp)
        current = shutil.copytree(run, work / "current", symlinks=True)
        verify.inventory(current)
        package = current / "package"

        def project():
            with tempfile.TemporaryDirectory(dir=work) as d:
                return audit.grouped_run.check_source(package, base, Path(d) / "expected", previous)

        project()
        src = package / "src/reconciliation.mkt"
        text = src.read_bytes()
        for label, before, after in [
            ("borrow direction", b"if c > s {", b"if c < s {"),
            ("difference", b"if s - c != w {", b"if s - c > w {"),
            ("collected amount", b"add_wide(t.maintenance_collected, c)",
             b"add_wide(t.maintenance_collected, w)"),
            ("premature store", b"match a2 {", b"t.maintenance_scheduled = ns;\n        match a2 {"),
        ]:
            with edited(src, text.replace(before, after, 1)), reject(label, "changed grouped source"):
                project()
        core = package / "target/release" / source.PACKAGE
        ofuda = core.with_suffix(".ofuda")
        with edited(core, core.read_bytes() + b" "), reject("Core bytes", "artifact changed"):
            project()
        with edited(ofuda, ofuda.read_bytes() + b"\n"), reject("Ofuda encoding", "noncanonical"):
            project()
        for label, keys, value, reason in [
            ("assumption", ["assumptions"], ["extra"], "assumptions"),
            ("reopened", ["summary", "open"], 1, "proof summary"),
            ("unproved", ["obligations", 0, "status"], "open", "changed"),
            ("changed goal", ["obligations", 0, "goal"], "sha256:" + "0" * 64, "grouped receipt"),
            ("dependency", ["obligations", 0, "depends_on"], ["extra"], "grouped receipt"),
        ]:
            record = json.loads(ofuda.read_bytes())
            dest = record
            for k in keys[:-1]:
                dest = dest[k]
            dest[keys[-1]] = value
            with edited(ofuda, source.canonical(record)), reject(label, reason):
                project()

        # Rehash the outer manifest after every edit. The independent input
        # pins and per-witness addresses still have to reject these changes.
        manifest = current / "manifest.json"
        witness = next(iter(sorted(core.with_suffix(".evidence").iterdir())))
        image = (current / "measure").read_bytes()
        require(image.count(raw) == 1, "ambiguous batch in image")
        alternate = mixes.matching_reference(current, grouped_runs.REFERENCES["difference"])
        cases = [(witness.relative_to(current).as_posix(), witness.read_bytes() + b" ", "evidence digest"),
                 ("selfcheck.rs", alternate, "wrong 7f2d9dfc input selfcheck.rs"),
                 ("kernel.o", (previous / "kernel.o").read_bytes(), "wrong 7f2d9dfc input kernel.o")]
        for pc, mask in audit.grouped_arm.EDITS.items():
            data = bytearray(raw)
            ix = pc * 4
            data[ix:ix+4] = (int.from_bytes(data[ix:ix+4], "little") ^ mask).to_bytes(4, "little")
            cases.append(("measure", image.replace(raw, data), "baseline body changed"))
        for i, (name, data, reason) in enumerate(cases):
            info = json.loads(manifest.read_bytes())
            info["files"][name] = verify.digest(data)
            updated = (json.dumps(info, sort_keys=True, indent=2) + "\n").encode()
            with edited(current / name, data), edited(manifest, updated), \
                    reject(f"rehash {i} {name}", reason):
                if i == 0:
                    verify.inputs(current, bundle / "tools", expected_obligations=audit.grouped_run.TOTAL)
                else:
                    mixes.check_inputs(current, mixes.grouped_fixture(current))
    require(len(rejected) == len(set(rejected)), "duplicate control")
    return {**report, "count": len(rejected), "rejected": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(p.parse_args().archive), indent=2, sort_keys=True))
