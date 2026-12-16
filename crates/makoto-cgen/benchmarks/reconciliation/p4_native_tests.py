#!/usr/bin/env python3
"""Exercise P4 input and timing checks without running either Linux executable.

The positive test uses four existing Apple measurement streams. Keep their
actual names and image identities. No host observation or timing is
attributed to Linux.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import struct
from tempfile import TemporaryDirectory
from unittest.mock import patch

import p4_native as runner


def count_controls(pair, inputs, root, reject):
    """Alter only scratch copies. Never execute either Linux program."""
    build = runner.p4_build
    reject("grouped selector", "unexpected P4 manifest", build.check_bundle, pair)
    reject("grouped identity", "different P4 release inputs", runner.identity, inputs)
    wrong = {"format": 1, "build": build.MANIFEST, "target": runner.TARGET, "workers": 1}
    runner.save(root / "manifest.json", wrong)
    reject("grouped measurement", "different release", runner.replay, inputs, root, count=True)

    copy = root / "pair"
    shutil.copytree(pair, copy)
    # Exercise the executable checks independently of the whole-file hashes.
    original = copy / "original/measure"
    binary = original.read_bytes()
    table, = struct.unpack_from("<Q", binary, 32)
    size, n = struct.unpack_from("<HH", binary, 54)
    headers = [struct.unpack_from("<IIQQQQQQ", binary, table + i * size) for i in range(n)]
    dynamic, = [h[2] for h in headers if h[0] == 2]
    for label, error, fmt, offset, value in [
        ("fixed address", "expected x86-64 ELF PIE", "<H", 16, 2),
        ("interpreter", "unexpected ELF interpreter", "<I", table, 3),
        ("needed library", "unexpected DT_NEEDED", "<Q", dynamic, 1),
    ]:
        data = bytearray(binary)
        struct.pack_into(fmt, data, offset, value)
        reject(label, error, build.static_pie, data)
    batch = build.linux_elf.functions(copy / "kernel.o", relocatable=True)["record_batch"]
    for case in build.CASES:
        target = copy / case / "measure"
        data = target.read_bytes()
        runner.require(data.count(batch) == 1, "ambiguous batch bytes")
        changed = bytearray(data)
        changed[data.index(batch)] ^= 1
        target.write_bytes(changed)
        reject(case + " batch", "changed linked functions", build.inventory, copy)
        target.write_bytes(data)
    for name in sorted(inputs["files"]):
        target = copy / name
        data = target.read_bytes()
        target.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        reject(name, "different P4 bundle", build.check_bundle, copy, count=True)
        target.write_bytes(data)
    extra = copy / "extra"
    extra.touch()
    reject("extra file", "unexpected file", build.check_bundle, copy, count=True)
    extra.unlink()
    obj = copy / "kernel.o"
    obj.unlink()
    reject("missing object", "incomplete P4 bundle", build.check_bundle, copy, count=True)
    obj.symlink_to((pair / "kernel.o").resolve())
    reject("linked object", "unexpected symlink", build.check_bundle, copy, count=True)
    obj.unlink()
    shutil.copyfile(pair / "kernel.o", obj)
    altered = deepcopy(inputs)
    shutil.copyfile(copy / "difference/measure", original)
    altered["files"]["original/measure"] = runner.digest(original)
    (copy / "manifest.json").unlink()
    runner.save(copy / "manifest.json", altered)
    reject("rehashed swapped control", "unexpected P4 manifest", build.check_bundle, copy, count=True)
    reject("rehashed identity", "different P4 release inputs", runner.identity, altered, count=True)


def check(bundle, *, pair=None, count=False):
    pair = pair or bundle / "p4"
    inputs = runner.p4_build.check(bundle, pair, count=count)
    build = runner.identity(inputs, count=count)
    rejected = []

    def reject(label, reason, fn, *args, **kwargs):
        try:
            fn(*args, **kwargs)
        except ValueError as e:
            runner.require(reason in str(e), f"unexpected {label} error {e}")
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    order = (("count", "difference", "difference", "grouped") if count else
             ("headroom", "difference", "difference", "headroom"))
    with TemporaryDirectory(prefix="p4-test-") as tmp, patch.object(runner, "ORDER", order):
        root = Path(tmp)
        with patch.object(runner.platform, "system", return_value="Darwin"):
            reject("wrong host", "Linux host", runner.measure, pair, inputs, root / "foreign",
                   count=count)
        runner.require(not (root / "foreign").exists(), "started on wrong host")
        images, runs = {}, []
        for i, name in enumerate(order, 1):
            chain = bundle / "comparisons" / name / "chain"
            trial = chain / ("first" if i <= 2 else "repeat")
            if name in ("grouped", "count"):
                chain = trial = bundle / (name + "-run")
            dest = root / f"{i}-{name}"
            dest.mkdir()
            for filename in ("measurement.log", "trials.csv"):
                shutil.copyfile(trial / filename, dest / filename)
            images[name] = runner.digest(chain / "measure")
            recorded = json.loads((trial / "manifest.json").read_bytes())
            if trial == chain:
                recorded["image"] = recorded["files"]["measure"]
            run = runner.record(dest, images[name], recorded["exit"])
            runner.require(all(recorded[k] == v for k, v in run.items() if k != "files")
                           and all(recorded["files"][k] == v for k, v in run["files"].items()),
                           "test input changed")
            runs.append({**run, "reference": name})
        results = runner.trials(root, runs, images)
        runner.require(len(results) == 4, "missing test run")
        reject("short run", "incomplete trial set", runner.trials, root, runs[:3], images)
        for key, change, reason in [
            ("image", images["difference"], "wrong trial identity"),
            ("reference", "difference", "wrong trial identity"),
            ("exit", 2 if runs[0]["exit"] == 0 else 0, "manifest exit"),
            ("samples", 6, "wrong trial parameters"),
            ("thread_cpu", False, "wrong trial parameters"),
        ]:
            changed = deepcopy(runs)
            changed[0][key] = change
            reject(key, reason, runner.trials, root, changed, images)
        for name in runs[1]["files"]:
            shutil.copyfile(root / "2-difference" / name, root / "3-difference" / name)
        runs[2] = runs[1]
        reject("repeated clocks", "duplicated trial file", runner.trials, root, runs, images)
        if count:
            count_controls(pair, inputs, root, reject)
    return {"build": build, "darwin_trial_files": 4, "rejected": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", required=True, type=Path)
    p.add_argument("--pair", type=Path, help="pair directory (default ARCHIVE/p4)")
    p.add_argument("--count", action="store_true", help="select count-first (default grouped)")
    args = p.parse_args()
    print(json.dumps(check(args.archive, pair=args.pair, count=args.count), indent=2, sort_keys=True))
