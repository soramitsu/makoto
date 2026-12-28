#!/usr/bin/env python3
"""Negative controls for the bounded caller reader. Treat the image as data."""
import argparse
from copy import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import lifetime_archive as audit, boundary_storage as storage
else:
    import lifetime_archive as audit
    import boundary_storage as storage

require = audit.require


def reject(check, reason):
    try:
        check()
    except ValueError as exc:
        require(reason in str(exc), f"unexpected failure for {reason}: {exc}")
        return 1
    raise ValueError("accepted a change to " + reason)


def imports(program):
    image = storage.code.driver.arm.Image(program)
    table = storage._lazy_bindings(image)
    binder, _ = storage._binder(image)
    bad = copy(image)
    bad.dylibs = []
    count = reject(lambda: storage._binder(bad), "resolver binding")
    bad = copy(image)
    bad.bind_names = {**image.bind_names, 0x100052470: ("missing", 1, 0)}
    count += reject(lambda: storage._binder(bad), "resolver binding")
    pointers = image._section("__DATA", "__la_symbol_ptr")
    for name, (target, slot) in storage.IMPORTS.items():
        def run(obj, entries=table):
            return storage._import(obj, name, target, slot, entries, binder["start"])

        original, _ = run(image)
        bad = copy(image)
        bad.bind_names = {**image.bind_names, slot: (name, 2, 0)}
        count += reject(lambda: run(bad), "storage import")
        for attr in ("patches", "bindings", "rebases"):
            bad = copy(image)
            setattr(bad, attr, set(getattr(image, attr)) - {slot})
            count += reject(lambda: run(bad), "storage import")
        bad = copy(image)
        data = bytearray(image.data)
        data[pointers.offset + slot - pointers.addr] ^= 4
        bad.data = bytes(data)
        count += reject(lambda: run(bad), "initial lazy pointer")
        entries = bytearray(table)
        entries[original["binding_offset"]] ^= 1
        count += reject(lambda: run(image, entries), "lazy binding")
    for entry, suffix, _ in storage.FUNCTIONS.values():
        bad = copy(image)
        bad.patches = set(image.patches) | {entry}
        count += reject(lambda: storage.code._code(bad, suffix), "fixup in function")
    return count


def observations(projection, observed):
    audit.boundary_observation(projection, observed)
    with TemporaryDirectory(prefix="bounded-data-") as tmp:
        dest = Path(tmp)
        for key in ("project", "allocation.json", "observation.json"):
            (dest / key).write_bytes((observed / key).read_bytes())
        allocation, obs = dest / "allocation.json", dest / "observation.json"
        raw = allocation.read_bytes()
        count = 0
        for key, val in (("reads", 1), ("accepted", 0), ("released", 1), ("requests", 0),
                         ("code", 0), ("peak_requested_bytes", 1)):
            changed = json.loads(raw)
            case = changed["cases"][0]
            require(case[key] != val, "ineffective mutation")
            case[key] = val
            allocation.write_bytes(audit.projection.encode(changed))
            count += reject(lambda: audit.boundary_observation(projection, dest), "changed allocation report")
        allocation.write_bytes(raw + b" ")
        count += reject(lambda: audit.boundary_observation(projection, dest), "changed allocation report")
        allocation.write_bytes(raw)
        obs.write_bytes(obs.read_bytes()[:-1])
        count += reject(lambda: audit.boundary_observation(projection, dest), "different projection observation")
        obs.write_bytes((observed / "observation.json").read_bytes())
        extra = dest / "unexpected"
        extra.touch()
        count += reject(lambda: audit.boundary_observation(projection, dest), "observation files")
        extra.unlink()
        allocation.unlink()
        allocation.symlink_to(obs.name)
        count += reject(lambda: audit.boundary_observation(projection, dest), "symlink")
    return count


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    root = p.parse_args().archive
    totals = {"observations": observations(root / "projection", root / "observed"),
              "bindings": imports(root / "observed/project")}
    require(totals == {"observations": 10, "bindings": 37}, "incomplete negative controls")
    print(json.dumps(totals, sort_keys=True))
