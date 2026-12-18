#!/usr/bin/env python3
"""Check the reservation audit's input validation without running any retained code."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import acquire_verify as audit
else:
    import acquire_verify as audit


def reject(message, run, *args):
    try:
        run(*args)
    except ValueError as exc:
        audit.require(str(exc) == message, "unexpected diagnostic " + str(exc))
    else:
        raise ValueError("accepted " + message)


def check(lifetime, observed):
    before = audit.pinned(lifetime / "proof")
    image = audit.reservation_image.load(observed / "project")
    modules = audit.base.caller.sources(audit.PRINTS, {})
    audit.bind(modules, image)
    count = 0
    for key, label, index in (("scratch", "scratchWords", 149),
                              ("try_reserve_exact", "reserveWords", 24),
                              ("finish_grow", "finishWords", 70)):
        start, raw = image[key]
        words = raw.copy()
        words[index] ^= 1
        reject("different Lean words " + label, audit.bind, modules,
               {**image, key: (start, words)})
        count += 1
    for key, name in (("scratch", "scratchBase"), ("try_reserve_exact", "reserveBase"),
                      ("finish_grow", "growBase"), ("_malloc", "mallocBase")):
        start, words = image[key]
        reject("different linked address " + name, audit.bind, modules,
               {**image, key: (start+4, words)})
        count += 1
    copy = modules["AcquireCopy"].replace(b"0x3cc883e0", b"0x3cc883e1", 1)
    reject("different Lean words copyWords", audit.bind, {**modules, "AcquireCopy": copy}, image)
    with TemporaryDirectory(prefix="reservation-guard-") as tmp:
        root = Path(tmp)
        # Equal directories alone cannot establish the identity of a base.
        for path in (root / "archive/proof", root / "local"):
            path.mkdir(parents=True)
            (path / "Altered.olean").write_bytes(b"invalid")
        for archive in (root / "archive", lifetime):
            reject("changed lifetime proof inventory", audit.build, archive,
                   observed, root / "local", root / "out", root / "no-tools", 1)
            audit.require(not (root / "out").exists(), "copied an unqualified module")
        alias = root / "alias"
        alias.symlink_to((lifetime / "proof").resolve(), target_is_directory=True)
        reject("supply a trusted rebuild outside the archive", audit.build, lifetime,
               observed, alias, root / "out", root / "no-tools", 1)
        reject("choose a new output outside the base", audit.build, lifetime,
               observed, root / "local", root / "local/out", root / "no-tools", 1)
    # Changing the recorded digest to match a different compiled object
    # must fail even when regeneration sees exactly the same change.
    changed = {"modules": {"AcquireProgram": {"sha256": {"olean": "0" * 64}}}}
    reject("different acquisition report", audit.check_report, audit.encoded({}), changed)
    reject("unqualified acquisition report", audit.check_report, audit.encoded(changed), changed)
    print("Pinned files", len(before), "image changes", count+1, "base controls", 4,
          "report controls", 2)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("lifetime", "observed"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    check(args.lifetime, args.observed)
