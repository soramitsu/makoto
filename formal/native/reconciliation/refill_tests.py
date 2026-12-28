#!/usr/bin/env python3
"""Exercise the cross-checks independently of the outer archive digest."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import lifetime_archive as audit, refill_image
    from .boundary_tests import reject
else:
    import lifetime_archive as audit
    import refill_image
    from boundary_tests import reject


def exercise(root):
    image = root / "boundary/observed/project"
    machine = refill_image.check(image)
    raw = (root / "replay.json").read_bytes()
    # Keep the pinned replay intact while changing each independent
    # observation. A failure at the outer manifest would miss this test.
    with TemporaryDirectory(prefix="refill-data-") as tmp:
        folder = Path(tmp)
        replay = folder / "replay.json"
        fresh = folder / "fresh.json"
        replay.write_bytes(raw)
        fresh.write_bytes(raw)
        changes = (
            ("projection/seeded/probe.json", "seeded",
             ("rows", "seed", "states_sha256", "final_state", "decisions", "draws", "sums")),
            ("observed/observation.json", "bounded", ("chunks", "live_bytes", "column_sha256", "sums")),
        )
        for path, _, _ in changes:
            (folder / path).parent.mkdir(parents=True)
            (folder / path).write_bytes((root / "boundary" / path).read_bytes())

        def check():
            return audit.refill_observation(folder, machine, replay, fresh)

        check()
        count = 0
        for path, label, fields in changes:
            original = (folder / path).read_bytes()
            for field in fields:
                changed = json.loads(original)
                value = changed[field]
                if isinstance(value, dict):
                    del value[next(iter(value))]
                elif isinstance(value, list):
                    value.pop()
                elif isinstance(value, str):
                    changed[field] = value[:-1]
                else:
                    changed[field] += 1
                (folder / path).write_bytes(audit.refill_probe._encode(changed))
                count += reject(check, label + " " + field)
            (folder / path).write_bytes(original)
        fresh.write_bytes(raw + b" ")
        count += reject(check, "different fresh generator replay")
        fresh.write_bytes(raw)
        replay.write_bytes(raw + b" ")
        count += reject(check, "noncanonical refill observation")
        replay.write_bytes(raw)
        check()
        return count


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps({"cross_checks": exercise(args.archive)}))
