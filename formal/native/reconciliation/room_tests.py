#!/usr/bin/env python3
"""Check the headroom projection and its pins without building or executing archived code.

Run room_run.py separately for actual proof replay and the locked rebuild.
"""

import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

if __package__:
    from . import pay_verify, room_run, source, verify
else:
    import pay_verify
    import room_run
    import source
    import verify

import mixes


@contextmanager
def edited(path, data):
    original = path.read_bytes()
    verify.require(data != original, "no-op control " + path.name)
    try:
        path.write_bytes(data)
        yield
    finally:
        path.write_bytes(original)


def check(root, base, payment, tools):
    # Verify the complete archives first. The projection controls below then
    # bypass the outer hashes to test the independent checks inside them.
    for run, total, fixture in [(base, 844, mixes.rebuilt_fixture),
                                (payment, pay_verify.TOTAL, mixes.pay_fixture),
                                (root, room_run.TOTAL, mixes.room_fixture)]:
        verify.inputs(run, tools, expected_obligations=total)
        body = mixes.check_inputs(run, fixture(run))

    rejected = []

    @contextmanager
    def reject(name, reason):
        try:
            yield
        except ValueError as exc:
            if reason not in str(exc):
                raise
            rejected.append(name)
        else:
            raise ValueError("accepted changed " + name)

    with TemporaryDirectory(prefix="room-controls-") as tmp:
        work = Path(tmp)
        current = shutil.copytree(root, work / "run", symlinks=True)
        verify.inventory(current)
        package = current / "package"

        def project():
            with TemporaryDirectory(dir=work) as stage:
                return room_run.check_source(package, base, Path(stage) / "expected", payment)

        pristine = project()
        delta = pristine["comparison"]
        source.expect("goal transitions", [len(delta[k]) for k in ("changed", "added", "removed")],
                      [1052, 583, 110])
        module = package / "src/reconciliation.mkt"
        spec = package / "src/reconciliation.spec.mkt"
        for name, path, old, new in [
            ("capacity guard", module, b"if has_room(acc, len)", b"if len > 0"),
            ("carry", module, b"let nh = h + c;", b"let nh = h;"),
            ("remaining rows", module, b"flags[i], len - i);", b"flags[i], len);"),
            ("capacity contract", spec, b"t.payment_collected.hi as int + rows",
             b"t.payment_collected.hi as int"),
        ]:
            raw = path.read_bytes()
            verify.require(raw.count(old) == 1, "ambiguous control " + name)
            with edited(path, raw.replace(old, new)), reject(name, "changed capacity source"):
                project()

        artifact = package / "target/release" / source.PACKAGE
        receipt = artifact.with_suffix(".ofuda")
        with edited(artifact, artifact.read_bytes() + b" "), reject("Core bytes", "artifact changed"):
            project()
        with edited(receipt, receipt.read_bytes() + b"\n"), reject("Ofuda encoding", "noncanonical"):
            project()
        bad = "sha256:" + "f" * 64
        for name, keys, value, reason in [
            ("source tree", ["sources", "tree"], bad, "source inventory"),
            ("Core digest", ["core"], bad, "Core changed"),
            ("open obligation", ["summary", "open"], 1, "proof summary"),
            ("assumption", ["assumptions"], ["extra"], "assumptions"),
            ("goal digest", ["obligations", 0, "goal"], bad, "capacity receipt"),
            ("evidence digest", ["obligations", 0, "evidence"], bad, "evidence inventory"),
            ("dependency", ["obligations", 0, "depends_on"], ["extra"], "capacity receipt"),
        ]:
            changed = json.loads(receipt.read_bytes())
            obj = changed
            for key in keys[:-1]:
                obj = obj[key]
            obj[keys[-1]] = value
            with edited(receipt, source.canonical(changed)), reject(name, reason):
                project()

        previous = json.loads((payment / receipt.relative_to(current)).read_bytes())
        previous["obligations"].reverse()
        with reject("payment receipt order", "payment receipt"):
            room_run.compare_goals(previous, json.loads(receipt.read_bytes()))

        # A matching manifest alone must not authorize different C, object,
        # linked instructions or a different primary Rust reference.
        manifest = current / "manifest.json"
        image = (current / "measure").read_bytes()
        verify.require(image.count(body) == 1, "ambiguous linked body")
        matched = mixes.matching_reference(current, mixes.MATCHED)
        mixes.matching_reference(current, mixes.HEADROOM)
        for name, data, reason in [
            ("kernel.c", (current / "kernel.c").read_bytes() + b" ", "wrong 7f2d9dfc input kernel.c"),
            ("kernel.o", (current / "kernel.o").read_bytes() + b" ", "wrong 7f2d9dfc input kernel.o"),
            ("measure", image.replace(body, bytes([body[0] ^ 1]) + body[1:]), "baseline body changed"),
            ("selfcheck.rs", matched, "wrong 7f2d9dfc input selfcheck.rs"),
        ]:
            info = json.loads(manifest.read_bytes())
            info["files"][name] = verify.digest(data)
            updated = (json.dumps(info, indent=2, sort_keys=True) + "\n").encode()
            with edited(current / name, data), edited(manifest, updated):
                with reject(name, reason):
                    mixes.check_inputs(current, mixes.room_fixture(current))
                if name == "selfcheck.rs":
                    with reject("original Rust reference", "different Rust reference"):
                        mixes.matching_reference(current, mixes.HEADROOM)

        # Headroom includes the payment shortcut. Exercise each template pin
        # independently, leaving the checkout and the input archives untouched.
        for name in ("matched.rs", "room.rs"):
            shutil.copyfile(mixes.HERE / name, work / name)
        with patch.object(mixes, "HERE", work):
            reference = mixes.matching_reference(current, mixes.HEADROOM)
            for name, old, new, reason in [
                ("matched.rs", b"if s != c", b"if s < c", "changed matched reference"),
                ("room.rs", b"t.6 += u128::from(coll[i])", b"t.6 += u128::from(cnt[i])",
                 "changed Rust comparison"),
            ]:
                path = work / name
                with edited(path, path.read_bytes().replace(old, new)), reject(name, reason):
                    mixes.matching_reference(current, mixes.HEADROOM)
        verify.require(verify.digest(reference) == mixes.HEADROOM, "unexpected headroom reference")
        verify.require(mixes.check_inputs(current, mixes.room_fixture(current)) == body,
                       "different linked code after controls")
        source.expect("restored projection", project(), pristine)
    return {"core": pristine["core"], "ofuda_sha256": pristine["ofuda_sha256"],
            "linked_sha256": verify.digest(body), "headroom_sha256": mixes.HEADROOM,
            "rejected": rejected, "count": len(rejected)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("archive", "base", "payment", "tools"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--output", type=Path, help="new JSON report file")
    args = parser.parse_args()
    if args.output and args.output.exists():
        parser.error("--output must be a new file")
    report = check(args.archive, args.base, args.payment, args.tools)
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.output:
        with args.output.open("x", encoding="utf-8") as out:
            out.write(text + "\n")
    print(text)
