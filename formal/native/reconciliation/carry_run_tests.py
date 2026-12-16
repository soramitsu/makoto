#!/usr/bin/env python3
"""Exercise carry and payment source and Ofuda checks on disposable copies.

These controls bypass the run manifest so that each change has to fail at the
intended projection check. Run carry_run.py separately for actual proof replay.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import carry_run, source, verify
else:
    import carry_run
    import source
    import verify


def check(root: Path, base: Path, payment=False):
    if payment:
        if __package__:
            from . import pay_verify as variant
        else:
            import pay_verify as variant
    else:
        variant = carry_run
    label = "payment" if payment else "carry"
    rejected = []
    with TemporaryDirectory(prefix="carry-controls-") as tmp:
        work = Path(tmp)
        package = shutil.copytree(root / "package", work / "package", symlinks=True)
        baseline = shutil.copytree(base, work / "base", symlinks=True)
        verify.inventory(package)
        verify.inventory(baseline)

        def project():
            with TemporaryDirectory(dir=work) as staging:
                return variant.check_source(package, baseline, Path(staging) / "expected")

        def reject(name, path, edited, reason):
            original = path.read_bytes()
            verify.require(edited != original, "no-op control " + name)
            try:
                path.write_bytes(edited)
                project()
            except ValueError as exc:
                if reason not in str(exc):
                    raise
                rejected.append(name)
            else:
                raise ValueError("accepted changed " + name)
            finally:
                path.write_bytes(original)

        pristine = project()
        module = package / "src/reconciliation.mkt"
        artifact = package / "target/release" / source.PACKAGE
        receipt = artifact.with_suffix(".ofuda")
        ofuda = json.loads(receipt.read_bytes())
        first, second = ofuda["obligations"][:2]
        reject("low operand", module, module.read_bytes().replace(b"l +% v;", b"l +% l;", 1),
               f"changed {label} source")
        if payment:
            spec = package / "src/reconciliation.spec.mkt"
            for name, old in [
                ("conservation priority", b"    ensures !conserves(s, c, w) ==> result == 1"),
                ("shape refusal", b"    ensures result.code == 7 ==> !shape_ok"),
                ("counter identity", b"    ensures result == 4 && k == 1 ==>"),
                ("actual overflow", b"    ensures result == 5 && k == 0 ==>"),
            ]:
                reject(name, spec, spec.read_bytes().replace(old, b"", 1), "changed payment source")
            reject("payment guard", module, module.read_bytes().replace(b"if s != c {", b"if s > c {", 1),
                   "changed payment source")
        reject("artifact bytes", artifact, artifact.read_bytes() + b" ", "artifact changed")
        reject("noncanonical Ofuda", receipt, receipt.read_bytes() + b"\n", "noncanonical")
        bad = "sha256:" + "a" * 64
        for name, path, replacement, reason in [
            ("assumption", ["assumptions"], ["extra"], "assumptions"),
            ("partial function", ["partial"], ["extra"], "assumptions"),
            ("intrinsic", ["intrinsics"], ["extra"], "assumptions"),
            ("open count", ["summary", "open"], 1, "proof summary"),
            ("proved count", ["summary", "proved"], variant.TOTAL - 1, "proof summary"),
            ("duplicate ID", ["obligations", 0, "id"], second["id"], "unique goals"),
            ("goal", ["obligations", 0, "goal"], bad, first["id"]),
            ("dependency", ["obligations", 0, "depends_on"], ["extra"], first["id"]),
            ("proof status", ["obligations", 0, "status"], "assumed", first["id"]),
            ("axiom", ["obligations", 0, "axioms"], ["extra"], first["id"]),
            ("evidence", ["obligations", 0, "evidence"], bad, "evidence inventory"),
            ("Core", ["core"], bad, "Core changed"),
            ("tree", ["sources", "tree"], bad, "source inventory"),
            ("build", ["toolchain", "build"], bad, "release changed"),
            ("profile", ["toolchain", "saniwa_profile"], "saniwa/0.1", "release changed"),
        ]:
            changed = deepcopy(ofuda)
            obj = changed
            for key in path[:-1]:
                obj = obj[key]
            obj[path[-1]] = replacement
            if payment and name in ("goal", "dependency"):
                reason = "goal counts"
            reject(name, receipt, source.canonical(changed), reason)
        verify.require(project() == pristine, f"{label} projection changed across controls")
    return {"core": pristine["core"], "ofuda_sha256": pristine["ofuda_sha256"],
            "rejected": rejected, "count": len(rejected)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="archived carry or payment run")
    parser.add_argument("--base", type=Path, required=True, help="original 844-goal run")
    parser.add_argument("--output", type=Path, help="new JSON report file")
    parser.add_argument("--pay", action="store_true", help="exercise the stronger payment contract")
    args = parser.parse_args()
    if args.output and args.output.exists():
        parser.error("--output must be a new file")
    text = json.dumps(check(args.archive, args.base, args.pay), indent=2, sort_keys=True)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            f.write(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
