"""Test arithmetic replay after updating all public hashes of a changed witness."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from libraries.studies.qualification import require

TARGETS = {
    "blst": "bls_min_pk::multiply_digit#s5.overflow.1",
    "blake2": "blake2::update#s64.overflow.1",
    "record_reader": "compact_record::count#s11.overflow.1",
}

DEPENDENCIES = {"blst": ["sha2"], "record_reader": ["norito", "sha2", "simdutf8"]}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def address(data):
    return hashlib.sha256(b"makoto.evidence.v1\0" + data).hexdigest()


def reject_zero_weights(tool, source, env):
    """Keep the shape and address valid so rejection must come from proof replay."""
    name = source.name
    item = TARGETS[name]
    with tempfile.TemporaryDirectory(prefix="field-witness-") as tmp:
        root = Path(tmp).resolve()
        package = root / name
        for sibling in [name, *DEPENDENCIES.get(name, [])]:
            shutil.copytree(source.parent / sibling, root / sibling, ignore=shutil.ignore_patterns("target"))
        release = package / "target/release"
        shutil.copytree(source / "target/release", release)
        receipt = release / (name + ".ofuda")

        def verify():
            proc = subprocess.run([tool, "--message-format", "json", "verify", "--unreviewed",
                                   receipt, release / name], cwd=package, env=env, text=True,
                                  capture_output=True)
            return proc.returncode, [json.loads(line) for line in proc.stdout.splitlines() if line]

        code, rows = verify()
        require(code == 0 and any(r["kind"] == "verify" and r["outcome"] == "accepted" for r in rows),
                f"{name} copied release failed verification")
        doc = json.loads(receipt.read_bytes())
        require(canonical(doc) == receipt.read_bytes(), "Noncanonical Ofuda")
        goal, = [o for o in doc["obligations"] if o["id"] == item]
        path = release / (name + ".evidence") / goal["evidence"].removeprefix("sha256:")
        witness = json.loads(path.read_bytes())
        require(witness["id"] == item and witness["goal"] == goal["goal"]
                and path.name == address(path.read_bytes()) and canonical(witness) == path.read_bytes(),
                f"{item} evidence binding changed")
        weights = witness["weights"]
        require(weights and any(weights[0]), f"{item} first branch has no nonzero weight")
        weights[0] = [0] * len(weights[0])
        changed = canonical(witness)
        replacement = path.with_name(address(changed))
        require(not replacement.exists(), "Expected a distinct evidence digest")
        path.rename(replacement)
        replacement.write_bytes(changed)
        goal["evidence"] = "sha256:" + replacement.name
        receipt.write_bytes(canonical(doc))
        code, rows = verify()
        errors = [r for r in rows if r["kind"] == "diagnostic"]
        # Reopening a goal also changes the regenerated status and summary (O0701).
        require(code == 1 and errors and errors[0]["code"] == "K0402"
                and all(r["code"] == "O0701" for r in errors[1:])
                and item in errors[0]["message"] and "rejected the arithmetic witness" in str(errors[0]["notes"]),
                f"{item} expected a replay rejection, got exit {code} and {errors}")
        print(f"Verifier rejected the readdressed zero-weight witness for {item}", flush=True)
