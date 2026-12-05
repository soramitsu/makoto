"""Check authored input, including comments, strings, documentation, and scripts."""

import io
import os
from pathlib import Path
import re
import tokenize


# Prefix the entries so the list itself can pass the same whole-token check.
entries = """
k_sorry k_axiom k_native_decide k_bv_decide k_unsafe k_partial
k_implemented_by k_extern k_opaque
""".split()
pattern = re.compile(r"\b(?:" + "|".join(item.removeprefix("k_") for item in entries) + r")\b")
root = Path(__file__).resolve().parents[1]
native_audits = Path("audit/NativeProof")
rust_source_probes = {
    "countdown_projection.py": {
        'SOURCES = {"ukehi/src/countdown/source.rs": ["Source", "k_opaque", "term", "args"],',
        '("Lift(a) | Coerce(a) | View(a) => child(a)?", "Lift(_) | Coerce(_) | View(_) => k_opaque(vec![])"),',
    },
    "prefix_source.py": {'if "k_unsafe" in tokens(differences).split():'},
}


def rust_literal_positions(path, source):
    """Permit exact Rust arguments and source probes in host-side audit scripts."""
    if path.parent != native_audits or path.suffix != ".py":
        return set()

    rust_flag = '"--k_extern"'.replace("k_", "")
    probes = {probe.replace("k_", "") for probe in rust_source_probes.get(path.name, set())}
    lines = source.splitlines()
    matches = set()
    for item in tokenize.generate_tokens(io.StringIO(source).readline):
        line, column = item.start
        if item.type == tokenize.STRING and (item.string == rust_flag or lines[line - 1].strip() in probes):
            matches.update((line, column + part.start()) for part in pattern.finditer(item.string))
    return matches


def check(path, source):
    foreign = rust_literal_positions(path, source)
    failures = []
    for line, contents in enumerate(source.splitlines(), 1):
        for match in pattern.finditer(contents):
            if (line, match.start()) not in foreign:
                failures.append(f"{path}:{line}: forbidden token {match.group()}")
    return failures


def check_policy():
    banned_proof = "theorem unfinished : False := k_sorry".replace("k_", "")
    rust_args = 'args = ["rustc", "--k_extern", artifact]'.replace("k_", "")
    host_script = native_audits / "fixture.py"
    for path in (Path("Makoto/Fixture.lean"), native_audits / "Generated.lean", Path("tests/Fixture.lean.in")):
        if len(check(path, banned_proof)) != 1:
            raise SystemExit(f"token policy accepted a forbidden proof in {path}")
    if check(host_script, rust_args):
        raise SystemExit("token policy rejected a standalone Rust flag")
    embedded = f'{rust_args}\nlean = """\n{banned_proof}\n"""'
    if len(check(host_script, embedded)) != 1:
        raise SystemExit("token policy failed to distinguish embedded Lean from Rust arguments")
    probe_script = native_audits / "countdown_projection.py"
    for embedded in ('lean = """\nk_opaque hidden : Nat := 0\n"""', 'lean = "k_opaque" + " hidden : Nat := 0"'):
        if len(check(probe_script, embedded.replace("k_", ""))) != 1:
            raise SystemExit("token policy accepted a forbidden declaration in a source probe script")


def main():
    check_policy()
    errors = []
    for directory, children, files in os.walk(root):
        children[:] = sorted(child for child in children if child not in {".lake", "__pycache__"})
        for filename in sorted(files):
            path = Path(directory) / filename
            errors.extend(check(path.relative_to(root), path.read_text(encoding="utf-8")))
    if errors:
        raise SystemExit("\n".join(errors))
    print("Source token check passed")


if __name__ == "__main__":
    main()
