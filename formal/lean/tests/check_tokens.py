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
    "countdown_projection.py": {'RUST_NODE = "k_opaque"'},
    "prefix_source.py": {'if "k_unsafe" in tokens(differences).split():'},
}
# Rust harnesses name Core data or call a builder method. Permit the word in
# just that line. The harness bytes are sealed in reports, so keep the spelling.
rust_harness_lines = {
    # The diagnostic term head must agree with Ukehi's actual Rust tag.
    native_audits / "countdown_projection.rs":
        'if !matches!(&t,Term::App(h,args) if **h==Term::Const("core-k_opaque") && args.len()==arity) {',
    Path("audit/S1/raw_data.rs"): "f.k_partial().public();",
    Path("audit/S1/raw_observe.rs"): "f.k_partial();",
}
v2 = Path("Makoto/V2.lean")
host_signatures = tuple(line.removeprefix("k_") for line in (
    "k_opaque Makoto.V2.Env.lookup : List Int → List Int → Int",
    "k_opaque Makoto.V2.Host.os_x25519_public : List Int → List Int",
    "k_opaque Makoto.V2.Host.os_x25519_shared : List Int → List Int → List Int",
    "k_opaque Makoto.V2.Host.os_mlkem768_public : List Int → List Int",
    "k_opaque Makoto.V2.Host.os_mlkem768_decap : List Int → List Int → List Int",
    "k_opaque Makoto.V2.Host.os_chacha_seal : List Int → List Int → List Int → Int → List Int → Int → List Int",
    "k_opaque Makoto.V2.Host.os_chacha_open : List Int → List Int → List Int → Int → List Int → Int → List Int",
    "k_opaque Makoto.V2.Host.os_argon2id : List Int → Int → List Int → Int → Int → Int → List Int",
    "k_opaque Makoto.V2.Host.os_bls_sign : List Int → List Int → Int → List Int → List Int → List Int",
))


def host_positions(source):
    """Require exactly the bodyless snapshot and eight H4 observations at the end of V2.

    The Lean audit also checks the elaborated declarations and dependencies.
    Check the entire suffix so a body on the next line cannot be overlooked.
    """
    before, end, tail = source.partition("\nend Makoto.V2\n")
    if not end:
        return set()
    # Each declaration may have a single documentation comment. The ordinary
    # scan below still checks all its words, including those inside comments.
    doc = r"(?:/--(?:(?!/-|-/).)*-/\n)?"
    expected = "".join(r"\n" + doc + "(" + re.escape(s) + r")\n" for s in host_signatures)
    match = re.fullmatch(expected, tail, re.DOTALL)
    if not match:
        return set()
    first = (before + end).count("\n") + 1
    return {(first + tail.count("\n", 0, match.start(i)), 0) for i in range(1, len(host_signatures) + 1)}


def rust_literal_positions(path, source):
    """Permit exact Rust arguments and source probes in host-side audit scripts."""
    if path in rust_harness_lines:
        before, _, after = rust_harness_lines[path].partition("k_")
        return {(line, text.index(before) + len(before))
                for line, text in enumerate(source.splitlines(), 1)
                if text.strip() == before + after}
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
    if path == v2:
        foreign = host_positions(source)
        if not foreign:
            failures.append(f"{path}: expected all bodyless host observations at the end of the prelude")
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
    for path, probe in rust_harness_lines.items():
        call = "    " + probe.replace("k_", "")
        if check(path, call):
            raise SystemExit(f"token policy rejected the reviewed Rust line in {path}")
        if not check(path, call + " // " + banned_proof) or not check(path.with_name("other.rs"), call):
            raise SystemExit(f"token policy accepted an unreviewed line beside {path}")
    signatures = host_signatures
    valid = "namespace Makoto.V2\nend Makoto.V2\n" + "".join(f"\n{s}\n" for s in signatures)
    if check(v2, valid) or not check(Path("Makoto/Other.lean"), valid):
        raise SystemExit("host observations must occur only in the V2 prelude")
    for signature in signatures:
        for changed in ("", signature + "\n  := default", signature.replace("List Int", "List Nat", 1)):
            if not check(v2, valid.replace(signature, changed)):
                raise SystemExit(f"token policy accepted an altered declaration for {signature}")
    for changed in (
        valid.replace("Env.lookup", "Env.read"),
        valid.replace("→ Int\n", "→ Prop\n"),
        valid.replace(signatures[0], signatures[1]),
        valid.replace(signatures[0], signatures[0] + "\n  := fun _ _ => 0"),
        valid + "  := fun _ => []\n",
        valid + signatures[1] + "\n",
        valid.replace(signatures[1], "-- " + signatures[1]),
        valid.replace(signatures[0], f"/-- {signatures[1]} -/\n" + signatures[0]),
        f'def text := "{signatures[0]}"\n' + valid,
    ):
        if not check(v2, changed):
            raise SystemExit("token policy accepted an altered host declaration")


def main():
    check_policy()
    if not (root / v2).is_file():
        raise SystemExit(f"missing rules 2 prelude: {v2}")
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
