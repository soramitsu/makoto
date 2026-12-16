"""Check unsigned radix theorems directly against Ukehi's Norito declarations."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from frame_checksum import FORMAL, HERE, REPO

NATIVE = REPO / "crates/kamotsu/src/native_proof"
CONTROLS = (
    ("var_bytes", "((128 : Int) + (x0_value %", "((127 : Int) + (x0_value %",
     "encoding_equation"),
    ("groups", "((1 : Int) + (MakotoPkg.m_payload.sf_groups",
     "((2 : Int) + (MakotoPkg.m_payload.sf_groups", "width_equation"),
    ("digits", "(x0_value / x0_radix)", "x0_value", "digits_equation"),
    ("le_value", "((Makoto.Seq.get x0_data x0_at) +",
     "((Makoto.Seq.get x0_data (x0_at + (1 : Int))) +", "fixed_equation"),
    ("prefix", "(x0_at + (8 : Int))", "(x0_at + (7 : Int))", "prefix_unique"),
)


def changed_declaration(source, name, before, after):
    start = re.search(rf"(?m)^def m_payload\.sf_{name} ", source)
    if not start:
        raise ValueError(f"missing sf_{name}")
    rest = source[start.start():]
    end = rest.index("\n\n")
    declaration = rest[:end]
    if declaration.count(before) != 1:
        raise ValueError(f"expected one {before!r} inside sf_{name}")
    return source[:start.start()] + declaration.replace(before, after) + rest[end:]


def inside_theorem(output, proof, theorem):
    lines = proof.splitlines()
    start = next(n for n, line in enumerate(lines, 1) if line.startswith(f"theorem {theorem} "))
    end = next((n for n, line in enumerate(lines, 1)
                if start < n and re.match(r"^(def |theorem |open Lean in)", line)), len(lines) + 1)
    errors = re.findall(r"(?m)^Checked\.lean:(\d+):\d+: error:", output)
    return any(start <= int(line) < end for line in errors)


def extract(text, start, end):
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"expected one source range between {start!r} and {end!r}")
    return text[text.index(start):text.index(end)]


def build_adapter(root):
    # Only the classifier is private. Compile its production source as written
    # against the exact public library artifacts chosen by Cargo in this run.
    src = (NATIVE / "radix_equations.rs").read_text()
    (root / "classify.rs").write_text(extract(src, "#[derive(Clone, Copy", "fn add(g:"))
    src = (NATIVE / "instances.rs").read_text()
    methods = (extract(src, "fn read(t:", "fn reads<'") +
               extract(src, "pub(super) fn cell_interval<'", "// A list of integers reads"))
    (root / "interval.rs").write_text(methods)
    shutil.copyfile(HERE / "radix_adapter.rs", root / "main.rs")
    shutil.copyfile(HERE / "radix_publication.rs", root / "publication.rs")
    return compile_adapter(root, root / "main.rs", "radix-adapter")


def compile_adapter(root, source, name):
    # Let Cargo pick and link the entire dependency graph under its build lock.
    # A separately invoked rustc can see a stable libkamotsu.rlib alias and
    # hashed transitive artifacts from different concurrent workspace builds.
    crate = root / (name + "-crate")
    crate.mkdir()
    manifest = crate / "Cargo.toml"
    manifest.write_text(
        '[package]\nname = "makoto-audit-' + name + '"\nversion = "0.0.0"\nedition = "2021"\n'
        '[workspace]\nresolver = "2"\n'
        '[dependencies]\n'
        'kamotsu = { path = ' + json.dumps(str(REPO / "crates/kamotsu")) + ' }\n'
        'ukehi = { path = ' + json.dumps(str(REPO / "crates/ukehi")) + ' }\n'
        # Adapters such as direct_let compile the production search module.
        'num-bigint = "0.4"\n'
        'serde_json = "1"\n'
        '[[bin]]\nname = "makoto-audit-' + name + '"\npath = ' +
        json.dumps(str(source.resolve())) + '\n[lints.rust]\nwarnings = "deny"\n')
    shutil.copyfile(REPO / "Cargo.lock", crate / "Cargo.lock")
    metadata = ["cargo", "metadata", "--format-version=1", "--offline"]
    workspace = json.loads(subprocess.check_output(metadata, cwd=REPO))
    local = json.loads(subprocess.check_output(metadata, cwd=crate))
    pinned = {pkg["id"] for pkg in workspace["packages"]}
    if any(pkg["id"] not in pinned for pkg in local["packages"] if pkg["source"]):
        raise ValueError("observer resolved a dependency outside the workspace lock")
    messages = subprocess.check_output(
        ["cargo", "build", "--offline", "--locked", "--message-format=json-render-diagnostics",
         "--target-dir", workspace["target_directory"]], cwd=crate, text=True)
    executable, = (Path(event["executable"]) for line in messages.splitlines()
                   if (event := json.loads(line)).get("executable"))
    output = root / name
    shutil.copy2(executable, output)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-radix-") as work:
        root = Path(work)
        (root / "MakotoPkg").mkdir()
        defs = root / "MakotoPkg/Defs.lean"
        adapter = build_adapter(root)
        subprocess.run([adapter, args.package.resolve(strict=True), defs], cwd=REPO, check=True)
        original = defs.read_text()
        proof = (HERE / "NoritoRadix.lean.inc").read_text()
        (root / "Checked.lean").write_text(proof)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join((work, str(FORMAL / ".lake/build/lib/lean")))}
        lean, checker = (subprocess.check_output(["lake", "env", "which", tool], cwd=FORMAL,
                                                text=True).strip() for tool in ("lean", "leanchecker"))
        compile_defs = [lean, "-Dlinter.unusedVariables=false", "-o", "MakotoPkg/Defs.olean",
                        "MakotoPkg/Defs.lean"]
        check = [lean, "-DwarningAsError=true", "-o", "Checked.olean", "Checked.lean"]
        for command in [compile_defs, check, [checker, "Checked"]]:
            subprocess.run(command, cwd=root, env=env, check=True)
        for name, before, after, theorem in CONTROLS:
            defs.write_text(changed_declaration(original, name, before, after))
            subprocess.run(compile_defs, cwd=root, env=env, check=True)
            result = subprocess.run(check, cwd=root, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode == 0 or not inside_theorem(result.stdout, proof, theorem):
                raise SystemExit(f"expected the {name} change to fail {theorem}:\n{result.stdout}")
        print(f"Checked Norito radix declarations sha256:{hashlib.sha256(original.encode()).hexdigest()} "
              f"for arbitrary inputs and rejected all {len(CONTROLS)} changed declarations.")


if __name__ == "__main__":
    main()
