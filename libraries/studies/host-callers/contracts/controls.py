"""Check the settings model and the explicit client verification policy."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import isolated_env, require

ITEM = "configured_staking_commit_and_lease_controls"
CALLER = "operator_profile::" + ITEM


def settings(tool, export, env):
    """Mutate a private source tree, excluding all locks, targets and evidence."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        for manifest in export.glob("*/Kamotsu.toml"):
            shutil.copytree(manifest.parent, root / manifest.parent.name,
                            ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        package = root / "iroha_config"
        path = package / "src/operator_profile.mkt"
        original = path.read_text(encoding="utf-8")
        end = original.index("fn initial(")
        start = original.rindex("#[contract_model(", 0, end)
        case = original[start:end]
        require(case.endswith(")]\n") and "sha256:" in case, "Expected the initial settings model")
        ids = [f"{CALLER}#s{site}.assert.1" for site in (8, 9, 10, 16)]

        def probe(text):
            path.write_text(text, encoding="utf-8")
            proc = subprocess.run([tool, "--message-format", "json", "prove", "--native-proofs",
                                   "--item", CALLER], cwd=package, env=env, text=True, capture_output=True)
            return [json.loads(line) for line in proc.stdout.splitlines() if line], proc.returncode

        wrong = edit(original, ITEM, "s.policy.lease_drain_ms == 1001;", "s.policy.lease_drain_ms == 1002;")
        for text, expected in [(original, []), (original[:start] + original[end:], ids), (wrong, ids[:1])]:
            rows, code = probe(text)
            require(outcomes(rows, code, expected) == ids, "Changed settings assertion inventory")
            print(f"{CALLER} opened {expected}")

        invalid = original.replace('let backend = b"pipa-r/pasta";', 'let backend = b"pipa-r/pastx";', 1)
        rows, code = probe(invalid)
        errors = [row for row in rows if row["kind"] == "diagnostic"]
        require(code > 0 and [row["code"] for row in errors] == ["U0009"]
                and "operator_profile::initial" in errors[0]["message"]
                and not any(row["kind"] == "obligation" for row in rows),
                f"Expected rejection of the false declaration, got {errors}")
        print("Changed initial implementation rejected with U0009")


def client(tool, package, env):
    """The default verifier must refuse the allocation, network, random and clock effects."""
    artifact = package / "target/release/iroha"
    proc = subprocess.run([tool, "--message-format", "json", "verify", "--unreviewed",
                           artifact.with_suffix(".ofuda"), artifact], cwd=package, env=env,
                          text=True, capture_output=True)
    rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
    errors = [row for row in rows if row["kind"] == "diagnostic"]
    require(proc.returncode > 0 and [row["code"] for row in errors] == ["O0916"] * 4
            and all(sum(f"`{effect}`" in row["message"] for row in errors) == 1
                    for effect in ("alloc", "net", "rand", "time")),
            f"Unexpected default verifier response {errors}")
    print("Default client policy refused alloc, net, rand and time with O0916")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("package", type=Path, help="exported iroha_config directory or built iroha directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        package = args.package.resolve()
        env = isolated_env(Path(work).resolve())
        if package.name == "iroha_config":
            settings(args.kamotsu.resolve(), package.parent, env)
        elif package.name == "iroha":
            client(args.kamotsu.resolve(), package, env)
        else:
            parser.error("expected iroha_config or iroha")
