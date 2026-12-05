"""Check the application-level checksum theorem against regenerated Norito definitions."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
REPO = FORMAL.parents[1]
EXPORT_TEST = "native_proof::frames::transport::audit::export_regenerated_frame_declarations"


def run(argv, directory, env=None):
    return subprocess.run(argv, cwd=directory, env=env, check=True)


def alter_declaration(source, name, old, new):
    marker = f"def m_frame.sf_{name} ("
    if source.count(marker) != 1:
        raise ValueError(f"expected one regenerated {name} declaration")
    start = source.index(marker)
    stop = source.index("\ntermination_by ", start)
    body = source[start:stop]
    if body.count(old) != 1:
        raise ValueError(f"expected one audited expression inside {name}")
    return source[:start] + body.replace(old, new) + source[stop:]


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--package", type=Path, required=True)
    options.add_argument("--harness", type=Path, help="Prebuilt kamotsu unit-test executable")
    args = options.parse_args()
    package = args.package.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-frame-source-") as tmp:
        root = Path(tmp)
        (root / "MakotoPkg").mkdir()
        defs = root / "MakotoPkg/Defs.lean"
        export_env = {**os.environ, "KAMOTSU_FRAME_SOURCE": str(package),
                      "KAMOTSU_FRAME_DEFINITIONS": str(defs)}
        if args.harness:
            run([args.harness.resolve(strict=True), "--exact", EXPORT_TEST, "--ignored"], REPO, export_env)
        else:
            run(["cargo", "test", "--locked", "--offline", "-p", "kamotsu", "--lib", EXPORT_TEST,
                 "--", "--exact", "--ignored"], REPO, export_env)
        original = defs.read_text()
        (root / "Checked.lean").write_text((HERE / "FrameChecksum.lean.inc").read_text())
        tools = {name: subprocess.check_output(["lake", "env", "which", name], cwd=FORMAL, text=True).strip()
                 for name in ("lean", "leanchecker")}
        env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(root), str(FORMAL/".lake/build/lib/lean")))}
        compile_defs = [tools["lean"], "-Dlinter.unusedVariables=false", "-o", "MakotoPkg/Defs.olean", "MakotoPkg/Defs.lean"]
        check = [tools["lean"], "-DwarningAsError=true", "-o", "Checked.olean", "Checked.lean"]
        run(compile_defs, root, env)
        run(check, root, env)
        run([tools["leanchecker"], "Checked"], root, env)
        controls = [
            ("checksum", "(Makoto.Seq.get x0_data (x0_end - (1 : Int)))",
             "(Makoto.Seq.get x0_data x0_end)"),
            ("continued", "(MakotoPkg.m_frame.sf_continued x0_previous x0_data",
             "(MakotoPkg.m_frame.sf_continued (0 : Int) x0_data"),
        ]
        for name, old, new in controls:
            # Recompile the complete modified declarations first; reject a
            # control only at the equation tying its step to the read schema.
            defs.write_text(alter_declaration(original, name, old, new))
            run(compile_defs, root, env)
            rejected = subprocess.run(check, cwd=root, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True)
            if (rejected.returncode == 0 or "unsolved goals" not in rejected.stdout
                    or "sf_step" not in rejected.stdout):
                raise SystemExit(f"expected refusal at the modified {name} step:\n{rejected.stdout}")
        digest = hashlib.sha256(original.encode()).hexdigest()
        print(f"Checked checksum on arbitrary byte slices against declarations sha256:{digest}; rejected the changed index and recursive seed.")


if __name__ == "__main__":
    main()
