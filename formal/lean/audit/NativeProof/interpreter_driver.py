"""Build a local Rust probe against the locked Core, validator and interpreter."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]


def compile_probe(work, source, exe):
    cmd = ["cargo","build","--locked","--offline","--message-format=json",
           "-p","makoto-interp","-p","makoto-validate","--target-dir",work/"target"]
    report = subprocess.check_output(cmd, cwd=ROOT)
    libs = {m["target"]["name"]:Path(f) for m in map(json.loads, report.splitlines())
            if m["reason"] == "compiler-artifact" for f in m["filenames"] if f.endswith(".rlib")}
    command = ["rustc", "--edition=2021", "-Dwarnings", source, "-o", exe,
               "-L", f"dependency={libs['makoto_core'].parent}"]
    for name in ["makoto_validate", "makoto_core", "makoto_interp", "serde_json"]:
        command.extend(["--extern", f"{name}={libs[name]}"])
    subprocess.run(command, cwd=ROOT, check=True)


if __name__ == "__main__":
    compile_probe(*map(Path,sys.argv[1:]))
