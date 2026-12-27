"""Stage the lifts from existing Python extractors for the shared Lean runner."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check_mutations(source, extract, source_name, modules, cases):
    cases = list(cases)
    with tempfile.TemporaryDirectory(prefix="makoto-mutation-inputs-") as where:
        directory = Path(where)
        (directory / "0.lean").write_text(extract(source))
        for i, (old, new, broken) in enumerate(cases, 1):
            if source.count(old) != 1:
                raise ValueError(f"missing unique production mutation site: {old}")
            (directory / f"{i}.lean").write_text(extract(source.replace(old, new)))
            (directory / f"{i}.broken").write_text(broken)
        checked = subprocess.run(
            ["bash", HERE / "run_mutations.sh", directory, source_name, "-", *modules],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if checked.returncode:
            raise ValueError(checked.stdout)
    for old, new, broken in cases:
        print(f"Mutation rejected by {broken}: {old} -> {new}")
