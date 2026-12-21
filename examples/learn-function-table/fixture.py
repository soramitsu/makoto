"""Build a graph package that must learn a finite table of terminal states."""
import argparse
import json
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "learn-function-graph"


def create(root):
    # Use the same pooling loop, recurrence and allocation protocol as the
    # duration example. A new directory keeps the original package pristine.
    source = (SOURCE / "src/flow.mkt").read_text()
    old = "if a == 0u8 { true } else { k >= (total as usize) + 257usize }"
    if source.count(old) != 1:
        raise ValueError("expected one duration test in learn-function-graph")
    source = source.replace(old, "((a *% 73u8) % 17u8) == 0u8")
    spec = (SOURCE / "src/flow.spec.mkt").read_text().split("\n", 1)[1]
    for name in ["incoming", "amounts"]:
        spec += f"example {name}([7], [0], [0], 4) admits [];\n"
        spec += f"example {name}([8], [0], [0], 3) admits [8, 8, 8];\n"
    manifest = (SOURCE / "Kamotsu.toml").read_text()
    training = [dict(nodes=[i], edges=[[0, 0]], steps=2) for i in range(256)]
    domain = dict(kind="graph", max_nodes=2, max_edges=1,
                  values=[0, 7, 10, 255], steps=[0, 1, 3, 257])
    root.mkdir()
    (root / "src").mkdir()
    (root / "Kamotsu.toml").write_text(manifest.replace("graphduration", "graphtable"))
    (root / "src/flow.mkt").write_text(source)
    (root / "src/flow.spec.mkt").write_text(spec)
    for name, payload in [("inputs", training), ("domain", domain)]:
        (root / f"{name}.json").write_text(json.dumps(payload) + "\n")
    return training, domain


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new package directory")
    create(parser.parse_args().destination)
