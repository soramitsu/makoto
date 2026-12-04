"""Build and independently replay every local NativeProof module in import order."""

import re
import subprocess
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
PREFIX = "audit.NativeProof."


def main():
    modules = {p.stem: p for p in sorted(HERE.glob("*.lean"))}
    dependencies = {}
    for name, source in modules.items():
        local = set()
        for imports in re.findall(r"^import\s+([^\n]+)", source.read_text(), re.MULTILINE):
            for dep in imports.split():
                if dep.startswith(PREFIX):
                    local.add(dep.removeprefix(PREFIX))
        missing = local - modules.keys()
        if missing:
            raise ValueError(f"{name} imports missing modules: {sorted(missing)}")
        dependencies[name] = sorted(local)

    output = FORMAL / ".lake/build/lib/lean/audit/NativeProof"
    output.mkdir(parents=True, exist_ok=True)
    for name in TopologicalSorter(dependencies).static_order():
        print(f"Checking {PREFIX}{name}", flush=True)
        subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", output / (name + ".olean"), modules[name]],
            cwd=FORMAL, check=True,
        )
        subprocess.run(["leanchecker", PREFIX + name], cwd=FORMAL, check=True)
    print(f"Compiled and independently checked {len(modules)} NativeProof modules.", flush=True)


if __name__ == "__main__":
    main()
