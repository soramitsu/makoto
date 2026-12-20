"""Build and independently replay every local NativeProof module in import order."""

import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
from threading import Lock

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
PREFIX = "audit.NativeProof."


def main():
    modules = {p.stem: p for p in sorted(HERE.glob("*.lean"))}
    if not modules:
        raise SystemExit("No NativeProof modules found")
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
    progress = Lock()

    def check(name):
        with progress:
            print(f"Checking {PREFIX}{name}", flush=True)
        subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", output / (name + ".olean"), modules[name]],
            cwd=FORMAL, check=True,
        )
        subprocess.run(["leanchecker", PREFIX + name], cwd=FORMAL, check=True)
        with progress:
            print(f"Replayed {PREFIX}{name}", flush=True)

    # Never release a dependent until both compilation and standalone replay
    # have succeeded. Keep the default serial on memory-constrained hosts.
    order = TopologicalSorter(dependencies)
    order.prepare()
    active = {}
    with ThreadPoolExecutor(max_workers=int(os.environ.get("MAKOTO_AUDIT_JOBS", "1"))) as pool:
        while order.is_active():
            for name in order.get_ready():
                active[pool.submit(check, name)] = name
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                task.result()
                order.done(active.pop(task))
    print(f"Compiled and independently checked {len(modules)} NativeProof modules.", flush=True)


if __name__ == "__main__":
    main()
