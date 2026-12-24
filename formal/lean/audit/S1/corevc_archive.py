"""Cold Lean replay for the four direct tables or both prepared field receipts."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import corevc_inventory as inventory
import corevc_native as base
import corevc_native_short as short

# These digests cover every archived Lean file before any of it is used.
# check_results.py separately regenerates the inputs from the release bytes.
PINS = {
    "minimum": "d3e25b5147ece2e19837eca69f564578def10182804212bbcf9fb807981026e2",
    "distance": "007263963cd60bdfcbd4a80ecbf5221a7c5d346c19342a3b8505348e9b3bd799",
    "loop": "f9afafed20ffc711b77c74430b29068fe70a8d7797de1d1c44ca8c1dcf0fa3b0",
    "rec": "9d1bd9c1adb468ef3e095dd90383de99641728439f47b66a12d2fbb389d0b868",
}
GENERATED = re.compile(r"CoreVCNative(?:Goal[0-9]+|Inputs[0-9]+|Observed|Kernel|Example)")
FIELD = {"copy": "e96d1c34817b79639b0a0d3d2fea99e6987ddcade1628bcb7e1807e63114b82c"}
COMMON = "shared"


def inputs(folder, expected):
    digest = sha256()
    sources = {}
    for file in sorted(folder.glob("*.lean")):
        if not file.is_file() or file.is_symlink() or file.stat().st_size > 2 << 20:
            raise ValueError(f"invalid input {file.name}")
        raw = file.read_bytes()
        digest.update(file.name.encode() + b"\0" + sha256(raw).digest())
        sources[file.stem] = raw
    if digest.hexdigest() != expected:
        raise ValueError(f"changed archived source list for {folder.name}")
    return sources


def plan(bundle, root, copy=False):
    # Dedupe only modules whose entire import closure is independent of
    # the table. Never put two generated versions on one import path.
    graph = TopologicalSorter()
    files = {}
    for table, pin in (FIELD if copy else PINS).items():
        folder = root / "inputs" / table
        folder.mkdir(parents=True)
        data = inputs(bundle / "native/audit" if copy else bundle / "s1" / table, pin)
        for name, raw in data.items():
            if copy or GENERATED.fullmatch(name):
                (folder / (name + ".lean")).write_bytes(raw)
            elif (base.HERE / (name + ".lean")).read_bytes() != raw:
                raise ValueError("changed proof module " + name)
        roots = ["Field0", "Field1"] if copy else ["CoreVCNativeExample", "CoreVCNativeOrdered"]
        if table in ("minimum", "distance"):
            roots.append("CoreVCNativeInventoryExample")
        if not copy and table != "minimum":
            roots.append("CoreVCNativeShortControls")
        if table == "distance":
            (folder / "CoreVCNativeDistance.lean").write_text(inventory.distance_proof())
            roots.append("CoreVCNativeDistance")
        keys = {}
        for name, rel in base.modules(folder, roots):
            raw = (folder / rel).read_bytes()
            imports = [word for line in raw.decode().splitlines() if line.startswith("import ")
                       for word in line.split()[1:] if word.split(".")[0] not in ("Init", "Std", "Lean")]
            deps = [keys[m] for m in imports]
            scoped = (copy and name in data) or GENERATED.fullmatch(name) or any(k[0] != COMMON for k in deps)
            key = (table if scoped else COMMON, name)
            dest = root / key[0] / rel
            if key in files:
                if files[key].read_bytes() != raw:
                    raise ValueError("different common source " + name)
            else:
                dest.parent.mkdir(exist_ok=True, parents=True)
                dest.write_bytes(raw)
                files[key] = dest
                graph.add(key, *deps)
            keys[name] = key
        if data.keys() - keys.keys():
            raise ValueError("unreachable archived module")
    graph.prepare()
    return graph, files


def replay(root, key):
    group, name = key
    folder = root / group
    path = str(folder)
    if group != COMMON:
        path += os.pathsep + str(root / COMMON)
    env = dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1")
    rel = name.replace(".", "/")
    print("Checking", group, name, flush=True)
    lean = ["lean", "-j1", "-s131072", "-M6500", "-DwarningAsError=true"]
    commands = [([*lean, "-o", rel + ".olean", rel + ".lean"], None), (["leanchecker", name], None)]
    if name == "CoreVCNativeShortControls":
        commands.append(([*lean, "--stdin"], short.SHORT_AUDIT))
    lines = []
    for cmd, source in commands:
        p = subprocess.run(cmd, input=source, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           cwd=folder, env=env)
        if p.returncode:
            raise ValueError(f"failed {group} {name}\n{p.stdout[-2000:]}")
        lines.extend(p.stdout.splitlines())
    return lines


def check(root, bundle, jobs, copy=False):
    graph, files = plan(bundle, root, copy)
    reports, running = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for key in graph.get_ready():
                running[pool.submit(replay, root, key)] = key
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                key = running.pop(future)
                reports["/".join(key)] = future.result()
                graph.done(key)
    sources = {"/".join(key): sha256(path.read_bytes()).hexdigest() for key, path in files.items()}
    if sources.keys() != reports.keys():
        raise ValueError("incomplete replay")
    return dict(sources=sources, reports=reports)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True)
    p.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    p.add_argument("--copy", action="store_true", help="check the two prepared field receipts separately")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    version = (base.core_vc.check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    with TemporaryDirectory(prefix="cold-corevc-") as tmp:
        info = check(Path(tmp).resolve(), args.bundle.resolve(strict=True), args.jobs, args.copy)
    scope = "both Copy field receipts" if args.copy else "four direct receipt tables"
    print("Checked", len(info["reports"]), "modules from source for", scope + ".")
    if args.report:
        with args.report.open("x") as f:
            json.dump(info, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
