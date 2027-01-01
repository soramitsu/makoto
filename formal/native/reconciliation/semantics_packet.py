"""Run the Makoto packet checks with local auditors and authenticated ZIP inputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import dispatch_archive as dispatch
from operand_proofs import COUNT_REPORT, JOIN_REPORT, check, digest, read

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PACKETS = HERE / "packets"
MANIFEST = (PACKETS / "manifest.json").read_bytes()
STAGES = json.loads(MANIFEST)

sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

REGRESSION = "bb04cc8f53fc821a9884f9e34422f59a8ee29ef76816bd1affa5ea1db99b7abb"
REVIEW = "30f47dd85c6610b4cfd6b5d74c994f6206a04807710290ed03c67af693c81f3f"
EXEC = "crates/makoto-interp/src/exec.rs"
# The checkout that the source list of a packet describes.
REVISION = "75826d8b"


def frozen(folder,expected):
    hashes = {str(k.relative_to(folder)):digest(read(k,4<<20))
              for k in sorted(folder.rglob("*")) if k.is_file()}
    check(digest(json.dumps(hashes,sort_keys=True).encode())==expected,"changed release input")


def regressions(root):
    r = root/"regression"
    frozen(r,REGRESSION)
    frozen(root/"loop","b81382c0d10f7cdd4ac330d2837cd7f5f50e921b92e0e18b5e51bcafa437e79c")
    native = dispatch.S1.parent/"NativeProof"
    dispatch.run(native/"loop_cut.sh")
    dispatch.run(native/"loop_initialization.sh","--archive",root/"loop/masks")
    check(read(root/"loop/loop.log",1<<20).count(b"Mutation rejected by LoopCut:")==41,
          "loop control count")
    frozen(root/"drop-review",REVIEW)
    old = dict(json.loads(read(r/"previous_sources.json",1<<20)))
    new = dict(json.loads(read(r/"toolchain_sources.json",1<<20)))
    check(len(old)==671 and old.keys()==new.keys() and {k for k in old if old[k]!=new[k]}=={EXEC},
          "unexpected toolchain difference")
    read(root/"core/exec.rs",1<<20,old[EXEC])
    dispatch.recorded(EXEC,new[EXEC])
    inputs = {}
    for row in read(r/"inputs.sha256",1<<20).decode().splitlines():
        h,path = row.split("  ",1)
        name = Path(path)
        check(not name.is_absolute() and ".." not in name.parts and name not in inputs,"source path")
        if "__pycache__" in name.parts and name.suffix==".pyc":
            continue
        inputs[name] = h
        check((ROOT/name).is_file(),f"missing source {name}: check this packet in revision {REVISION}")
        read(ROOT/name,32<<20,h)
    check(len(inputs)==1449,"frozen source count")
    check(read(r/"before.sha256",1024)==read(r/"after.sha256",1024),"changed test compiler")
    # This archived file records the original observer. Check its bytes
    # without depending on an installed Python copy of the old driver.
    read(r/"post_repair.py", 1 << 20, "25f2813f15d62bf12097b869da520b0123bb7fe61412734695a2bd5aec11c1f6")
    post = read(r/"post_repair.log",1<<20).decode()
    check("Matched 9363 " in post and digest(read(root/"tasks/lean.txt",1<<20)) in post,
          "different scheduler log")
    for file,count in (("native_proofs.log",38),("signed_norito.log",2)):
        check(f"test result: ok. {count} passed; 0 failed" in read(r/file,1<<20).decode(),
              "native regression")
    signed = json.loads(read(r/"signed-builds.json",1<<20))
    check([s["obligations"] for s in signed]==[2747,2804] and all(
        not s["assumptions"] and s["build"]==signed[0]["build"] for s in signed),"signed replay")
    def by_id(path):
        obj = json.loads(read(path,2<<20))
        rows = {v["id"]:v for v in obj["obligations"]}
        check(not obj["open"] and not obj["definition_admission_error"] and
              obj["profile"]=="makoto-linear/3" and
              len(rows)==len(obj["obligations"])==obj["replayed"] and
              all(v["replayed"] and v["open_reason"] is None for v in rows.values()),"open goal")
        return rows
    all_rows = {k.stem:by_id(k) for k in (r/"coverage").glob("*.json")}
    norito = all_rows.pop("norito")
    check(len(norito)==2804 and norito==by_id(r/"previous.json") and
          len(all_rows)==7 and sum(map(len,all_rows.values()))==317,"coverage regression")
    print("Checked the interpreter change, 40 native tests, 317 fixture and 2,804 Norito rows.",flush=True)


def native(mode, stage, *inputs):
    return run_checker("reconciliation/packets", [mode, stage], [MANIFEST, *inputs])


def parents(stage):
    return json.loads(native("parents", stage))


def sources(stage, root, parent, previous):
    old, new = (encoded(json.loads(read(folder / "sources.json", 1 << 20)))
                for folder in (previous, root))
    saved = read(root / (parent + "-task-list.md"), 2 << 20)
    print(native("sources", stage, old, new, saved).decode(), flush=True)


def effect_inventory(root, inner, arm):
    import effect_graph, effect_vector, integrated_build
    from operand_proofs import abi, pinned

    # The checker takes original packet bytes. Only the signed parent
    # identities, file paths and order of the family inputs live here.
    inputs = []
    for directory, pin, first, second in [
        (arm/"compiler/execution-formals", abi.REPORT, "signatures", "sites"),
        (inner/"join", JOIN_REPORT, "labels", "sites"),
        (root/"graph", effect_graph.REPORT, "targets", "graphs"),
        (root/"values", effect_graph.VALUE_REPORT, "targets", "indices"),
        (root/"a32", integrated_build.A32["report"], "targets", "calls"),
        (inner/"effects", COUNT_REPORT, "targets", "calls"),
        (root/"mops", integrated_build.MOPS["report"], "targets", "sites"),
        (root/"predicate", effect_vector.STAGES["predicate"]["report"], "targets", "calls"),
        (root/"remaining", effect_vector.STAGES["remaining"]["report"], "targets", "calls"),
        (root/"search", effect_vector.SEARCH["report"], "targets", "labels"),
        (root/"vector", effect_vector.REPORT, "targets", "calls"),
    ]:
        _, data = pinned(directory, pin)
        inputs.extend((data[first+".json"], data[second+".json"]))
    output = run_checker("reconciliation/effect_index", [], inputs)
    totals, rows = output.split(b"\n\n", 1)
    print(totals.decode(), flush=True)
    return rows


def inventory(stage, paths):
    root = paths[stage]
    if stage == "effects":
        return effect_inventory(root, paths["inner"], paths["dispatch"] / "arm64")
    if stage == "integrated":
        return native("inventory", stage, read(paths["effects"] / "targets.csv", 2 << 20))
    if stage == "concrete":
        import concrete_replay
        return native("inventory", stage,
                      read(paths["integrated"] / "targets.csv", 2 << 20, concrete_replay.PRIOR),
                      read(root / "scalar/targets.json", 4 << 20),
                      read(root / "vector/targets.json", 1 << 20),
                      read(root / "replay/inventory.json", 2 << 20),
                      read(root / "replay/independent.txt", 1 << 20),
                      read(root / "supplement/independent.txt", 1 << 20))
    check(stage == "closure", "unexpected inventory")
    import closure_execution
    previous = paths["concrete"]
    execution = root / "execution"
    report = read(execution / "report.json", 1 << 20, closure_execution.REPORT)
    hashes = json.loads(report)["files"]
    logs = [read(execution / name, 8 << 20, hashes[name])
            for name in ("bank.txt", "memory.txt", "verdicts.txt")]
    return native("inventory", stage, read(previous / "targets.csv", 2 << 20),
                  report, *logs,
                  read(previous / "replay/c-memory.txt", 2 << 20),
                  read(previous / "supplement/c-memory.txt", 2 << 20))


def checks(stage, paths, jobs):
    root = paths[stage]
    bindings = {k: str(v) for k, v in paths.items()}
    recipe = (PACKETS / (stage + ".json")).read_bytes()
    phases = json.loads(native("schedule", stage, recipe, encoded(dict(bindings, jobs=jobs))))

    def run_group(group):
        for tool, *args in group:
            if tool == ":coverage":
                check(read(root / "targets.csv", 2 << 20) == inventory(stage, paths),
                      "changed " + stage + " coverage")
            elif tool == ":memo":
                import concrete_replay
                read(root / "z3_problems", 8 << 20, concrete_replay.MEMO)
            elif tool == ":copy":
                shutil.copytree(*args)
            elif tool == ":regressions":
                regressions(root)
            else:
                path = Path(tool)
                local = path.parent in (HERE, dispatch.S1) and path.suffix == ".py"
                launcher = path.parent == dispatch.S1 and path.name in {
                    "cooperative_tasks.sh", "data_prefix.sh", "frame_replay.sh",
                    "raw_semantics.sh", "raw_data.sh", "open_core.sh", "counter_matrices.sh",
                    "counter.sh", "counter_goals.sh", "unified.sh", "aggregate.sh", "combined.sh",
                }
                launcher = launcher or path in (HERE / "integrated_runner.sh", HERE / "concrete_supplement.sh",
                                                HERE / "concrete_replay.sh")
                check(local or launcher, "expected a local audit")
                dispatch.run(path, *args)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for phase in phases:
            list(pool.map(run_group, phase))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--stage", choices=[k for k, v in STAGES.items() if "jobs" in v],
                        default="semantics")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--records", type=Path, help="full recordings for integrated")
    args = parser.parse_args()
    stage = args.stage
    limit = STAGES[stage]["jobs"]
    if not 1 <= args.jobs <= limit:
        parser.error(f"{stage} requires 1 to {limit} jobs")
    if args.records and stage != "integrated":
        parser.error("--records requires --stage integrated")
    root = args.folder.resolve()
    dispatch.verify_files(root)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        paths = {stage: root, "arm": HERE, "s1": dispatch.S1, "work": work}
        if args.records:
            paths["records"] = args.records
        # The final packets also replay all concrete and closure checks.
        stages = [stage]
        if stage == "semantics":
            stages.append("closure")
        if stage in ("closure", "semantics"):
            stages.append("concrete")
        current = stage
        for name, sha in parents(stage):
            destination = work / "parent" if current == "semantics" else work
            paths[name] = dispatch.unpack(paths[current] / (name + ".zip"), sha, destination)
            if current in stages:
                sources(current, paths[current], name, paths[name])
            current = name
        for name in reversed(stages):
            checks(name, paths, args.jobs)
    print(STAGES[stage]["summary"])


if __name__ == "__main__":
    main()
