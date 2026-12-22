"""Read production observations and make structurally decoded Core controls."""
import gzip
import json

import aggregate
import loan_lengths

check, digest = aggregate.check, aggregate.digest
PACKAGES = ("combined", "nested", "canonical/release")


def canonical(x):
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()


def controls(data):
    p = json.loads(data)
    check(canonical(p) == data, "noncanonical Core input")
    out = {}

    def edit(name, value, key, changed):
        old = value[key]
        value[key] = changed
        try:
            out["mutations/" + name + ".json"] = canonical(p)
        finally:
            value[key] = old

    functions = p["fns"]
    put, fan, relay, dispatch, count, step, main = functions[5:]
    loop = next(s["kind"]["While"] for s in count["body"] if "While" in s["kind"])
    edit("entry", p, "entry", 9)
    edit("positive", put, "requires", [])
    edit("source", put["body"][0]["kind"]["BoundsCheck"]["index"]["Const"]["Int"], "value", "1")
    edit("overlap", fan["body"][0]["kind"]["RangeCheck"]["hi"]["Const"]["Int"], "value", "3")
    edit("callee", relay["body"][6]["kind"]["Call"]["callee"], "Fn", 7)
    edit("shared", dispatch["body"][1]["kind"]["BoundsCheck"]["index"]["Const"]["Int"], "value", "1")
    edit("width", count["locals"][3]["ty"], "Int", "U8")
    edit("increment", loop["body"][2]["kind"]["Let"]["rv"]["Binary"]["rhs"]["Const"]["Int"], "value", "2")
    edit("guard", loop["head"][0]["kind"]["Let"]["rv"]["Binary"], "op", "Ge")
    edit("variant", loop, "decreases", [])
    edit("header", loop, "invariants", [])
    edit("argument", loop["body"][0]["kind"]["Call"]["args"][0]["Value"], "Copy", 0)
    edit("exit", count["body"][-1]["kind"]["Return"]["value"], "Copy", 2)
    edit("pre", step, "requires", [])
    edit("promise", step, "ensures", [])
    edit("step", step["body"][1]["kind"]["Let"]["rv"]["Binary"], "op", "Add")
    edit("destination", step["body"][0]["kind"]["Call"]["args"][0]["Mut"], "local", 0)
    edit("main", main, "body", [])
    if len(loop["body"]) > 4:
        block = loop["body"][-1]["kind"]
        if "If" in block:
            edit("branch", block["If"]["cond"], "Copy", 4)
            block = block["If"]["then_block"][0]["kind"]
        choice = block["While"]["body"][1]["kind"]["If"]
        edit("continue", choice["else_block"][0]["kind"]["Continue"], "depth", 0)
        edit("break", choice["then_block"][1]["kind"]["Break"], "depth", 1)
    check(data not in out.values() and len(set(out.values())) == len(out), "redundant control")
    return out


def captures(dispatch, recognized):
    def read(path):
        return json.loads(gzip.decompress((path / "observed.json.gz").read_bytes()))

    traces = {
        "combined": read(dispatch / "rebase") + read(dispatch / "weights"),
        "nested": json.loads(gzip.decompress((dispatch / "nested-observed.json.gz").read_bytes())),
        "canonical/release": read(recognized),
    }
    output, hashes = {}, {}
    for key in PACKAGES:
        root = dispatch / key
        inventory = json.loads((root / "inventory.json").read_bytes())
        files = controls((root / "core.json").read_bytes())
        check(inventory["rules"] == 2, "wrong rule set")
        metadata = []
        for i, (goal, trace) in enumerate(zip(inventory["goals"], traces[key], strict=True)):
            check(goal["statement"] == trace["statement"] and goal["id"] == trace["id"] and
                  goal["digest"] == trace["digest"], "ordered production goal differs")
            files[f"{i}.txt"] = goal["statement"].encode()
            branches = [[[str(loan_lengths.obs.mixed.dag.integer(x)) for x in r] for r in matrix]
                        for matrix in trace["branches"]]
            widths = {len(row)-1 for branch in branches for row in branch}
            check(len(widths) == 1 and min(widths) >= 0, "ragged matrix")
            metadata.append([goal["id"], goal["class"], trace["selector"], min(widths), branches])
        files["rows.json"] = canonical(metadata)
        hashes[key] = dict(core=digest((root / "core.json").read_bytes()),
                           ofuda=digest((root / "arith.ofuda").read_bytes()),
                           definitions=digest((root / "definitions.txt").read_bytes()),
                           inventory=digest((root / "inventory.json").read_bytes()),
                           traces=digest(canonical(traces[key])),
                           generated={k: digest(v) for k, v in files.items()})
        output[root.name] = files
    return output, hashes


def write(directory, output):
    for name, contents in output.items():
        for key, data in contents.items():
            path = directory / name / key
            path.parent.mkdir(exist_ok=True, parents=True)
            with path.open("xb") as stream:
                stream.write(data)
