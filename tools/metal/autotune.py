"""Autotune Makoto maps on macOS or use tune() with a complete application."""
import argparse
import hashlib
import json
import math
from pathlib import Path
from random import Random
import shutil
from statistics import median
import subprocess
import tempfile

if __package__:
    from . import model
else:
    import model

HERE = Path(__file__).resolve().parent
XR = ["xcrun", "-sdk", "macosx"]


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fingerprint(value):
    data = json.dumps(value, sort_keys=True, allow_nan=False, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def write_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    content = json.dumps(data, indent=2, allow_nan=False) + "\n"
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, mode="w") as f:
        f.write(content)
    Path(f.name).replace(path)


def generate_pixels(compiler, out):
    """Build the example's reference encoder with the matching Kamotsu."""
    package = HERE.parents[1] / "examples/metal-map/data"
    sibling = Path(shutil.which(compiler) or compiler).resolve().with_name("kamotsu")
    subprocess.run([sibling if sibling.is_file() else "kamotsu",
                    "--package", package, "build"], check=True)
    subprocess.run([package / "target/debug/pixel_data", out], check=True)


def runner(out):
    out.mkdir(exist_ok=True, parents=True)
    exe = out / "metal-runner"
    subprocess.run(["clang++", "-std=c++17", "-O3", "-fobjc-arc", HERE / "runner.mm",
                    "-framework", "Foundation", "-framework", "Metal", "-o", exe], check=True)
    return exe


def probe(exe, library=None, kernel="mk_map"):
    cmd = [exe, "--pipeline", library, kernel] if library else [exe, "--device"]
    return json.loads(subprocess.check_output(cmd))


def emit(compiler, package, item, *, factor=None, unroll=False):
    args = [compiler, "emit-metal", "--release", "--item", item, "--library-json"]
    args += ["--device-function"] if factor is None else ["--items-per-thread", str(factor)]
    if unroll:
        args.append("--unroll")
    data = json.loads(subprocess.check_output([*args, package]))
    if (data["format"] != "makoto-metal-1" or data["item"] != item
            or data["items_per_thread"] != factor or data["unroll"] != unroll):
        raise ValueError("unexpected compiler ABI")
    return data


def compile_library(source, base):
    metal = base.with_suffix(".metal")
    obj = base.with_suffix(".air")
    lib = base.with_suffix(".metallib")
    metal.write_text(source)
    subprocess.run([*XR, "metal", "-c", metal, "-o", obj], check=True)
    subprocess.run([*XR, "metallib", obj, "-o", lib], check=True)
    return lib


def shortlist(ranked, limit):
    """Measure a diverse first pass before spending the rest on launch widths."""
    if not ranked or type(limit) is not int or limit <= 0:
        raise ValueError("no eligible launch or invalid tuning budget")
    first, rest, seen = [], [], set()
    for c in ranked:
        (rest if c["name"] in seen else first).append(c)
        seen.add(c["name"])
    return (first + rest)[:limit]


def _winner(candidates, samples, rounds):
    if len(samples) != len(candidates):
        raise ValueError("incomplete measurements")
    timings = []
    for row in samples:
        if len(row) != rounds or any(type(x) not in (float, int) or
                                     not math.isfinite(x) or x <= 0 for x in row):
            raise ValueError("invalid elapsed time")
        timings.append(median(row))
    best = min(range(len(timings)), key=timings.__getitem__)
    return candidates[best], timings


def tune(device, pipelines, items, identity, measure, cache, *, widths=None,
         rounds=5, budget=6, refresh=False):
    """The callback must validate its complete output before returning nanoseconds.

    Its result is (time_ns, output_fingerprint). The fingerprint must match all
    other schedules for the same round. A cache hit must pass fresh validation.
    identity should cover data including the reference, binaries, and workload.
    """
    if type(rounds) is not int or rounds < 3:
        raise ValueError("use at least three rounds")
    rows = model.rank(device, pipelines, items, widths)
    candidates = shortlist(rows, budget)
    if any(p.get("registry_id") != device.get("registry_id") for p in pipelines.values()):
        raise ValueError("pipeline belongs to another device")
    context = dict(device=device, pipelines=pipelines, items=items, identity=identity,
                   model=digest(model.__file__), tuner=digest(__file__), rounds=rounds,
                   ranking=fingerprint(rows), candidates=candidates)
    key = fingerprint(context)
    path = Path(cache) / (key + ".json")
    rng = Random(4901)
    order = list(range(len(candidates)))
    orders = []
    for r in range(rounds):
        if r % 2 == 0:
            rng.shuffle(order)
        else:
            order.reverse()
        orders.append(order.copy())
    if not refresh and path.is_file():
        record = json.loads(path.read_bytes())
        if record["key"] != key or fingerprint(record["context"]) != key:
            raise ValueError("cache identity mismatch")
        winner, timings = _winner(candidates, record["samples_ns"], rounds)
        if (winner != record["winner"] or timings != record["medians_ns"]
                or rows != record["model_ranking"] or orders != record["orders"]
                or len(record["checks"]) != rounds
                or not all(isinstance(c, str) and c for c in record["checks"])):
            raise ValueError("inconsistent cache record")
        time_ns, check = measure(winner, 0)
        _winner([winner], [[time_ns]], 1)
        if check != record["checks"][0]:
            raise ValueError("cached launch failed revalidation")
        return dict(record, cache_hit=True)
    samples = [[] for _ in candidates]
    checks = []
    for r, order in enumerate(orders):
        expected = None
        for i in order:
            ns, check = measure(candidates[i], r)
            if not isinstance(check, str) or not check or (expected is not None and check != expected):
                raise ValueError("candidate output mismatch")
            expected = check
            samples[i].append(ns)
        checks.append(expected)
    winner, timings = _winner(candidates, samples, rounds)
    record = dict(key=key, context=context, model_ranking=rows, winner=winner,
                  samples_ns=samples, medians_ns=timings, checks=checks, orders=orders)
    write_json(path, record)
    return dict(record, cache_hit=False)


def run_map(compiler, package, item, inputs, reference, out, *, rounds=5,
            reps=7, budget=12, refresh=False):
    """Tune a standalone kernel against an independent binary reference."""
    if reps <= 0:
        raise ValueError("invalid repetitions")
    if isinstance(compiler, str):
        found = shutil.which(compiler)
        if not found:
            raise FileNotFoundError(compiler)
        compiler = Path(found)
    compiler, out = compiler.resolve(strict=True), out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=out) as folder:
        snapshot = Path(folder) / "inputs.bin"
        shutil.copyfile(inputs, snapshot)
        return _run_map(compiler, package, item, snapshot, reference, out, Path(folder),
                        rounds, reps, budget, refresh)


def _run_map(compiler, package, item, inputs, reference, out, work, rounds, reps, budget, refresh):
    compiler_hash = digest(compiler)
    exe = runner(out)
    device = probe(exe)
    pipelines, libs = {}, {}
    input_bytes, expected = inputs.stat().st_size, reference.read_bytes()
    if not expected or len(expected) % 4:
        raise ValueError("provide one reference word per record")
    items = len(expected) // 4
    for factor in (1, 2, 4):
        for unroll in (False, True):
            name = f"map_{factor}_{int(unroll)}"
            m = emit(compiler, package, item, factor=factor, unroll=unroll)
            stride = m["input_words"]
            if input_bytes != items * stride * 4:
                raise ValueError("input and reference lengths disagree with the map ABI")
            if unroll and m["source"] == (work / f"map_{factor}_0.metal").read_text():
                continue
            lib = compile_library(m["source"], work / name)
            libs[name] = lib
            pipelines[name] = dict(probe(exe, lib), ops=m["ops"], input_bytes=stride * 4,
                                   output_bytes=4, items_per_thread=factor,
                                   library=digest(lib), source=digest(lib.with_suffix(".metal")))
    if compiler_hash != digest(compiler):
        raise ValueError("compiler changed during Metal emission")
    identity = dict(compiler=compiler_hash, runner=digest(exe), item=item,
                    inputs=digest(inputs), expected=hashlib.sha256(expected).hexdigest(), reps=reps)

    def measure(row, _round):
        with tempfile.TemporaryDirectory(dir=out) as folder:
            path = Path(folder) / "actual.bin"
            r = json.loads(subprocess.check_output([
                exe, libs[row["name"]], str(row["width"]), str(items), str(reps), inputs,
                path, str(row["items_per_thread"]), str(pipelines[row["name"]]["input_bytes"] // 4)]))
            if (path.read_bytes() != expected or len(r["gpu_ns"]) != reps
                    or r["registry_id"] != device["registry_id"]):
                raise ValueError("Metal device or reference mismatch")
            return median(r["gpu_ns"]), identity["expected"]

    result = tune(device, pipelines, items, identity, measure, out / "cache",
                  rounds=rounds, budget=budget, refresh=refresh)
    selected = result["winner"]["name"]
    # Only publish a validated pair. A previous result remains usable even
    # when compilation or reference checks for a new workload fail.
    for field, suffix in (("library", ".metallib"), ("source", ".metal")):
        path = libs[selected].with_suffix(suffix)
        sha = pipelines[selected][field]
        if digest(path) != sha:
            raise ValueError("artifact changed after validation")
        dest = out / (sha + suffix)
        path.replace(dest)
        result[field] = dest.name
    write_json(out / "result.json", result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--compiler", default=HERE.parents[1] / "target/makoto/bin/makotoc")
    parser.add_argument("--item", required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--reps", type=int, default=7)
    parser.add_argument("--budget", type=int, default=12)
    parser.add_argument("--refresh", action="store_true")
    result = run_map(**vars(parser.parse_args()))
    print(json.dumps({k:result[k] for k in ("library", "winner", "cache_hit")}))


if __name__ == "__main__":
    main()
