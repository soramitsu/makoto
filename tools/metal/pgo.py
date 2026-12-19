"""Generate, train, then recompile Makoto Metal on a representative workload."""
import argparse
import hashlib
import json
from pathlib import Path
from random import Random
import re
import shutil
from statistics import median
import subprocess
import tempfile

if __package__:
    from . import air, autotune as a
else:
    import air
    import autotune as a


def emit(compiler, package, item, *, device=False, profile=None, record_sink=None, schedule_arithmetic=False, mixed_rotations=False):
    args = [compiler, "emit-metal", "--release", "--item", item, "--library-json"]
    if schedule_arithmetic and mixed_rotations:
        raise ValueError("choose one Metal profiling mode")
    if schedule_arithmetic:
        args.append("--schedule-arithmetic")
    if mixed_rotations:
        args.append("--mixed-rotations")
    if device:
        args.append("--device-function")
    if record_sink is not None:
        args.extend(["--record-sink", record_sink])
    args.extend(["--profile-use", profile] if profile is not None else ["--profile-generate"])
    result = json.loads(subprocess.check_output([*args, package]))
    fmt = "makoto-metal-1" if profile is not None else "makoto-metal-variants-1"
    if result["format"] != fmt or result["item"] != item:
        raise ValueError("unexpected compiler response")
    return result


def tag(variant):
    return (variant["policy"] + ("_flat" if variant["flat"] else "_loop")
            + ("_hint" if variant["unroll"] else "")
            + (f"_x{variant['items_per_thread']}" if variant["items_per_thread"] else ""))


def record(variant, width, library, pipeline, stats, ns, checks):
    if (not 0 < width <= pipeline["max_threads"] or width % pipeline["simd_width"]
            or stats["instructions"] < 1 or any(type(t) is not int or t < 1 for t in ns)):
        raise ValueError("invalid launch, AIR or timing")
    return dict(id=variant["id"], name=tag(variant), width=width, library=a.digest(library),
                pipeline=pipeline, air=stats, ns=ns, checks=checks)


def feedback(bundle, device, identity, records, checks):
    """Accept only complete, reference-matched samples on this GPU."""
    if not 1 <= len(records) <= 512 or not 3 <= len(checks) <= 256:
        raise ValueError("need 1 to 512 records with 3 to 256 measurements")
    valid = {v["id"] for v in bundle["variants"]}
    seen = set()
    for r in records:
        key = (r["id"], r["width"])
        pipe = r["pipeline"]
        if (key in seen or key[0] not in valid or pipe["registry_id"] != device["registry_id"]
                or type(key[1]) is not int or not 0 < key[1] <= pipe["max_threads"]
                or pipe["simd_width"] <= 0 or key[1] % pipe["simd_width"]
                or r["checks"] != checks or len(r["ns"]) != len(checks)
                or any(type(t) is not int or t <= 0 for t in r["ns"])):
            raise ValueError("mismatched reference, GPU or profile samples")
        seen.add(key)
    if bundle["variants"][0]["id"] not in {k[0] for k in seen}:
        raise ValueError("missing baseline")
    meta = {k:bundle[k] for k in ("core", "item", "device_function", "set")}
    return dict(**meta, format="makoto-metal-pgo-1", device=device, workload=a.fingerprint(identity),
                identity=identity, records=records, checks=checks)


def apply(compiler, package, bundle, profile, device, identity, *, record_sink=None, schedule_arithmetic=False, mixed_rotations=False):
    """The compiler replays proofs, regenerates variants and selects on timing."""
    data = json.loads(Path(profile).read_bytes())
    if (data["device"] != device or data["workload"] != a.fingerprint(identity)
            or data["identity"] != identity or data["set"] != bundle["set"]):
        raise ValueError("profile belongs to another workload, target or compiler")
    chosen = emit(compiler, package, bundle["item"], device=bundle["device_function"],
                  profile=profile, record_sink=record_sink, schedule_arithmetic=schedule_arithmetic, mixed_rotations=mixed_rotations)
    best = min(range(len(data["records"])), key=lambda i:median(data["records"][i]["ns"]))
    rec = data["records"][best]
    expected = next(v for v in bundle["variants"] if v["id"] == rec["id"])
    if (chosen["profile"]["record"] != best or chosen["profile"]["width"] != rec["width"]
            or chosen["profile"]["library"] != rec["library"]
            or any(chosen[k] != v for k,v in expected.items())):
        raise ValueError("recompilation differs from training")
    return chosen


def _cached_map(out, bundle, target, identity):
    name = json.loads((out/"result.json").read_bytes())["profile"]
    if not isinstance(name, str) or not re.fullmatch(r"[0-9a-f]{64}\.profile\.json", name):
        raise ValueError("invalid profile name")
    profile = out/name
    data = json.loads(profile.read_bytes())
    if a.fingerprint(data)+".profile.json" != name:
        raise ValueError("changed profile content")
    if (len(data["records"]) > identity["budget"]
            or any(r["width"] not in identity["widths"] for r in data["records"])):
        raise ValueError("inconsistent launch choices")
    expected = feedback(bundle, target, identity, data["records"], [identity["reference"]]*identity["rounds"])
    if any(data[k] != v for k, v in expected.items()):
        raise ValueError("profile belongs to another workload, target or compiler")
    return profile


def distinct_maps(candidates, libs, pipes):
    unique, seen = {}, set()
    for name, pipe in pipes.items():
        module = candidates[name]
        key = (a.digest(libs[name]), module["items_per_thread"], module["input_words"])
        if key not in seen:
            unique[name] = pipe
            seen.add(key)
    return unique


def train_map(compiler, package, item, inputs, reference, out, *, rounds=6, reps=5,
              widths=(128, 256), budget=12, reuse=False, schedule_arithmetic=False, mixed_rotations=False):
    widths = tuple(widths)
    if (any(type(n) is not int for n in (rounds, reps, budget, *widths))
            or not widths or not 3 <= rounds <= 256 or reps < 1 or not 1 <= budget <= 512):
        raise ValueError("invalid training dimensions")
    compiler = Path(shutil.which(str(compiler)) or compiler).resolve(strict=True)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    runner = a.runner(out)
    target = a.probe(runner)
    bundle = emit(compiler, package, item, schedule_arithmetic=schedule_arithmetic, mixed_rotations=mixed_rotations)
    expected = reference.read_bytes()
    items, tail = divmod(len(expected), 4)
    if tail or not items:
        raise ValueError("reference must contain one uint32 per item")
    ref = hashlib.sha256(expected).hexdigest()
    with tempfile.TemporaryDirectory(dir=out) as directory:
        work = Path(directory)
        src = work/"inputs.bin"
        shutil.copyfile(inputs, src)
        stride = bundle["variants"][0]["input_words"]
        if src.stat().st_size != items * stride * 4:
            raise ValueError("unexpected input length")
        identity = dict(compiler=a.digest(compiler), runner=a.digest(runner), driver=a.digest(__file__),
                        tuner=a.digest(a.__file__), model=a.digest(a.model.__file__), inspector=a.digest(air.__file__),
                        inputs=a.digest(src), reference=ref, rounds=rounds, reps=reps,
                        widths=list(widths), budget=budget)
        if schedule_arithmetic:
            identity["schedule_arithmetic"] = True
        if mixed_rotations:
            identity["mixed_rotations"] = True
        candidates = {tag(v):v for v in bundle["variants"]}

        def run(lib, width, v):
            actual = work/"actual.bin"
            result = json.loads(subprocess.check_output([runner, lib, str(width), str(items), str(reps),
                src, actual, str(v["items_per_thread"]), str(stride)]))
            if (result["registry_id"] != target["registry_id"] or len(result["gpu_ns"]) != reps
                    or actual.read_bytes() != expected):
                raise ValueError("Metal device or independent reference mismatch")
            return round(median(result["gpu_ns"]))

        if reuse:
            profile = _cached_map(out, bundle, target, identity)
        else:
            pipes, libs, stats = {}, {}, {}
            for name,v in candidates.items():
                lib = a.compile_library(v["source"], work/name)
                libs[name] = lib
                stats[name] = air.inspect(lib.with_suffix(".air"), "mk_map")
                pipes[name] = dict(a.probe(runner, lib), input_bytes=stride*4, output_bytes=4,
                                   items_per_thread=v["items_per_thread"], ops=stats[name]["instructions"])
            if mixed_rotations:
                # Different AIR source spellings can link to the very same
                # executable. Keep the first (baseline first) for each ABI.
                pipes = distinct_maps(candidates, libs, pipes)
            ranked = a.model.rank(target, pipes, items, widths)
            baseline = next(iter(candidates))
            first = next((r for r in ranked if r["name"] == baseline), None)
            if first is None:
                raise ValueError("no supported baseline width")
            rows = a.shortlist([first, *(r for r in ranked if r != first)], budget)
            samples = [[] for _ in rows]
            order, rng, orders = list(range(len(rows))), Random(4601), []
            for r in range(rounds):
                if r % 2:
                    order.reverse()
                else:
                    rng.shuffle(order)
                orders.append(order.copy())
                for i in order:
                    row = rows[i]
                    name = row["name"]
                    samples[i].append(run(libs[name], row["width"], candidates[name]))
            checks = [ref]*rounds
            records = []
            for row,ns in zip(rows, samples, strict=True):
                name = row["name"]
                records.append(record(candidates[name], row["width"], libs[name], pipes[name],
                                      stats[name], ns, checks))
            data = feedback(bundle, target, identity, records, checks)
            data["orders"] = orders
            profile = out/(a.fingerprint(data)+".profile.json")
            a.write_json(profile, data)
        chosen = apply(compiler, package, bundle, profile, target, identity,
                       schedule_arithmetic=schedule_arithmetic, mixed_rotations=mixed_rotations)
        lib = a.compile_library(chosen["source"], work/"selected")
        if a.digest(lib) != chosen["profile"]["library"]:
            raise ValueError("recompiled library changed")
        width = chosen["profile"]["width"]
        pipe = a.probe(runner, lib)
        if (pipe["registry_id"] != target["registry_id"] or pipe["max_threads"] < width
                or width % pipe["simd_width"]):
            raise ValueError("selected width is no longer supported")
        run(lib, width, chosen)
        result = dict(profile=profile.name, name=tag(chosen), items_per_thread=chosen["items_per_thread"],
                      width=width, median_ns=chosen["profile"]["median_ns"], reused=reuse)
        for key,suffix in (("source",".metal"),("library",".metallib")):
            f = lib.with_suffix(suffix)
            dest = out/(a.digest(f)+suffix)
            f.replace(dest)
            result[key] = dest.name
        a.write_json(out/"result.json", result)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--item", required=True)
    for opt in ["inputs","reference","out"]:
        parser.add_argument("--"+opt, required=True, type=Path)
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--budget", type=int, default=12)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--schedule-arithmetic", action="store_true")
    modes.add_argument("--mixed-rotations", action="store_true")
    parser.add_argument("--reuse", action="store_true")
    print(json.dumps(train_map(**vars(parser.parse_args()))))


if __name__ == "__main__":
    main()
