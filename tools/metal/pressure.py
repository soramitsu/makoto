"""Tune the compiler's threadgroup ceiling independently of the dispatch width.

Reuse launch.train's checked, order-balanced timings. Only profile one actual
pipeline for each distinct device code at the requested launch. Never copy
measurements or a winning tag to an unmeasured pipeline.
"""
from pathlib import Path
import re
import tempfile

if __package__:
    from . import launch, native
else:
    import launch
    import native


def _choose(profile):
    """Retain the original contract unless a faster median wins 3/4 of order pairs."""
    times = profile["times_ns"]
    baseline = times["default"]
    wins = {}
    for name, row in times.items():
        wins[name] = sum(row[i] + row[i+1] < baseline[i] + baseline[i+1]
                         for i in range(0, len(baseline), 2))
    eligible = ["default"] + [k for k in wins if 4 * wins[k] >= 3 * (len(baseline)//2)]
    return min(eligible, key=profile["medians_ns"].get), wins


def train(source, entry, device, width, grid, build, measure, *,
          fine=False, exact=False, inspect=None):
    """Generate, inspect and measure variants of a single unannotated kernel.

    Same interface as launch.train. By default, create temporary binary archives
    on macOS. An inspector can instead return native.inspect records for these
    exact builds on the same system. Use launch.train on unsupported targets.
    """
    sources = launch.variants(source, entry, device, width, grid, exact=exact, fine=fine)
    builds, code, groups = {}, {}, {}
    arch = None
    with tempfile.TemporaryDirectory() as tmp:
        if inspect is None:
            exe = native.runner(Path(tmp))
            def inspect(lib, entry, pipe):
                return native.inspect(exe, lib, entry, pipe)

        for name, text in sources.items():
            lib, pipe = build(name, text)
            if (not device.get("registry_id") or pipe.get("registry_id") != device["registry_id"]
                    or type(pipe["max_threads"]) is not int or pipe["max_threads"] < width
                    or type(pipe["simd_width"]) is not int or pipe["simd_width"] < 1
                    or width % pipe["simd_width"] or type(pipe["threadgroup_bytes"]) is not int
                    or pipe["threadgroup_bytes"] < 0):
                raise ValueError("incompatible Metal pipeline")
            info = inspect(lib, entry, pipe)
            if arch is None:
                arch = info["arch"]
            if (not isinstance(arch, str) or not arch or info["arch"] != arch or info["entry"] != entry
                    or info["library"] != launch.a.digest(lib)
                    or type(info["text_bytes"]) is not int or type(info["main_offset"]) is not int
                    or not 0 <= info["main_offset"] < info["text_bytes"]
                    or not isinstance(info["text"], str)
                    or not re.fullmatch("[a-f0-9]{64}", info["text"])
                    or any(info["pipeline"][k] != pipe[k] for k in
                           ("registry_id", "simd_width", "max_threads", "threadgroup_bytes"))):
                raise ValueError("native record does not match this pipeline")
            # A ceiling isn't a dispatch size. Compare full executable text,
            # including the prologue, for one device and one actual launch.
            key = (info["text"], info["main_offset"], pipe["simd_width"], pipe["threadgroup_bytes"])
            groups.setdefault(key, []).append(name)
            code[name] = dict(text=info["text"], main_offset=info["main_offset"],
                              library=info["library"], pipeline=dict(pipe))
            builds[name] = lib, dict(pipe)

    shortlist = [members[0] for members in groups.values() if "default" not in members]
    if not shortlist:
        # Even a single code class gets a paired control when metadata differs.
        shortlist = [f"max{width}"]

    def reuse(name, text):
        lib, pipe = builds[name]
        if text != sources[name] or launch.a.digest(lib) != code[name]["library"]:
            raise ValueError("changed Metal input before timing")
        return lib, pipe

    _, _, report = launch.train(source, entry, device, width, grid, reuse, measure,
                                exact=exact, fine=fine, shortlist=shortlist)
    winner, wins = _choose(report)
    report.update(native_arch=arch, native_code=code, groups=list(groups.values()),
                  pair_wins=wins, fastest_median=report["winner"], winner=winner)
    return sources[winner], builds[winner][0], report
