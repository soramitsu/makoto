"""Profile a Makoto kernel at a fixed 1D launch, including embedded device functions.

The caller supplies the final translation unit and a timing callback. It owns
the launch, compilation and independent output checks, as in autotune.tune().
Only the named entry receives a launch attribute. No global compiler flags.
"""
import re

if __package__:
    from . import autotune as a
else:
    import autotune as a


def variants(source, entry, device, width, grid, *, exact=False, fine=False):
    """Generate ceilings at launch or SIMD-width intervals and an optional fixed size."""
    max_threads, simd = device["max_threads"], device["simd_width"]
    if (any(type(n) is not int or n < 1 for n in (width, grid, simd, max_threads))
            or width > max_threads or width % simd or max_threads > 1024):
        raise ValueError("unsupported device or threadgroup dimensions")
    if not re.fullmatch(r"[A-Za-z_]\w*", entry, re.ASCII):
        raise ValueError("invalid kernel identifier")
    pattern = re.compile(r"^kernel void " + entry + r"\s*\(", re.M)
    matches = list(pattern.finditer(source))
    if len(matches) != 1 or re.search(r"\b(?:max_total_threads|required_threads)_per_threadgroup\b", source):
        raise ValueError("expected one unannotated kernel")
    start = matches[0].start()

    def annotate(attr):
        return source[:start] + "[[" + attr + "]]\n" + source[start:]

    result = {"default": source}
    for n in range(width, max_threads + 1, simd if fine else width):
        result[f"max{n}"] = annotate(f"max_total_threads_per_threadgroup({n})")
    # A partial final threadgroup is legal for a ceiling, never for a fixed size.
    if exact and grid % width == 0:
        result["fixed"] = annotate(f"required_threads_per_threadgroup({width},1,1)")
    return result


def train(source, entry, device, width, grid, build, measure, *,
          exact=False, fine=False, shortlist=None):
    """Compile and time a named entry without changing its launch or other kernels.

    build(name, source) returns (library_path, pipeline_probe). measure(libraries)
    runs an independently checked batch and returns one ordered mapping per
    sweep, from name to (elapsed_ns, output_digest). Adjacent sweeps must use
    reversed orders. This allows a single process to hold all the pipelines.
    The optional shortlist limits compile cost after an exploratory screen.
    """
    sources = variants(source, entry, device, width, grid, exact=exact, fine=fine)
    if shortlist is not None:
        names = list(shortlist)
        if (not names or len(names) != len(set(names)) or "default" in names
                or not set(names) <= sources.keys()):
            raise ValueError("invalid Metal shortlist")
        sources = {name: sources[name] for name in ["default", *names]}
    libraries, binaries, pipes = {}, {}, {}
    for name, text in sources.items():
        lib, pipe = build(name, text)
        if (not device.get("registry_id") or pipe.get("registry_id") != device["registry_id"]
                or type(pipe["max_threads"]) is not int or pipe["max_threads"] < width
                or type(pipe["simd_width"]) is not int or pipe["simd_width"] < 1
                or width % pipe["simd_width"]):
            raise ValueError("changed GPU or incompatible pipeline")
        libraries[name] = lib
        binaries[name] = a.digest(lib)
        pipes[name] = pipe

    times = {name: [] for name in sources}
    orders, checks = [], []
    for sweep in measure(dict(libraries)):
        if (sweep.keys() != sources.keys()
                or (len(orders) % 2 and list(sweep) != orders[-1][::-1])):
            raise ValueError("incomplete or unpaired launch measurements")
        orders.append(list(sweep))
        expected = sweep["default"][1]
        if not isinstance(expected, str) or not expected:
            raise ValueError("missing reference digest")
        checks.append(expected)
        for name, (ns, digest) in sweep.items():
            if digest != expected or type(ns) is not int or ns < 1:
                raise ValueError("different Metal output or invalid timing")
            times[name].append(ns)
    if len(orders) < 4 or len(orders) % 2:
        raise ValueError("need at least two complete order pairs")
    if binaries != {k:a.digest(v) for k,v in libraries.items()}:
        raise ValueError("library changed during training")
    names = list(times)
    winner, medians = a._winner(names, list(times.values()), len(orders))
    report = dict(entry=entry, width=width, grid=grid, device=device, orders=orders,
                  checks=checks, libraries=binaries, pipelines=pipes, times_ns=times,
                  medians_ns=dict(zip(names, medians, strict=True)), winner=winner,
                  sources={name:a.fingerprint(text) for name,text in sources.items()})
    return sources[winner], libraries[winner], report
