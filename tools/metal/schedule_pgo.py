"""Generate and rank private-array value schedules for Makoto's Metal tuner.

The native analyzer is device-specific. Require a complete liveness
summary bound to the exact archived main body and a clean scratch
screen. Use the static target only to prioritize the timing budget.
"""
import re

if __package__:
    from . import residency, paired_extract as pe
else:
    import residency
    import paired_extract as pe


def _one_side(plain, shift, later):
    """Choose one orientation of complementary funnels by SSA operand order."""
    def emit(m):
        n = int(m[3])
        newer = int(m[2].removeprefix("mk_value")) > int(m[4].removeprefix("mk_value"))
        if n == shift and newer != later:
            return m[0]
        return pe.funnel_schedule.lower(m[0],"join",shifts=[n])[0]
    return pe.funnel_schedule._FUNNEL.sub(emit,plain)


def variants(source):
    """Generate value schedules from checked, unannotated Makoto device source."""
    yield "default", source
    try:
        yield "vector", pe.lower(source)
    except pe.value_schedule.Unsupported:
        pass
    for policy, fold in (("left",None), ("right",None), ("reuse","left"), ("reuse","right")):
        try:
            plain = pe.value_schedule.lower(source,carry=policy,fold=fold)
        except pe.value_schedule.Unsupported:
            return
        shifts = sorted({int(m[3]) for m in pe.funnel_schedule._FUNNEL.finditer(plain)})
        if not shifts:
            return
        tag = policy + ("_" + fold if fold else "")
        joined,_ = pe.funnel_schedule.lower(plain,"join",shifts=shifts)
        yield tag, joined
        prologue,count = pe.vector(joined)
        if count:
            yield tag+"_all", prologue
        if fold is None and len(shifts)>1:
            for skip in shifts:
                subset = [n for n in shifts if n!=skip]
                other,_ = pe.funnel_schedule.lower(plain,"join",shifts=subset)
                yield tag+"_skip"+str(skip), other
                for later, side in ((True,"later"),(False,"earlier")):
                    name = f"{tag}_{side}{skip}"
                    partial = _one_side(plain,skip,later)
                    yield name, partial
                    other,count = pe.vector(partial)
                    if count:
                        yield name+"_all", other


def shortlist(records, entry, device, width, *, limit=12, controls=()):
    """Rank distinct scratch-free candidates. Always include the reference."""
    if type(limit) is not int or limit < 1:
        raise ValueError("invalid timing budget")
    controls = tuple(controls)
    if "default" in controls or len(controls) != len(set(controls)):
        raise ValueError("expected unique additional controls")
    names, excluded = residency.screen(records,entry,device,width,controls=controls)
    scores = {}
    for k in names:
        if k == "default" or k in controls:
            continue
        item = records[k]
        live = item.get("live")
        live = live if isinstance(live,dict) else {}
        summary = live.get("native")
        summary = summary if isinstance(summary,dict) else {}
        peak, high = summary.get("peak_halfwords"), summary.get("above_80")
        size = item["analysis"]["instructions"]
        if (not isinstance(item.get("main"),str) or not re.fullmatch("[a-f0-9]{64}",item["main"])
                or live.get("main") != item["main"] or type(summary.get("boundaries")) is not int
                or summary["boundaries"] != size or type(peak) is not int or peak < 1
                or type(high) is not int or not 0 <= high <= size or (peak>80) != (high>0)):
            excluded[k] = "unknown liveness"
            continue
        scores[k] = (peak, size, high)
    ranked = sorted(scores,key=scores.get)
    for k in ranked[limit:]:
        excluded[k] = "timing budget"
    return ["default",*controls,*ranked[:limit]], excluded


def finalist(records, profile, *, controls=()):
    """Diagnostic challenger from the lowest peak, separate from the PGO winner."""
    controls = tuple(controls)
    keys = [k for k in profile["measured"] if k != "default" and k not in controls
            and k not in profile["excluded"]]
    return min(keys, key=lambda k: (records[k]["live"]["native"]["peak_halfwords"],
                                    profile["medians_ns"][k]), default=None)


def regenerate(source, digest):
    """Recover the exact emitted Metal text. Pin the checked input separately."""
    from hashlib import sha256
    for name,text in variants(source):
        if sha256(text.encode()).hexdigest() == digest:
            return name,text
    raise ValueError("schedule does not reproduce profiled source")


def tune(source, entry, device, width, build, measure, *, limit=12):
    """Compile, rank and time alternatives. Return the selected library and profile.

    build(tag, text) returns (path, native_record) including the emitted
    source digest and live summary. measure(libraries) has the same checked
    sweep contract as residency.train. All builds must use the same target,
    workload, launch and entry. The caller verifies complete outputs.
    """
    from copy import deepcopy
    from hashlib import sha256
    paths, records, seen = {}, {}, set()
    target = deepcopy(device)
    for key, text in variants(source):
        digest = sha256(text.encode()).hexdigest()
        if digest in seen:
            continue
        seen.add(digest)
        path, record = build(key,text)
        if record.get("source") != digest or residency.launch.a.digest(path) != record["library"]:
            raise ValueError("compiled program does not match schedule")
        paths[key], records[key] = path, deepcopy(record)
    names, excluded = shortlist(records,entry,target,width,limit=limit)
    subset = {k:records[k] for k in names}
    library, profile = residency.train(subset,paths,entry,target,width,measure)
    winner = profile["winner"]
    profile.update(input_source=records["default"]["source"], source=records[winner]["source"],
                   native_text=records[winner]["text"], screen_excluded=excluded)
    return library, profile


def apply(source, profile, entry, device, width):
    """Recreate the profiled Metal source on a matching target."""
    from hashlib import sha256
    if (profile["device"]!=device or profile["entry"]!=entry or profile["width"]!=width
            or profile["input_source"]!=sha256(source.encode()).hexdigest()):
        raise ValueError("profile is for a different source, device, entry or launch")
    tag,text = regenerate(source,profile["source"])
    if tag!=profile["winner"]:
        raise ValueError("profile does not reproduce the chosen schedule")
    return text
