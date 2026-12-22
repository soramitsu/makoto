"""Opt-in joint tuning of a Makoto lowering and a fixed Metal launch limit.

The caller supplies checked, ABI-compatible single-entry variants and a
decoder for the target. No register count or occupancy is inferred from
the Metal attribute. A missing decode is never evidence of zero spills.
"""
from copy import deepcopy
import re

if __package__:
    from . import launch, pressure, stagger, word_pairs, exact_grid
else:
    import launch
    import pressure
    import stagger
    import word_pairs
    import exact_grid


def variants(source, entry, device, width, grid, *, chunks=(), carries=(), exact=False):
    """Lower one checked Metal unit at the requested ceiling.

    exact=True is valid only for a caller guaranteeing dispatchThreads
    with the given grid and a zero base. No grid specialization by default.
    """
    text = launch.variants(source,entry,device,width,grid)[f"max{width}"]
    if exact:
        text = exact_grid.specialize(text,entry,grid)
    result = {"plain":text}
    carries = tuple(carries)
    for n in chunks:
        other = stagger.lower(text,n)
        if other != text:
            result[f"chunk{n}"] = other
    for label, value in list(result.items()):
        for policy in carries:
            other, count = word_pairs.lower(value,policy)
            if count:
                result[f"{label}_{policy}"] = other
    return result


def screen(records, entry, device, width, *, controls=()):
    """Group compatible native programs. Return timed names and exclusion reasons.

    records are native.inspect results with analysis of the full body. Use
    only for programs without explicit local storage. Extra controls are
    timed even when excluded and can never win with an unverified body.
    """
    controls = tuple(controls)
    if (not records or next(iter(records))!="default" or not set(controls)<=records.keys()
            or type(width) is not int or not 1 <= width <= device["max_threads"]):
        raise ValueError("invalid launch or missing reference")
    groups, rejected = {}, {}
    arch = records["default"]["arch"]
    for key, item in records.items():
        pipe, data = item["pipeline"], item.get("analysis",{})
        if (not isinstance(arch,str) or not arch or item["arch"]!=arch or item["entry"]!=entry
                or not device.get("registry_id") or pipe["registry_id"]!=device["registry_id"]
                or type(pipe["simd_width"]) is not int or pipe["simd_width"]<=0
                or width % pipe["simd_width"] or type(pipe["max_threads"]) is not int
                or width>pipe["max_threads"] or type(item["main_offset"]) is not int
                or type(pipe["threadgroup_bytes"]) is not int or pipe["threadgroup_bytes"]<0
                or type(item["text_bytes"]) is not int or not 0<=item["main_offset"]<item["text_bytes"]
                or not all(isinstance(item.get(k),str) and re.fullmatch("[a-f0-9]{64}",item[k])
                           for k in ("text","library"))):
            raise ValueError("incompatible native program")
        ops = data.get("ops",{}) if isinstance(data,dict) else {}
        if (not isinstance(ops,dict) or ops.get("stop")!=1 or "unsupported" in data
                or type(data.get("instructions")) is not int
                or not isinstance(data.get("traffic_bytes"),dict)
                or any(not isinstance(k,str) or type(n) is not int or n<0 for k,n in ops.items())
                or sum(ops.values())!=data.get("instructions")
                or not isinstance(data.get("sites"),list)):
            rejected[key]="unknown"
        elif (data["sites"] or data.get("traffic_bytes") or pipe["threadgroup_bytes"]
              or any(n and k.startswith(("threadgroup_","stack_")) for k,n in ops.items())):
            rejected[key]="local memory"
        else:
            signature = (item["text"], item["main_offset"], pipe["simd_width"])
            if signature in groups:
                rejected[key]="same code as "+groups[signature]
            else:
                groups[signature]=key
    if "default" in rejected:
        raise ValueError("need a verified reference without scratch")
    measured = list(dict.fromkeys([*groups.values(),*controls]))
    return measured, rejected


def select(records, sweeps, entry, device, width, *, controls=()):
    """Validate the measured implementation and select only a repeatable speedup."""
    names, excluded = screen(records,entry,device,width,controls=controls)
    times = {k:[] for k in names}
    checks, orders = [], []
    for sweep in sweeps:
        if (sweep.keys()!=times.keys()
                or (len(orders)%2 and list(sweep)!=orders[-1][::-1])):
            raise ValueError("unpaired or incomplete sweeps")
        expected = sweep["default"][1]
        if not isinstance(expected,str) or not expected:
            raise ValueError("no output check")
        for k,(ns,check) in sweep.items():
            if type(ns) is not int or ns<=0 or check!=expected:
                raise ValueError("bad timing or output")
            times[k].append(ns)
        orders.append(list(sweep))
        checks.append(expected)
    if len(orders)<4 or len(orders)%2:
        raise ValueError("need two complete pairs")
    _, medians = launch.a._winner(names,list(times.values()),len(orders))
    eligible = {k:row for k,row in times.items() if k not in excluded}
    by_name = dict(zip(names,medians,strict=True))
    winner, wins = pressure._choose(dict(times_ns=eligible,medians_ns=by_name))
    capped = [k for k in eligible if k!="default" and records[k]["pipeline"]["max_threads"]==width]
    return dict(winner=winner, best_capped=min(capped,key=by_name.get,default=None),
                entry=entry,device=device,width=width,measured=names,excluded=excluded,
                checks=checks,orders=orders,times_ns=times,medians_ns=by_name,
                pair_wins=wins,library=records[winner]["library"])


def train(records, libraries, entry, device, width, measure, *, controls=()):
    """Time the screened builds with the launch.train callback and pin the winner."""
    records,device,controls = deepcopy(records),deepcopy(device),tuple(controls)
    names,_ = screen(records,entry,device,width,controls=controls)
    paths = {k:libraries[k] for k in names}
    def verify():
        if any(launch.a.digest(v)!=records[k]["library"] for k,v in paths.items()):
            raise ValueError("changed measured library")
    verify()
    report = select(records,measure(dict(paths)),entry,device,width,controls=controls)
    verify()
    return paths[report["winner"]], report
