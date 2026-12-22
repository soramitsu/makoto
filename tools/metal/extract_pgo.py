"""Opt-in extract pressure tuning for Makoto's generated little-endian Metal."""
from copy import deepcopy
from hashlib import sha256

if __package__:
    from . import schedule_pgo, exact_grid, high_word, extract_mix
else:
    import schedule_pgo
    import exact_grid
    import high_word
    import extract_mix

residency = schedule_pgo.residency


def _digest(text):
    return sha256(text.encode()).hexdigest()


def variants(source, entry, device, width, grid, plans, *, exact_dispatch=False):
    """Emit named plans. An exact plan requires an explicit zero-base dispatch guarantee.

    Each plan keys a schedule_pgo schedule, optional exact dispatch, high_word
    vector/scalar lowering, a list of independent (shift,policy,period,phase)
    changes and an optional launch ceiling. Require the selected transforms to
    match. Never silently use an unmodified program for a missing pattern.
    """
    if type(exact_dispatch) is not bool or not plans:
        raise ValueError("expected named plans and a boolean dispatch guarantee")
    by_tag = {}
    for key, spec in plans.items():
        if (not isinstance(spec,dict) or spec.keys()-{"schedule","exact","vector","edits","ceiling"}
                or not isinstance(spec.get("schedule"),str) or type(spec.get("exact",False)) is not bool):
            raise ValueError("invalid extract plan")
        by_tag.setdefault(spec["schedule"],[]).append((key,spec))
    for tag, text in schedule_pgo.variants(source):
        for name, spec in by_tag.pop(tag,()):
            unit = text
            if spec.get("exact"):
                if not exact_dispatch:
                    raise ValueError("exact dispatch must be guaranteed by caller")
                unit = exact_grid.specialize(unit,entry,grid)
            if "vector" in spec:
                unit, n = high_word.lower(unit,vector=spec["vector"])
                if not n:
                    raise ValueError("missing shifted input")
            if spec.get("edits"):
                unit,_ = extract_mix.lower(unit,spec["edits"])
            options = residency.launch.variants(unit,entry,device,width,grid,fine=True)
            limit = spec.get("ceiling","default")
            if limit not in options:
                raise ValueError("incompatible launch ceiling")
            yield name,options[limit]
        if not by_tag:
            return
    raise ValueError("missing value schedule")


def _score(row, register_words):
    high = row["analysis"].get("highest_general_register")
    if type(high) is not int or high < 0:
        raise ValueError("missing general register extent")
    data = row["live"]["native"]
    return (high>=register_words, data["peak_halfwords"], data["above_80"],
            high, row["analysis"]["instructions"])


def shortlist(records, entry, device, width, *, register_words, limit=12, controls=()):
    """Prioritize a clean allocation within budget. Only measurements establish speed."""
    if type(register_words) is not int or register_words < 1 or type(limit) is not int or limit < 1:
        raise ValueError("invalid budget")
    controls = tuple(controls)
    names, excluded = schedule_pgo.shortlist(records,entry,device,width,
                                             controls=controls,limit=len(records))
    ranked = sorted((k for k in names if k!="default" and k not in controls),
                    key=lambda k:_score(records[k],register_words))
    for k in ranked[limit:]:
        excluded[k] = "timing budget"
    return ["default", *controls, *ranked[:limit]], excluded


def finalist(records, profile, *, register_words, controls=()):
    """Lowest peak in the best allocation class, then the fastest median."""
    candidates = (k for k in profile["measured"] if k!="default" and k not in controls
                  and k not in profile["excluded"])
    return min(candidates, default=None, key=lambda k: (
        *_score(records[k],register_words)[:2],profile["medians_ns"][k]))


def bind(source, entry, device, width, grid, plan, record, *, exact_dispatch=False):
    """Pin the chosen source and binary after selection or diagnostic profiling."""
    key, text = next(variants(source,entry,device,width,grid,{"chosen":plan},
                              exact_dispatch=exact_dispatch))
    if (record["entry"]!=entry or record["pipeline"]["registry_id"]!=device["registry_id"]
            or _digest(text)!=record["source"]):
        raise ValueError("selected plan differs from measured program")
    residency.screen({"default":record},entry,device,width)
    return dict(input_source=_digest(source),entry=entry,device=deepcopy(device),width=width,
                grid=grid,plan=deepcopy(plan),source=record["source"],library=record["library"],
                native_text=record["text"])


def apply(source, profile, entry, device, width, grid, *, exact_dispatch=False):
    """Recreate a measured plan on a compatible launch. Verify the rebuilt library separately."""
    if (profile["input_source"]!=_digest(source) or profile["entry"]!=entry
            or profile["device"]!=device or profile["width"]!=width or profile["grid"]!=grid):
        raise ValueError("changed source, device, entry or launch")
    _, text = next(variants(source,entry,device,width,grid,{"chosen":profile["plan"]},
                            exact_dispatch=exact_dispatch))
    if _digest(text)!=profile["source"]:
        raise ValueError("changed profiled source")
    return text
