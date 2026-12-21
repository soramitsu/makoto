"""Opt-in feedback-directed carry placement on a checked Makoto Metal module."""
from copy import deepcopy
from hashlib import sha256

if __package__:
    from . import carry_placement, extract_pgo
else:
    import carry_placement
    import extract_pgo

residency=extract_pgo.residency


def _digest(text):
    return sha256(text.encode()).hexdigest()


def variants(source, short, competing):
    """Try changing producers at the interfering sites, singly and together.

    The caller maps the observed carry intervals back to source using the
    same generated unit. A site is (element ordinal, SSA name).
    """
    short,competing=tuple(short),tuple(competing)
    carry_placement.cs.validate(short+competing)
    if not short or len(set(short+competing))!=len(short)+len(competing):
        raise ValueError("expected disjoint carry locations")
    yield "default", {}, source
    for group,keys in (("short",short),("competing",competing),("both",short+competing)):
        if not keys or (group=="both" and not competing):
            continue
        for policy in ("early","high","complement"):
            changes=dict.fromkeys(keys,policy)
            yield group+"_"+policy,changes,carry_placement.lower(source,changes)


def priority(item, words, count):
    """Favor the allocation goal and a complete relocation, then measured cost."""
    try:
        body=item["placement"]
        tracking=item["origin"]
        # Earlier M2 profiles named the specific slot in this field.
        conflicts=body.get("slot_conflicts",body.get("r4_conflicts"))
        same_program=(body["main"]==item["main"] and body["native"]==item["live"]["native"])
        metrics=(tracking["changed"],tracking["located"],body["highest"],conflicts,
                 body["native"]["peak_halfwords"],body["blocked"],body["boundaries"],
                 item["analysis"]["highest_general_register"],item["analysis"]["instructions"])
    except (KeyError,TypeError) as error:
        raise ValueError("incomplete carry profile") from error
    if (any(type(value) is not int or value<0 for value in metrics)
            or type(words) is not int or words<=0 or type(count) is not int or count<=0
            or not same_program or body["boundaries"]>item["analysis"]["instructions"]
            or body["highest"]!=item["analysis"]["highest_general_register"]
            or not 0<=tracking["changed"]<=tracking["located"]<=count):
        raise ValueError("inconsistent carry profile")
    return (body["highest"]>=words, tracking["changed"]!=count,
            conflicts>=count, body["highest"],
            body["native"]["peak_halfwords"], body["blocked"], body["boundaries"],
            item["analysis"]["instructions"])


def shortlist(records,entry,device,width,*,words,count,limit=12,controls=()):
    if type(limit) is not int or limit<1:
        raise ValueError("invalid training budget")
    controls=tuple(controls)
    names,rejected=extract_pgo.shortlist(records,entry,device,width,register_words=words,
                                         controls=controls,limit=len(records))
    eligible=[k for k in names if k!="default" and k not in controls]
    ranked=sorted(eligible,key=lambda k:priority(records[k],words,count))
    for k in ranked[limit:]:
        rejected[k]="timing budget"
    return ["default",*controls,*ranked[:limit]],rejected


def finalist(records,profile,*,words,count,controls=()):
    """Fastest challenger in the best measured extent and relocation class."""
    controls=tuple(controls)
    keys=[k for k in profile["measured"]
          if k!="default" and k not in controls and k not in profile["excluded"]]
    return min(keys,default=None,key=lambda k:(*priority(records[k],words,count)[:4],
                                             profile["medians_ns"][k]))


def bind(source,entry,device,width,grid,changes,record,*,ceiling="default"):
    """Bind a located pass to the exact incoming unit and its launch."""
    residency.screen({"default":record},entry,device,width)
    profile=dict(input_source=_digest(source),source=record["source"],entry=entry,
                 device=deepcopy(device),width=width,grid=grid,ceiling=ceiling,
                 changes=[[i,name,policy] for (i,name),policy in sorted(changes.items())],
                 library=record["library"],native_text=record["text"])
    apply(source,profile,entry,device,width,grid)
    return profile


def apply(source,profile,entry,device,width,grid):
    """Replay edits after all earlier passes. Never infer a grid specialization here."""
    if (any(type(n) is not int or n<=0 for n in (width,grid,profile["width"],profile["grid"]))
            or profile["input_source"]!=_digest(source) or profile["entry"]!=entry or
            profile["device"]!=device or profile["width"]!=width or profile["grid"]!=grid):
        raise ValueError("changed scheduled source, target, entry or launch")
    changes=[((i,name),op) for i,name,op in profile["changes"]]
    result=carry_placement.lower(source,changes)
    choices=residency.launch.variants(result,entry,device,width,grid,fine=True)
    unit=choices.get(profile["ceiling"])
    if unit is None or _digest(unit)!=profile["source"]:
        raise ValueError("failed to regenerate the measured carry schedule")
    return unit
