"""Generate device-profiled Metal variants from overlapping carry intervals."""
if __package__:
    from . import carry_sites, whole_words
else:
    import carry_sites
    import whole_words


def regions(sites, ranges, *, words=40, padding=0, mode="blocked"):
    """Select unique SSA sites intersecting a union of half-open native ranges.

    The caller traces each (element, SSA name) into a (definition, last
    read) pair on one native program. Indices refer to the same listing.
    A carry dying at a definition is free for reuse by that instruction.
    """
    if type(padding) is not int or padding < 0 or mode not in ("all","blocked","joint"):
        raise ValueError("invalid interval policy")
    ranges=list(ranges)
    info=whole_words.diagnose(ranges,words)
    selected=set(info["blocked"])
    if mode=="joint":
        selected.update(info["conflict"])
    windows=sorted((r["definition"]-padding, r["last_read"]+padding)
                   for r in ranges if mode=="all" or r["definition"] in selected)
    merged=[]
    for lo,hi in windows:
        if merged and lo<=merged[-1][1]:
            merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
        else:
            merged.append((lo,hi))
    carry_sites.validate(sites)
    found=[]
    seen=set()
    for key,span in sites.items():
        if (not isinstance(span,(tuple,list)) or len(span)!=2 or
                any(type(v) is not int for v in span) or not 0<=span[0]<span[1] or span[0] in seen):
            raise ValueError("ambiguous or invalid native lifetime")
        seen.add(span[0])
        if any(span[0]<hi and lo<span[1] for lo,hi in merged):
            found.append(key)
    return tuple(sorted(found))


def plans(sites,ranges,*,words=40,paddings=(0,16,64,128),forms=("high","early","complement")):
    """Produce deduplicated per-site choices, both inside and outside pressure regions."""
    ranges=list(ranges)
    seen=set()
    for mode in ("joint","all"):
        for width in paddings:
            active=set(regions(sites,ranges,words=words,padding=width,mode=mode))
            for side,keys in (("in",active),("out",set(sites)-active)):
                if not keys or frozenset(keys) in seen:
                    continue
                seen.add(frozenset(keys))
                for form in forms:
                    yield f"{mode}_{width}_{side}_{form}",dict.fromkeys(sorted(keys),form)
