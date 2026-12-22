"""Time verified whole-register schedules on an already scheduled Metal unit."""
from copy import deepcopy
from hashlib import sha256
if __package__:
    from . import carry_pgo, extract_mix, whole_words
else:
    import carry_pgo
    import extract_mix
    import whole_words

residency=carry_pgo.residency


def priority(row, words):
    """Prefer a real fit, then feasible packing with complete lower words."""
    try:
        placement=row["placement"]
        ranges=placement["ranges"]
        count=row["analysis"]["instructions"]
        highest=row["analysis"]["highest_general_register"]
        native=row["live"]["native"]
        unused=placement["unused"]
        if (type(words) is not int or words<1 or any(type(v) is not int or v<0 for v in (highest,placement["highest"],count,
                placement["boundaries"],native["peak_halfwords"],placement["blocked"]))
                or placement["main"]!=row["main"] or placement["native"]!=native
                or highest!=placement["highest"] or native["boundaries"]!=count
                or not 0<=placement["boundaries"]<=count
                or not isinstance(unused,list) or any(type(w) is not int or not 0<=w<words for w in unused)
                or len(set(unused))!=len(unused)
                or any(d["last_read"]>=count or d["word"]>highest for d in ranges)
                or bool(ranges)!=(highest>=words)):
            raise ValueError("inconsistent whole-register evidence")
        info=whole_words.diagnose(ranges,words)
        assignment=whole_words.assign(ranges,words)
        reserved=[dict(d,continuous=[w for w in d["continuous"] if w!=0]) for d in ranges]
        safe=whole_words.assign(reserved,words)
        for key in ("assignment","avoid_mask"):
            actual=placement[key]
            if actual is not None and (not isinstance(actual,dict) or
                    any(type(v) is not int for v in actual.values())):
                raise ValueError("invalid assignment")
        if (info!=placement["diagnosis"] or len(info["blocked"])!=placement["blocked"]
                or safe!=placement["avoid_mask"] or assignment!=placement["assignment"]
                or any(not set(unused)<=set(d["continuous"]) for d in ranges)):
            raise ValueError("different whole-word assignment")
    except (KeyError,TypeError) as error:
        raise ValueError("incomplete whole-register evidence") from error
    return (highest>=words,assignment is None,highest,safe is None,
            not any(w!=0 for w in unused),placement["blocked"],native["peak_halfwords"],
            placement["boundaries"],count)


def shortlist(rows,entry,device,width,*,words,limit=12,controls=()):
    if type(limit) is not int or limit<1 or type(words) is not int or words<1:
        raise ValueError("invalid timing or register budget")
    controls=tuple(controls)
    names,rejected=carry_pgo.extract_pgo.shortlist(rows,entry,device,width,register_words=words,
                                                   controls=controls,limit=len(rows))
    candidates=[name for name in names if name!="default" and name not in controls]
    ranked=sorted(candidates,key=lambda k:priority(rows[k],words))
    for name in ranked[limit:]:
        rejected[name]="timing budget"
    return ["default",*controls,*ranked[:limit]],rejected


def finalist(rows,profile,*,words,controls=()):
    """Diagnostic candidate only. A timing decision can still retain the default."""
    controls=tuple(controls)
    names=[k for k in profile["measured"]
           if k!="default" and k not in controls and k not in profile["excluded"]]
    return min(names,default=None,key=lambda k:(*priority(rows[k],words)[:5],profile["medians_ns"][k]))


def _prepare(source,edits):
    return extract_mix.lower(source,edits)[0] if edits else source


def bind(source,entry,device,width,grid,plan,row,*,words):
    """Bind extract and carry edits to one input digest and device."""
    priority(row,words)
    changes={(lane,name):op for lane,name,op in plan["changes"]}
    if len(changes)!=len(plan["changes"]):
        raise ValueError("duplicate carry")
    edits=deepcopy(plan.get("extracts",[]))
    result=carry_pgo.bind(_prepare(source,edits),entry,device,width,grid,changes,row,
                          ceiling=plan["ceiling"])
    return dict(input=sha256(source.encode()).hexdigest(),extracts=edits,carry=result)


def apply(source,profile,entry,device,width,grid):
    if sha256(source.encode()).hexdigest()!=profile["input"]:
        raise ValueError("changed scheduled source")
    return carry_pgo.apply(_prepare(source,profile["extracts"]),profile["carry"],
                           entry,device,width,grid)
