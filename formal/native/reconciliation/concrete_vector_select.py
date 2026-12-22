"""Authenticate the decoded words and identify the execution sites."""
import json

import dispatch_c
import dispatch_checks
import dispatch_source
import integrated_float
from open_operands import abi,check,dims
from operand_proofs import digest


GROUP = "A64_DataProcFPSIMD"
VECTOR = "zexecute_aarch64_instrs_vector_"
FLOAT = "zexecute_aarch64_instrs_float_"
CONVERTERS = tuple(VECTOR+"arithmetic_unary_fp16_conv_"+s for s in
                   ("float_bulk_sisd","float_tieaway_sisd","int_sisd"))
SHADOW = {84,85,406}


def issue(r):
    base,free = r["base"],(~r["mask"])&0xffffffff
    key,op,f = r["execute"],r["k"],r["fields"]
    if key==VECTOR+"transfer_vector_insert":
        for size in range(4):
            for high in range(2):
                yield base | (1<<5) | ((3<<size)<<16) | (high<<14)
        return
    # Pick V0,V1,V2,V3 as destination, inputs and addend. For transfer
    # encodings Rm instead contains the size and destination index.
    preset = 1<<5 | 2<<16
    fixed = 0x3ff | (31<<16)
    if op in ("dup","smov","umov","ins"):
        fixed &= ~(31<<16)
    if (10,5) in f:
        fixed |= 31<<10
        preset |= 3<<10
    if (10,6) in f or (13,8) in f:
        fixed |= 31<<10
        preset |= 19<<10
    shift = (16,3) in f and (19,4) in f
    if shift:
        fixed &= ~(3<<19)
    if (12,4) in f and key.startswith(FLOAT):
        fixed |= 15<<12
        preset |= 14<<12
    vary = [i for i in range(32) if (free&~fixed)>>i&1]
    check(len(vary)<=8,"unexpected selector space")
    for bits in range(1<<len(vary)):
        if op in ("dup","smov","umov","ins") and bits%32 not in (1,2,4,8,16):
            continue
        if shift and bits%16 not in (1,2,4,8):
            continue
        yield base | (preset&fixed&free) | sum(1<<i for j,i in enumerate(vary) if bits>>j&1)


def mask(need):
    base = fixed = 0
    for lo,width,val in need:
        part = ((1<<(width or 32))-1)<<lo
        check(not part&fixed and val<<(lo)&~part==0,"bad selector field")
        base |= val<<lo
        fixed |= part
    return fixed,base


def selected(packet,arm,model):
    _,archive = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    sites = json.loads(archive["sites.json"])
    groups,misses,roots = dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    spans = abi.census.index(model)
    def rows(k):
        return dispatch_c.Reader(k,model[spans["z__Decode"+k]]).read()
    emitted,miss = rows(GROUP)
    all_rows = groups[GROUP]
    check(miss==misses[GROUP] and list(map(dispatch_checks.convert,emitted))==all_rows,
          "different AdvSIMD dispatch")
    routes,_ = rows("A64")
    routes = [(dispatch_checks.fields(f),t) for f,t in routes]
    check(routes==[*roots["A64"][:-1],([],roots["A64"][-1][1])],"A64 routes")
    top = [(*mask(f),t) for f,t in routes]
    check(all(not (r.avoid or r.invalid or r.nested) for r in all_rows),"extra predicates")
    selectors = [(*mask(r.need),r.tag) for r in all_rows]
    by_target,by_tag = {},{}
    for row,(fixed,base,tag) in zip(all_rows,selectors,strict=True):
        site = sites.get(row.target)
        if not site:
            continue
        target = site["target"]
        if not target.startswith((VECTOR,FLOAT)) or target==integrated_float.TARGET:
            continue
        k = row.target.split("_")[1].replace("zz","z")
        record = dict(tag=tag,base=base,mask=fixed,k=k,fields=row.fields,inner=row.target,
                      execute=target,calls=len(site["calls"]),positions=sum(len(c[1]) for c in site["calls"]),
                      body=digest(model[spans[target]]),decode=digest(model[spans[row.target]]))
        check(record["calls"]==(8 if target==VECTOR+"transfer_vector_insert" else 1),"call fanout")
        by_target.setdefault(target,[]).append(record)
        by_tag[tag] = record
    check(len(by_target)==174 and len(by_tag)==561,"coverage")
    words = {}
    for group in by_target.values():
        for r in group:
            for w in issue(r):
                check(w&r["mask"]==r["base"],"selector mismatch")
                check(next(t for m,b,t in top if w&m==b)==GROUP,"wrong root")
                t = next(t for m,b,t in selectors if w&m==b)
                if t==339 and (w>>19)&15==0:
                    body = model[spans[by_tag[t]["inner"]]]
                    check(b'zError_See(' in body and b'"asimdimm"' in body,
                          "missing zero-immh retry")
                    t = next(tag for m,b,tag in selectors if tag>t and w&m==b)
                check(t<=r["tag"] and t in by_tag,"unhandled prior selector")
                words[w] = by_tag[t]
    check(len(words)==3420 and set(by_tag)-{r["tag"] for r in words.values()}==SHADOW,
          "missing selector")
    for t in SHADOW:
        earlier,later = by_tag[83],by_tag[t]
        m,b = earlier["mask"],earlier["base"]
        check(later["mask"]&m==m and later["base"]&m==b,"unexpected immediate alias")
    bindings = sorted(by_tag.values(),key=lambda r:r["tag"])
    return words,bindings
