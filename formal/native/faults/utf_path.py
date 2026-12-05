"""Link the UTF dispatch, slow chunks and tail to the normal-only fast region."""

from flow import linkage, signed, words
from macho import require


def fast_region(entry, code, roots, helper, memcpy):
    """Untrusted reachable-PC producer. Lean independently decodes every edge."""
    seen, todo = {}, list(roots)
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        require(entry <= pc < entry+4*len(code) and (pc-entry) % 4 == 0,
                "invalid UTF fast-region edge")
        w = code[(pc-entry)//4]
        seen[pc] = w
        if w == 0xd65f03c0:
            continue
        if w & 0x7c000000 == 0x14000000:
            dest = pc+4*signed(w & 0x3ffffff,26)
            if w >> 31:
                require(dest == memcpy,"unexpected call in UTF fast region")
            else:
                if dest != helper:
                    todo.append(dest)
                continue
        elif w & 0xff000010 == 0x54000000 or w & 0x7e000000 in (0x34000000,0x36000000):
            width = 14 if w & 0x7e000000 == 0x36000000 else 19
            todo.append(pc + 4*signed((w>>5) % (1<<width),width))
        todo.append(pc+4)
    return sorted(seen.items())


def proof(img, core, entries, addresses):
    by_name = {core["fns"][fid]["name"]["module"]+"::"+core["fns"][fid]["name"]["name"]:
               (pc,fid) for pc,fid in entries.items()}
    entry,fid = by_name["simdutf8::utf8_words"]
    helper,_ = by_name["simdutf8::utf8_block"]
    memcpy, = [pc for pc,s in linkage(img)[0].items() if s=="_memcpy"]
    own = addresses[entry]
    fatal = list(own)
    code = words(img._function_bytes(entry))
    require(len(fatal)==11, "wrong number of checked UTF diagnostic PCs")
    roots = [entry+52,entry+64,entry+748,entry+332]
    table = fast_region(entry, code, roots,helper,memcpy)
    require(set(x for x,_ in table).isdisjoint(fatal),"UTF fast region reaches diagnostic")
    rows = ",".join(f"({p},{w})" for p,w in table)
    links = f"utfLinks {entry} {helper} {code[50:58]} {code[68:72]}"
    bad = [next(p for p,s in own.items() if s.endswith(k)) for k in
           ("#s66.overflow.1","#s67.bounds.1")]
    tag = f"utf{fid}"
    c = f"chunk{fid}"
    graph = f"regionClosed {tag}Words {roots} {fatal} {helper} {memcpy}"
    claim = f"utfEntry{fid}"
    lines = [f"def {tag}Words : List (Nat × Nat) := [{rows}]",
             f"theorem {tag}Glue : {links} = some {roots} := by decide +kernel",
             f"theorem {tag}Closed : {graph} = true := by decide +kernel",
             f"theorem {claim} (accept : Nat → Bool) (i stop len : BitVec 64) :",
             f"    slowDispatch {entry} {code[:13]} = some ({entry+88},{entry+88}) ∧",
             f"    chunkGuards {entry+88} {code[22:50]} = some {c} ∧",
             f"    tailGuards {entry+288} {code[72:77]} = some ({bad[0]},{bad[1]}) ∧",
             f"    tailStep {entry+308} {code[77:83]} = some {entry+288} ∧",
             f"    {links} = some {roots} ∧",
             f"    (∀ p, InRegion {tag}Words {roots} {helper} {memcpy} p → p ∉ ({fatal} : List Nat)) ∧",
             f"    utfEntry {c} ({bad[0]},{bad[1]}) accept i.toNat stop.toNat len.toNat =",
             f"      checkedRun false {c} ({bad[0]},{bad[1]}) accept i.toNat stop.toNat len.toNat ((stop.toNat-i.toNat)/8+1) ∧",
             "    exhausting i.toNat stop.toNat ((stop.toNat-i.toNat)/8+1) = false := by",
             f"  refine ⟨decodeDispatch{fid},decodeChunk{fid},decodeTail{fid},tailLoop{fid},{tag}Glue,closedExcludes _ _ _ _ _ {tag}Closed,utfSelectsSource _ _ _ _ _ _ ?_⟩",
             f"  intro p hp; simp only [{c},List.mem_cons,List.not_mem_nil,or_false] at hp",
             "  rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide +kernel"]
    return lines,[dict(caller="simdutf8::utf8_words",source_sites=list(own.values()),diagnostic_pcs=fatal,
                       theorem=claim,from_abi=True,fast_region_words=len(table),
                       dispatch_theorem=f"decodeDispatch{fid}",chunk_theorem=f"decodeChunk{fid}",
                       tail_theorem=f"decodeTail{fid}",tail_backedge=f"tailLoop{fid}",
                       domain="All Usize offsets, ends and readable extents. The same utf8_block return (for the current and preceding loaded words) controls the source and machine chunk steps, and the callee preserves ABI registers. The closed fast region assumes a returning valid Darwin memcpy. The linked rank prevents truncating a diagnostic at the last chunk.")]
