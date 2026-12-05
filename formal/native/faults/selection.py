"""Connect checked-code control decisions to their identified executable Core expressions."""

import json

from flow import words
from macho import require
from norito import sha


def syntax_bytes(tree):
    # Source locations and erased loop annotations do not affect execution.
    if isinstance(tree, list):
        return [syntax_bytes(x) for x in tree]
    if isinstance(tree, dict):
        return {k: syntax_bytes(v) for k,v in tree.items() if k not in ("span", "invariants", "decreases")}
    return tree


def core_shape(fn, stmts):
    surface = dict(params=fn["params"], locals=[loc["ty"] for loc in fn["locals"]],
                   ret=fn["ret"], body=syntax_bytes(stmts))
    return sha(json.dumps(surface, sort_keys=True, separators=(",", ":")).encode())


def generate(img, core, entries, addresses):
    lines, coverage = [], []
    def record(name, sites, pcs, scope, theorem):
        coverage.append(dict(caller=name, source_sites=sites, diagnostic_pcs=pcs, domain=scope, theorem=theorem))
    for entry, fid in entries.items():
        fn = core["fns"][fid]
        name = fn["name"]["module"] + "::" + fn["name"]["name"]
        if name not in ("literal::digit", "literal::prefix_crc", "frame::write_header", "simdutf8::utf8_words", "frame::read_word", "frame::write_word", "payload::put_le", "payload::get_le"):
            continue
        by_site = {s: pc for pc,s in addresses[entry].items()}
        def target(node, kind):
            ident = f"{name}#s{node['site']}.{kind}.1"
            require(ident in by_site, "missing expected checked source fault " + ident)
            return ident, by_site[ident]
        code = words(img._function_bytes(entry))
        claim = "selection" + str(fid)
        if name == "literal::digit":
            require(core_shape(fn,fn["body"]) == "5d65806271be2a48c4072008c7140e827dcb65c5e5d0dfa34be0bf63069ff9f6",
                    "changed literal digit source operands")
            ident,pc = target(fn["body"][0], "overflow")
            require(len(by_site) == 1, "unexpected digit diagnostic")
            exp = f"digitGuard {entry} {code[:2]} {words(img.read(pc-8,8))}"
            lines += [f"theorem decodeDigit{fid} : {exp} = some (.hs,4,{pc}) := by decide +kernel",
                      f"theorem {claim} (index : BitVec 64) :",
                      f"    ({exp}).bind (fun (c,k,dst) => if test c index.toNat k then some dst else none) =",
                      f"    (if 3 < index.toNat then some {pc} else none) := by",
                      f"  rw [decodeDigit{fid}]; simp [digitCondition, Option.bind]"]
            record(name,[ident],[pc],"All Usize indices at function entry",claim)
        elif name == "literal::prefix_crc":
            require(core_shape(fn,fn["body"]) == "6db11b0d88086ca89c3461f0d38706e1ee9138e76924ed376e1dbb53d58772a6",
                    "changed prefix CRC loop or source bounds")
            loop = fn["body"][2]["kind"]["While"]
            ident,pc = target(next(node for node in loop["body"] if "BoundsCheck" in node["kind"]), "bounds")
            require(len(by_site) == 1, "unexpected prefix CRC diagnostic")
            exp = f"prefixGuard {entry} {code[:5]}"
            lines += [f"theorem decodePrefix{fid} : {exp} = some (.hi,{pc}) := by decide +kernel",
                      f"theorem {claim} (stop len : BitVec 64) :",
                      f"    ({exp}).bind (fun (c,dst) => if test c stop.toNat len.toNat then some dst else none) = some {pc} ↔",
                      "    ∃ i, i < stop.toNat ∧ (∀ j < i, j < len.toNat) ∧ ¬ i < len.toNat := by",
                      f"  rw [decodePrefix{fid}]; apply Iff.trans _ (prefixCondition stop.toNat len.toNat)",
                      "  cases h : test .hi stop.toNat len.toNat <;> simp [Option.bind,h]"]
            record(name,[ident],[pc],"All Usize lengths and ends with a readable slice descriptor and valid ABI frame",claim)
        elif name in ("payload::put_le", "payload::get_le"):
            put = name == "payload::put_le"
            fingerprint = ("686ceb38da1d5726914f0192af67e3ba9acc02d7881d9f81880b6c303433046d" if put else
                           "d790a479833be1dfcb76328b1ef708a6bb6bdd12bfa56aeb99d4316f8ff0d381")
            require(core_shape(fn,fn["body"]) == fingerprint,"changed variable-width little-endian loop")
            loop = next(n["kind"]["While"] for n in fn["body"] if "While" in n["kind"])
            b = next(i for i,n in enumerate(loop["body"]) if "BoundsCheck" in n["kind"])
            ident,pc = target(loop["body"][b],"bounds")
            if put:
                require(len(by_site)==1,"unexpected put_le diagnostic")
                exp = f"putLEGuard {entry} {code[:26]}"
                lines += [f"theorem decodePut{fid} : {exp} = some {pc} := by decide +kernel",
                          f"theorem {claim} (cursor length width : BitVec 64) :",
                          f"    ({exp}).bind (fun dst => if putLERefuses cursor.toNat length.toNat width.toNat then some dst else none) = some {pc} ↔",
                          "    ∃ i, i < width.toNat ∧ (∀ j < i, cursor.toNat+j < length.toNat) ∧",
                          "          length.toNat ≤ cursor.toNat+i ∧ cursor.toNat+i < 2^64 := by",
                          f"  rw [decodePut{fid}]; apply Iff.trans _ (genericPutSelection cursor length width)",
                          "  cases putLERefuses cursor.toNat length.toNat width.toNat <;> simp [Option.bind]"]
                record(name,[ident],[pc],"All Usize offsets, widths and lengths, valid slice storage and ABI frame",claim)
            else:
                ov,overflow = target(loop["body"][b-1],"overflow")
                require(len(by_site)==2,"unexpected get_le diagnostic")
                exp = f"getLEGuard {entry} {code[:24]}"
                lines += [f"theorem decodeGet{fid} : {exp} = some ({overflow},{pc}) := by decide +kernel",
                          f"def {claim} := tailSelection ({overflow},{pc})",
                          f"def readRemaining{fid} := remainingReadSafe",
                          f"def readCount{fid} := readCounter"]
                record(name,[ov,ident],[overflow,pc],
                       "Zero width returns before a load; an active descending read starts at offset+width−1 modulo 2^64, valid slice storage and ABI frame",claim)
        elif name in ("frame::read_word","frame::write_word"):
            write = name == "frame::write_word"
            fingerprint = ("69a2e4a13761477aaa5c85e4c63de6e20ae7bf33b5d31fca75899562e63ac9af" if write
                           else "650728b3a639ce4caf6fa79d0d10db217d2978d90f30eec5a339ee3815fead71")
            require(core_shape(fn,fn["body"]) == fingerprint, "changed word loop source or index")
            require(len(by_site) == 1, "unexpected checked word diagnostics")
            loop = next(n["kind"]["While"] for n in fn["body"] if "While" in n["kind"])
            ident,pc = target(next(n for n in loop["body"] if "BoundsCheck" in n["kind"]), "bounds")
            write_lit = str(write).lower()
            exp = f"frameWordGuard {write_lit} {entry} {code[:(pc-entry)//4]}"
            lines += [f"theorem decodeFrameWord{fid} : {exp} = some {pc} := by decide +kernel",
                      f"theorem {claim} (cursor length : BitVec 64) :",
                      f"    ({exp}).bind (fun dst => if frameWordRefuses {write_lit} cursor.toNat length.toNat then some dst else none) = some {pc} ↔",
                      "    firstWordBounds cursor.toNat length.toNat := by",
                      f"  rw [decodeFrameWord{fid}]; apply Iff.trans _ (wordSelection {write_lit} cursor length)",
                      f"  cases frameWordRefuses {write_lit} cursor.toNat length.toNat <;> simp [Option.bind]"]
            record(name,[ident],[pc],"All Usize offsets and lengths, valid slice storage and ABI frame",claim)
        elif name == "simdutf8::utf8_words":
            # The checked slow path keeps the Core cursor in X19, exclusive end in X20,
            # and the incoming slice length in X22. The two reviewed Core fingerprints
            # differ in the symbol indices of word_ok and tail_ok.
            require(core_shape(fn,fn["body"]) in {
                "4334667f29430a9c2934e34aca7485c820e52c407a3b927abcd73fbead4b088e",
                "685d253c6198c81a34cc740e2f3c9551354950636637b2e23848165d771b4806"},
                "changed UTF chunk or tail source operands")
            chunk_loop = fn["body"][2]["kind"]["While"]
            under, under_pc = target(chunk_loop["head"][0], "overflow")
            bounds = [r for r in chunk_loop["body"] if "BoundsCheck" in r["kind"]]
            require(len(bounds) == 8, "expected eight UTF source reads")
            sites, pcs = zip(*(target(r, "bounds") for r in bounds))
            entries_at = ",".join(f"({k},{pc})" for k,pc in enumerate(pcs))
            tail = next(r["kind"]["While"] for r in fn["body"][3:] if "While" in r["kind"])
            bound_index = next(k for k,r in enumerate(tail["body"]) if "BoundsCheck" in r["kind"])
            ov,overflow_pc = target(tail["body"][bound_index-1], "overflow")
            bd,bounds_pc = target(tail["body"][bound_index], "bounds")
            chunk_pc = entry + 88
            tail_pc = entry + 272
            exp = f"chunkGuards {chunk_pc} {code[22:50]}"
            tail_exp = f"tailGuards {tail_pc+16} {code[72:77]}"
            dispatch_exp = f"slowDispatch {entry} {code[:13]}"
            lines += [f"theorem decodeDispatch{fid} : {dispatch_exp} = some ({chunk_pc},{chunk_pc}) := by decide +kernel",
                      f"theorem dispatchABI{fid} (i stop len : BitVec 64) :",
                      f"    ({dispatch_exp}).bind (fun t => dispatch t i.toNat stop.toNat len.toNat) = some {chunk_pc} ↔",
                      f"    stop.toNat < i.toNat ∨ len.toNat < stop.toNat := by",
                      f"  rw [decodeDispatch{fid}]; exact dispatchSelection _ _ _ _",
                      f"theorem tailLoop{fid} : tailStep {tail_pc+36} {code[77:83]} = some {tail_pc+16} := by decide +kernel"]
            lines += [f"def chunk{fid} : Chunk := ⟨{under_pc},{tail_pc},[{entries_at}]⟩",
                      f"theorem decodeChunk{fid} : {exp} = some chunk{fid} := by decide +kernel",
                      f"theorem {claim} (i stop len : BitVec 64) :",
                      f"    ({exp}).bind (fun g => machineChunk g i.toNat stop.toNat len.toNat) =",
                      f"    coreChunk chunk{fid} i.toNat stop.toNat len.toNat := by",
                      f"  rw [decodeChunk{fid}]; apply chunkSelection; intro p hp",
                      f"  simp only [chunk{fid}, List.mem_cons, List.not_mem_nil, or_false] at hp",
                      "  rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide +kernel",
                      f"theorem decodeTail{fid} : {tail_exp} = some ({overflow_pc},{bounds_pc}) := by decide +kernel",
                      f"def tailFault{fid} := tailSelection ({overflow_pc},{bounds_pc})"]
            record(name,[under,*sites],[under_pc,*pcs],
                   "At a checked chunk head with X19=Core cursor, X20=end, X22=length",claim)
            record(name,[ov,bd],[overflow_pc,bounds_pc],
                   "At an active tail iteration with X19=cursor, X20=(cursor+remaining) mod 2^64, X22=length",
                   "tailFault"+str(fid))
        else:
            bind, sites, pcs = [], [], []
            for index in range(6):
                node = fn["body"][index*2]
                bounds = node["kind"]["BoundsCheck"]
                require(bounds["place"] == {"local":0,"proj":[]} and
                        bounds["index"] == {"Const":{"Int":{"ty":"Usize","value":str(index)}}},
                        "changed header source index")
                if index < 5:
                    assignment = fn["body"][index*2+1]["kind"]["Assign"]
                    require(assignment["place"] == {"local":0,"proj":[{"Index":bounds["dst"]}]} and
                            assignment["src"] == {"Const":{"Int":{"ty":"U8","value":str([78,82,84,48,0][index])}}},
                            "changed header source store")
                ident,dst = target(node,"bounds")
                sites.append(ident);pcs.append(dst)
                bind.append(f"(.{['eq','eq','ls','eq','ls','eq'][index]},{index},{dst})")
            require(fn["params"][0] == {"local":0,"mode":"RefMut"} and
                    fn["locals"][0]["ty"] == {"Slice":{"Int":"U8"}}, "changed header ABI argument")
            exp = f"headerGuards {entry} {code[:30]}"
            lines += [f"theorem decodeHeader{fid} : {exp} = some [{','.join(bind)}] := by decide +kernel",
                      f"theorem {claim} (length : BitVec 64) : ({exp}).bind (lengthSelect length.toNat) =",
                      f"    sourceBounds 0 length.toNat {pcs} := by",
                      f"  rw [decodeHeader{fid}]; exact headerSelection length.toNat {' '.join(map(str,pcs))}"]
            record(name,sites,pcs,"First six stores, readable descriptors, private stack and writable output extent",claim)
    require(len(coverage) == 9, "missing checked source selection family")
    return lines, coverage

# Each row identifies the checked Core statement and its independently reviewed
# machine allocation. The argument order may commute for addition and multiplication.
# A decrement's second argument is the literal one.
ARITHMETIC = (
    ("collections::open_sequence", "collections::open_entries", 10, "sub", 2, 13, [(20,8)]),
    ("collections::open_map", "collections::open_entries", 10, "sub", 2, 13, [(20,8)]),
    ("collections::open_entries", "collections::open_entries", 10, "sub", 2, 13, [(21,8)]),
    ("collections::next_element", "collections::next_element", 23, "dec", 18, None, [(9,0)]),
    ("collections::next_entry", "collections::next_entry", 33, "dec", 27, None, [(9,0)]),
    ("encoder::write_word", "payload::write_word", 23, "add", 1, 2, [(8,2)]),
    ("encoder::write_nonzero", "payload::write_word", 23, "add", 1, 2, [(8,2)]),
    ("frame::write_frame", "frame::write_frame", 26, "sub", 21, 7, [(22,20)]),
    ("frame::write_frame", "frame::write_frame", 46, "add", 7, 5, [(20,19)]),
    ("payload::write_word", "payload::write_word", 23, "add", 1, 2, [(2,1)]),
    ("payload::read_word", "payload::read_word", 16, "add", 1, 3, [(3,1)]),
    ("payload::write_signed", "payload::write_word", 23, "add", 1, 2, [(2,1)]),
    ("payload::write_nonzero", "payload::write_word", 23, "add", 1, 2, [(2,1)]),
    ("payload::write_array", "payload::write_array", 24, "add", 15, 5, [(1,9),(9,1)]),
    ("payload::write_array", "payload::write_array", 25, "dec", 21, None, [(1,0),(13,0)]),
    ("payload::read_array", "payload::read_array", 39, "mul", 29, 6, [(14,10)]),
    ("payload::read_array", "payload::read_array", 19, "mul", 17, 6, [(12,10)]),
    ("payload::read_array", "payload::read_array", 20, "add", 1, 18, [(8,1)]),
    ("payload::finish_field", "payload::finish_field", 38, "add", 27, 21, [(20,8)]),
    ("payload::finish_field", "payload::finish_field", 16, "add", 1, 7, [(11,1)]),
    ("payload::finish_field", "payload::finish_field", 17, "sub", 2, 14, [(8,10)]),
    ("payload::finish_field", "payload::finish_field", 47, "add", 2, 21, [(20,21)]),
    ("payload::put_span", "payload::put_span", 9, "add", 1, 7, [(8,1)]),
    ("payload::put_span", "payload::put_span", 22, "add", 21, 4, [(1,19)]),
    ("payload::get_span", "payload::get_span", 4, "sub", 2, 8, [(20,8)]),
    ("payload::get_span", "payload::get_span", 14, "add", 14, 16, [(8,9)]),
    ("text::write", "text::write", 32, "add", 27, 4, [(20,19)]),
)


def arithmetic(img, core, entries, addresses, incoming):
    from faults.verify import dictionaries

    starts = {}
    functions = {}
    for pc, fid in entries.items():
        fn = core["fns"][fid]
        name = fn["name"]["module"] + "::" + fn["name"]["name"]
        starts[name], functions[name] = pc, fn
    lines, covered = [], []
    for caller, owner, site, op, left, right, pairs in ARITHMETIC:
        start, fn = starts[caller], functions[owner]
        ident = f"{owner}#s{site}.overflow.1"
        blocks = [p for p, s in addresses[start].items() if s == ident]
        require(len(blocks) == 1, f"missing arithmetic failure block {caller} -> {ident}")
        dest = blocks[0]
        node = next(n for n in dictionaries(fn["body"]) if n.get("site") == site)
        value = node["kind"]["Let"]
        ty = fn["locals"][value["dst"]]["ty"]
        require(ty in ({"Int":"U64"},{"Int":"Usize"}), "unsupported arithmetic source width")
        rhs = {"Copy":right} if right is not None else {"Const":{"Int":{"ty":ty["Int"],"value":"1"}}}
        require(value["rv"] == {"Binary":{"op":{"add":"Add","sub":"Sub","mul":"Mul","dec":"Sub"}[op],
                                          "lhs":{"Copy":left},"rhs":rhs}}, f"changed arithmetic Core operands in {ident}")
        guards = conditional_edges(img,start,dest)
        require(len(guards) == len(pairs), f"changed incoming arithmetic guards for {caller} -> {ident}")
        rows = []
        for pc, (r,m) in zip(guards,pairs):
            require(op == "dec" or pc not in incoming, "branch bypasses arithmetic flag or high-word producer")
            prior, branch = words(img.read(pc-4,8))
            exp = f"arithmeticGuard {pc} {prior} {branch}"
            label = "arithmetic" + str(pc)
            arg1 = f"locals {left}"
            arg2 = f"locals {right}" if right is not None else "(1 : BitVec 64)"
            lines += [f"theorem decoded{pc} : {exp} = some ⟨.{op},{r},{m},{dest}⟩ := by decide +kernel",
                      f"theorem {label} (regs locals : Nat → BitVec 64)",
                      f"    (bind : matchingArgs .{op} (regs {r}) (regs {m}) ({arg1}) ({arg2})) :",
                      f"    ({exp}).bind (fun g => if arithTaken g.op (regs g.lhs).toNat (regs g.rhs).toNat then some g.target else none) =",
                      f"    (if coreOverflow .{op} ({arg1}).toNat ({arg2}).toNat then some {dest} else none) := by",
                      f"  rw [decoded{pc}]; exact localArithmetic ⟨.{op},{r},{m},{dest}⟩ regs _ _ bind"]
            rows.append(dict(pc=pc, register_operands=[r] if op=="dec" else [r,m], theorem=label))
        covered.append(dict(caller=caller,source_sites=[ident],diagnostic_pcs=[dest],source_operands=[left,rhs],
                            guards=rows, domain="At the decoded instruction pair with the indicated Core operands in the native registers"))
    return lines, covered

# Slice local, index local, and (index register,length register) for each
# checked bounds rejection. Multiple physical branches can share one message.
BOUNDS = (
    ("simdutf8::valid_utf8","simdutf8::valid_utf8",11,0,7,[(1,8)]),
    ("simdutf8::valid_utf8","simdutf8::valid_utf8",44,0,7,[(14,8)]),
    ("frame::write_frame","frame::write_frame",36,0,27,[(11,22)]),
    ("frame::crc64_xz","frame::crc64_xz",6,0,5,[(8,10)]),
    ("frame::write_header","frame::write_header",21,0,16,[(12,21)]),
    ("payload::read_word","payload::get_le",9,0,9,[(14,9)]),
    ("payload::read_wide","payload::get_le",9,0,9,[(13,12),(14,12),(10,12),(11,12)]),
    ("payload::write_array","payload::write_array",26,0,22,[(23,8),(13,8)]),
    ("payload::read_array","payload::get_le",9,0,9,[(2,11)]),
    ("payload::read_array","payload::read_array",43,0,35,[(17,11)]),
    ("payload::finish_field","payload::finish_field",39,0,31,[(11,19)]),
    ("payload::get_le","payload::get_le",9,0,9,[(11,8)]),
    ("payload::put_prefix","payload::put_prefix",30,0,13,[(1,10)]),
    ("payload::copy_bytes","payload::copy_bytes",5,0,6,[(8,10)]),
    ("text::copy","text::copy",4,0,6,[(8,10)]),
    ("private literal::format","literal::format",72,0,55,[(9,23)]*4),
    ("private literal::format","literal::format",56,0,43,[(10,23)]),
    ("private literal::format","literal::format",65,0,29,[(19,23)]),
)


def bounds(img, core, entries, addresses, incoming):
    from faults.verify import dictionaries
    starts, functions = {}, {}
    for pc, fid in entries.items():
        fn = core["fns"][fid]
        name = fn["name"]["module"] + "::" + fn["name"]["name"]
        starts[name], functions[name] = pc, fn
        if name == "literal::format":
            starts["private literal::format"] = img.address(f"_mk_reuse_fn{fid}")
    lines, covered = [], []
    for caller, owner, site, slice_local, index, pairs in BOUNDS:
        start, fn = starts[caller], functions[owner]
        ident = f"{owner}#s{site}.bounds.1"
        blocks = [p for p,s in addresses[start].items() if s == ident]
        require(len(blocks) == 1, f"missing bounds diagnostic {caller} -> {ident}")
        dest = blocks[0]
        n = next(n for n in dictionaries(fn["body"]) if n.get("site") == site)
        check = n["kind"]["BoundsCheck"]
        require(check["index"] == {"Copy":index} and check["place"] == {"local":slice_local,"proj":[]}
                and fn["locals"][slice_local]["ty"] == {"Slice":{"Int":"U8"}}
                and fn["locals"][index]["ty"] == {"Int":"Usize"}, f"changed bounds operands in {ident}")
        guards = conditional_edges(img,start,dest)
        require(len(guards) == len(pairs), f"changed checked bounds guard count at {ident}")
        rows = []
        for pc,(ix,ln) in zip(guards,pairs):
            require(pc not in incoming, "branch bypasses length comparison")
            prior, br = words(img.read(pc-4,8))
            exp = f"indexGuard {pc} {prior} {br}"
            label = "bound"+str(pc)
            lines += [f"theorem decoded{pc} : {exp} = some ({ix},{ln},{dest}) := by decide +kernel",
                      f"theorem {label} (regs locals lengths : Nat → BitVec 64)",
                      f"    (index : regs {ix} = locals {index}) (length : regs {ln} = lengths {slice_local}) :",
                      f"    ({exp}).bind (fun (i,n,d) => if (regs i).toNat ≥ (regs n).toNat then some d else none) =",
                      f"    (if (locals {index}).toNat ≥ (lengths {slice_local}).toNat then some {dest} else none) := by",
                      f"  simp only [decoded{pc},Option.bind_some,index,length]"]
            rows.append(dict(pc=pc,index_register=ix,length_register=ln,theorem=label))
        covered.append(dict(caller=caller,source_sites=[ident],diagnostic_pcs=[dest],index_local=index,
                            slice_local=slice_local,guards=rows,
                            domain="At the decoded comparison with the Core index and slice extent in the indicated registers"))
    return lines, covered


def conditional_edges(img, start, dest):
    from flow import signed
    found = []
    for k,w in enumerate(words(img._function_bytes(start))):
        pc = start+4*k
        if w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:
            if pc + 4*signed((w >> 5) % (1 << 19),19) == dest:
                found.append(pc)
    return found

# Native comparison with a constant. The width-four rows also verify the
# actual literal operand at the inlined payload::write_word call.
IMMEDIATES = (
    ("frame::write_header","frame::write_header",28,"limit",0,21,22,0),
    ("frame::write_header","frame::write_header",32,"limit",0,21,39,0),
    ("literal::parse","literal::parse",65,"zeroSum",48,20,1,0),
    ("payload::write_wide","payload::write_wide",7,"carry",1,1,8,0),
    ("payload::write_wide","payload::write_wide",9,"carry",1,1,16,0),
    ("payload::put_prefix","payload::put_prefix",11,"carry",1,1,8,0),
    ("payload::write_char","payload::write_word",23,"carry",1,1,4,8),
    ("encoder::write_char","payload::write_word",23,"carry",1,9,4,8),
    ("payload::write_tag","payload::write_word",23,"carry",1,1,4,0),
    ("encoder::write_tag","payload::write_word",23,"carry",1,1,4,0),
)


def immediate(img, core, entries, addresses, incoming):
    from faults.verify import dictionaries
    functions = {}
    for pc,fid in entries.items():
        fn = core["fns"][fid]
        functions[fn["name"]["module"]+"::"+fn["name"]["name"]] = (pc,fn,fid)
    lines,covered = [],[]
    for caller,owner,site,op,local,reg,k,frame in IMMEDIATES:
        start = functions[caller][0]
        code = functions[owner][1]
        n = next(n for n in dictionaries(code["body"]) if n.get("site") == site)["kind"]
        val = {"Const":{"Int":{"ty":"Usize","value":str(k)}}}
        cls = "bounds" if op == "limit" else "overflow"
        ident = f"{owner}#s{site}.{cls}.1"
        dests = [a for a,v in addresses[start].items() if v == ident]
        require(len(dests) == 1, "missing constant-guard message " + ident)
        dest = dests[0]
        source_constant = val
        if caller != owner:
            inner = "payload::" + caller.split("::")[1]
            calls = [x["kind"]["Call"] for x in dictionaries(functions[inner][1]["body"])
                     if "site" in x and "Call" in x["kind"] and x["kind"]["Call"]["callee"] == {"Fn":functions[owner][2]}]
            require(len(calls) == 1 and calls[0]["args"][2] == {"Value":val}
                    and calls[0]["args"][1] == {"Value":{"Copy":1}}, "changed inlined word width or offset")
            source_constant = {"Copy":2}
        if op == "limit":
            source = n["BoundsCheck"]
            require(source["index"] == val and source["place"] == {"local":local,"proj":[]}, "changed constant source index")
        else:
            b = n["Let"]
            require(b["rv"] == {"Binary":{"lhs":{"Copy":local},"op":"Add","rhs":source_constant}}
                    and code["locals"][b["dst"]]["ty"] == {"Int":"Usize"}, "changed source addend")
        if frame:
            require(words(img.read(dest-frame,frame)) == [0xa9bf7bfd,0x910003fd] and dest-4 not in incoming,
                    "unexpected cold diagnostic prologue")
        branches = conditional_edges(img,start,dest-frame)
        require(len(branches) == 1 and branches[0] not in incoming, "changed predecessors of constant guard")
        pc = branches[0]; prior,branch = words(img.read(pc-4,8))
        exp = f"immediateGuard {pc} {prior} {branch}"
        label = "constant"+str(pc)
        lines += [f"theorem decoded{pc} : {exp} = some (.{op},{reg},{k},{dest-frame}) := by decide +kernel",
                  f"theorem {label} (regs vals : Nat → BitVec 64) (operand : regs {reg} = vals {local}) :",
                  f"    ({exp}).bind (fun (g,r,k,d) => if immediateTaken g (regs r).toNat k then some (d+{frame}) else none) =",
                  f"    (if {('((vals '+str(local)+').toNat ≤ '+str(k)+')') if op=='limit' else ('(2^64 ≤ (vals '+str(local)+').toNat+'+str(k)+')')} then some {dest} else none) := by",
                  f"  simp only [decoded{pc},Option.bind_some,operand]"]
        if op == "limit":
            lines += ["  simp [immediateTaken]"]
        elif op == "zeroSum":
            lines += ["  rw [unitCarry]; simp"]
        else:
            lines += [f"  have h := immediateCarry (vals {local}) ({k} : BitVec 64)",
                      f"  change immediateTaken .carry (vals {local}).toNat {k} = decide (2^64 ≤ (vals {local}).toNat + {k}) at h",
                      "  rw [h]; simp"]
        covered.append(dict(caller=caller,source_sites=[ident],diagnostic_pcs=[dest],guards=[dict(pc=pc,theorem=label)],
                            source_local=local,register_operand=reg,constant=k,
                            domain="At the decoded comparison with the identified source extent or offset in its native register"))
    return lines,covered
