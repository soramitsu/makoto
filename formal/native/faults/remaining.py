"""Verify checked fault paths that depend on the surrounding control and loop state."""

import json

from flow import words
from macho import require
from norito import sha
from faults.selection import syntax_bytes


def name(fn):
    return fn["name"]["module"] + "::" + fn["name"]["name"]


def fingerprint(core, fn):
    def names(obj):
        if isinstance(obj, list):
            return [names(v) for v in obj]
        if isinstance(obj, dict):
            if set(obj) == {"Fn"}:
                return {"Fn":name(core["fns"][obj["Fn"]])}
            return {k:names(v) for k,v in obj.items()}
        return obj
    surface = dict(params=fn["params"],locals=[v["ty"] for v in fn["locals"]],ret=fn["ret"],
                   body=names(syntax_bytes(fn["body"])))
    return sha(json.dumps(surface,sort_keys=True,separators=(",",":")).encode())


def entry_proofs(img, core, entries, addresses):
    from faults.verify import addr_page
    functions = {name(core["fns"][fid]):(pc,core["fns"][fid]) for pc,fid in entries.items()}
    for key, expected in REVIEWED.items():
        require(fingerprint(core,functions[key][1]) == expected,"changed checked fault source: " + key)
    lines,rows = [],[]
    for key in ("payload::begin_field","encoder::begin_field"):
        entry,_ = functions[key]
        sites = addresses[entry]
        ident = "payload::begin_field#s12.overflow.1"
        require(list(sites.values()) == [ident], "changed begin_field failure sites")
        pc = next(iter(sites))
        encoder = str(key.startswith("encoder")).lower()
        code = words(img.read(entry,pc-entry))
        exp = f"beginGuard {encoder} {entry} {code}"
        label = "begin"+str(entry)
        lines += [f"theorem decodeBegin{entry} : {exp} = some {pc} := by decide +kernel",
                  f"theorem {label} (fixed halted : Bool) (cursor length : BitVec 64) :",
                  f"    ({exp}).bind (fun target => if beginFault {encoder} fixed halted cursor.toNat length.toNat then some target else none) = none ∧",
                  "    sourceBeginFault fixed cursor.toNat length.toNat = false := by",
                  f"  rw [decodeBegin{entry}]; simp [beginNever,sourceBeginNever]"]
        rows.append(dict(caller=key,source_sites=[ident],diagnostic_pcs=[pc],theorem=label,
                         domain="All offsets, slice lengths and layout tags under the readable-descriptor and writable-encoder ABI"))
    for key in ("payload::write_wide","payload::read_wide"):
        entry,_ = functions[key];put = key == "payload::write_wide";mode = str(put).lower()
        full = words(img._function_bytes(entry))
        sites = addresses[entry]
        expected = (["payload::put_le#s6.bounds.1",key+"#s7.overflow.1",key+"#s9.overflow.1"] if put else
                    ["payload::get_le#s9.bounds.1","payload::get_le#s8.overflow.1"])
        require(list(sites.values()) == expected and [(pc-entry) for pc in sites] ==
                ([196,328,368] if put else [312,352]),"wide diagnostic address or source identity changed")
        for dest in sites:
            k=(dest-entry)//4;full[k:k+10]=[0]*10
        label="wide"+str(entry)
        lines += [f"theorem decodedWide{entry} : wideCode {mode} {full} = true := by decide +kernel",
                  f"theorem {label} (cursor stop length : BitVec 64) : wideCode {mode} {full} = true ∧",
                  f"    wideTaken {mode} cursor.toNat stop.toNat length.toNat = false ∧",
                  "    (stop.toNat ≤ length.toNat → (cursor.toNat ≤ stop.toNat ∧ 16 ≤ stop.toNat-cursor.toNat) →",
                  "      cursor.toNat+16 < 2^64 ∧ ∀ j < 16, cursor.toNat+j < length.toNat) :=",
                  f"  ⟨decodedWide{entry},wideNever _ _ _ _,sourceWideSafe _ _ _⟩"]
        rows.append(dict(caller=key,source_sites=expected,diagnostic_pcs=list(sites),theorem=label,
                         domain="All Usize offsets, ends and lengths with valid slice and ABI memory; a refused extent returns None before checked arithmetic or indexing"))
    key = "payload::read_word"
    entry,_ = functions[key]
    own = addresses[entry]
    ids=["payload::get_le#s8.overflow.1","payload::get_le#s9.bounds.1",key+"#s16.overflow.1"]
    require(list(own.values()) == ids,"changed read_word diagnostics")
    add,bounds,end=own
    exp=f"wordRoutes {entry} {words(img.read(entry,add-entry))}"
    label="readWord"+str(entry)
    lines += [f"theorem decodedReadWord{entry} : {exp} = some ({add},{bounds},{end}) := by decide +kernel",
              f"theorem {label} (cursor stop len width : Word) (a : wordEntry width stop len = true)",
              "    (ordered : cursor.toNat ≤ stop.toNat) (fits : width.toNat ≤ stop.toNat-cursor.toNat) :",
              f"    {exp} = some ({add},{bounds},{end}) ∧",
              "    (∀ r, 0 < r → r ≤ width.toNat → (cursor.toNat+(r-1)) % 2^64 = cursor.toNat+(r-1) ∧",
              "       (cursor.toNat+(r-1)) % 2^64 < len.toNat ∧ (r ≠ 1 → r-1 < r)) ∧ ¬2^64 ≤ cursor.toNat+width.toNat :=",
              f"  ⟨decodedReadWord{entry},wordLoopSafe _ _ _ _ a ordered fits⟩"]
    rows.append(dict(caller=key,source_sites=ids,diagnostic_pcs=list(own),theorem=label,
                     domain="All Usize offsets, ends and widths, valid slice memory and ABI frame. Invalid width or extent returns None; the accepted descending loop and final cursor addition are safe."))
    from flow import linkage
    key = "text::copy"
    entry,_=functions[key]
    own=addresses[entry]
    inp=[pc for pc,site in own.items() if site==key+"#s5.bounds.1"]
    out=[pc for pc,site in own.items() if site==key+"#s4.bounds.1"]
    require(len(inp)==len(out)==1 and len(own)==2,"changed text copy source fault order")
    imports={sym:pc for pc,sym in linkage(img)[0].items()}
    exp=f"copyRoutes {entry} {imports['_memcpy']} {imports['_memmove']} {words(img.read(entry,inp[0]-entry))}"
    label="copyAtEntry"+str(entry)
    lines += [f"theorem decodedCopy{entry} : {exp} = some ({out[0]},{inp[0]}) := by decide +kernel",
              f"theorem {label} (fast vector : Bool) (cursor out input count : Word) :",
              f"    {exp} = some ({out[0]},{inp[0]}) ∧",
              "    copySelection fast vector cursor.toNat out.toNat input.toNat count.toNat = firstCopy cursor.toNat out.toNat input.toNat count.toNat :=",
              f"  ⟨decodedCopy{entry},copyFromEntry _ _ _ _ _ _⟩",
              f"def copySourceOutput{entry} := sourceCopyOutput",f"def copySourceInput{entry} := sourceCopyInput"]
    rows.append(dict(caller=key,source_sites=list(own.values()),diagnostic_pcs=list(own),theorem=label,
                     domain="All Usize offsets, extents, counts and alias dispatch choices with live ABI memory; Darwin memcpy/memmove return for a valid fast-path transfer. Output fails first on a tie."))
    key = "payload::copy_bytes"
    entry,_=functions[key]
    own=addresses[entry]
    require(list(own.values())==[key+"#s5.bounds.1"],"changed copy_bytes diagnostic")
    dest,=own
    exp=f"bytesRoutes {entry} {imports['_memcpy']} {imports['_memmove']} {words(img.read(entry,dest-entry))}"
    label="copyBytesAtEntry"+str(entry)
    lines += [f"theorem decodedCopyBytes{entry} : {exp} = some {dest} := by decide +kernel",
              f"theorem {label} (fast vector : Bool) (cursor extent count : Word) : {exp} = some {dest} ∧",
              "    copySelection fast vector cursor.toNat extent.toNat count.toNat count.toNat =",
              "    (if count.toNat ≤ extent.toNat-cursor.toNat then none else some .output) :=",
              f"  ⟨decodedCopyBytes{entry},copyBytesSelection _ _ _ _ _⟩"]
    rows.append(dict(caller=key,source_sites=list(own.values()),diagnostic_pcs=[dest],theorem=label,
                     domain="All Usize output offsets, extents and input lengths with valid ABI memory, including vector and Darwin copy fast paths."))
    key="payload::read_array"
    entry,_=functions[key]
    own=addresses[entry]
    source_order=[key+"#s33.overflow.1","payload::get_le#s9.bounds.1","payload::get_le#s8.overflow.1",
                  key+"#s39.overflow.1",key+"#s40.overflow.1",key+"#s42.overflow.1",key+"#s43.bounds.1",
                  key+"#s19.overflow.1",key+"#s20.overflow.1"]
    require(list(own.values())==source_order,"changed public read_array diagnostic order")
    jumps=list(own)
    scan=words(img.read(entry,jumps[0]-entry))
    copy=words(img.read(jumps[0]+40,jumps[1]-jumps[0]-40))
    require(all(b-a==40 for a,b in zip(jumps[1:],jumps[2:])) and
            len(img._function_bytes(entry))==jumps[-1]+40-entry,"changed read_array normal code interval")
    exp=f"arrayRoutes {entry} {scan} {copy}"
    label="arrayAtEntry"+str(entry)
    lines += [f"theorem decodedArray{entry} : {exp} = some {jumps} := by decide +kernel",
              f"theorem {label} (a stop extent count : Word) (layout : BitVec 32) : {exp} = some {jumps} ∧",
              "    ¬ arrayGuardFails a stop extent count (strideOf layout) :=",
              f"  ⟨decodedArray{entry},arrayFromEntry _ _ _ _ _⟩"]
    rows.append(dict(caller=key,source_sites=source_order,diagnostic_pcs=jumps,theorem=label,
                     domain="All offsets, ends, input and output extents and source layout tags with live ABI memory. The quotient check bounds every product and sum. Both loop-register recurrences start at the ABI offset, including the modular one-byte lag at zero; malformed headers can return None early."))
    key="payload::write_array"
    entry,_=functions[key]
    own=addresses[entry]
    source_order=[key+"#s34.overflow.1","payload::put_le#s6.bounds.1",key+"#s24.overflow.1",
                  key+"#s25.overflow.1",key+"#s26.bounds.1"]
    require(list(own.values())==source_order,"changed public write_array diagnostic order")
    jumps=list(own)
    body=words(img.read(entry,jumps[0]-entry))
    dense=words(img.read(jumps[0]+40,jumps[1]-jumps[0]-40))
    require(all(b-a==40 for a,b in zip(jumps[1:],jumps[2:])) and
            len(img._function_bytes(entry))==jumps[-1]+40-entry,"changed write_array normal code interval")
    exp=f"writeRoutes {entry} {body} {dense}"
    label="writeArrayAtEntry"+str(entry)
    lines += [f"theorem decodedWriteArray{entry} : {exp} = some {jumps} := by decide +kernel",
              f"theorem {label} (a extent count : Word) (layout : BitVec 32) : {exp} = some {jumps} ∧",
              "    ¬ writeArrayFails a extent count (strideOf layout) :=",
              f"  ⟨decodedWriteArray{entry},writeArrayFromEntry _ _ _ _⟩"]
    rows.append(dict(caller=key,source_sites=source_order,diagnostic_pcs=jumps,theorem=label,
                     domain="All Usize offsets and slice extents, all layout tags and valid ABI memory. Every active iteration has room for its entire stride; both slow checked put_le branches are unreachable."))
    key = "collections::map_entry_boundaries"
    pc,fn = functions[key]
    ident = "collections::map_entry_boundaries#s14.unreachable.1"
    dest = next(a for a,s in addresses[pc].items() if s==ident)
    require(list(addresses[pc].values()) == [ident],"changed closed map diagnostic")
    code = words(img._function_bytes(pc))
    first_addr = addr_page(pc+16,code[4]) + 8*((code[5]>>10)&4095)
    data = list(img.read(first_addr,4))
    expect = [int(v["Const"]["Int"]["value"]) for v in fn["body"][0]["kind"]["Let"]["rv"]["Array"]]
    require(len(expect)==6 and data == expect[:4] and code[8] == 0x52800008 + ((expect[4]+256*expect[5])<<5),
            "closed checked map literal differs from linked constant")
    args = [code[:29],code[60:64],code[70:73],code[104:115]]
    callee,_=functions["collections::next_entry"]
    exp=f"mapRoute {pc} {first_addr} {callee} " + " ".join(map(str,args))
    label="mapFixture"+str(pc)
    lines += [f"theorem decodeMap{pc} : {exp} = some ({pc+340},{dest}) := by decide +kernel",
              f"theorem {label} : {exp} = some ({pc+340},{dest}) ∧",
              f"    mapRouteTakesFailure {expect[0]} 1 6 = false ∧ sourceMapAccepts {expect[0]} 1 6 = true :=",
              f"  ⟨decodeMap{pc},by decide +kernel⟩"]
    rows.append(dict(caller=key,source_sites=[ident],diagnostic_pcs=[dest],theorem=label,
                     domain="Closed fixture; the returning first next_entry preserves the six shared bytes, saved FP and callee-saved X20"))
    return lines,rows


REVIEWED = {
    "collections::open_map": "f5f9241c29215402d935509d9fbc93a69d69def418330ac66f19694ce647fb90",
    "collections::open_entries": "3f8f162c9860863318669fdba0f20457bf6ecd289c8141c70de91960e8940c18",
    "collections::map_entry_boundaries": "057e4acf37532c247be31400cedb655a14aa0b907b6d4821b8c1d308515e4917",
    "encoder::begin_field": "031e4d0b71dfe28094652aa57c867de6fe584ea56bae3272f86334c8a0e22181",
    "payload::length_size": "a706169871335758c07516d739462b3ec1de213eadf28e32541345f5cf2f4056",
    "payload::read_count": "99f590e5caf69a47f75e573547ce7947010215e27a9d662c56d7a22defc22a59",
    "payload::begin_field": "a99b1081687df1d512d0b7f9683985e208697156f257f2deb8d7c224ab8e0212",
    "payload::fits": "214e50472b10ce0f759a163dd6aa6924ddc057a15158a2610da765aca820a785",
    "payload::get_prefix": "bcd0160c9e5bc395f0cf96a040c68f4825ac2f4f158c5686326458069792b334",
    "payload::write_wide":"446755fb480a7cc0502deeda728967c25372f55a848476b9b3cb24af319fca80",
    "payload::read_wide":"7b8996b344dc0816a9c2d0b2157c99029da7eee7be0a756d22d1f28367e4fcab",
    "payload::put_le":"686ceb38da1d5726914f0192af67e3ba9acc02d7881d9f81880b6c303433046d",
    "payload::get_le":"d790a479833be1dfcb76328b1ef708a6bb6bdd12bfa56aeb99d4316f8ff0d381",
}

REVIEWED.update({
    "payload::array_stride": "8c717a958dd78b05079531b191d26f4f444c72f4aa956a4d3845ffefe35f0fdc",
    "simdutf8::valid_utf8": "7f15e59bc50917f1cfb62aa169869fe38bca1df901c465b913d618b30d152242",
    "frame::write_header": "16fe58d5a308c9bfd0bd0ac6a579b5ddcef17d99d2c85af3068fa76813f9c282",
    "literal::format": "4c77af1148c40d1ac85e6ed5f2857399dc554af16f8537b2f02b59fcc49fc288",
    "payload::read_word": "627c5d9b845d301412732327159fca2fae398385b793fd3e12958e246af73863",
    "payload::write_array": "e103b877cd126cf9fcce51348b7e7afdb622197ccfe1d2418ffae9ea767c3f40",
    "payload::read_array": "b18516a2c4973d7a6e3eed8ecccc68f569e54fde70db5590ae17ae5a0f2f87a7",
    "payload::scalar_width": "b2f6e8f2fcb5c494f23a456167f7ac8d0625e52458c903263bd7e750b53f9870",
    "payload::put_prefix": "6ba2f5b8826731c7a4c946fa28d840ede71b8bccedc66213cb22b5039eb524b4",
    "payload::copy_bytes": "def329b6a159d326c4469b1c996acac608dd7a207b7737f42fc7be4c789ba69d",
    "payload::put_span": "d43ceafe3e5ee7ee3638ea9855352f29c6228262c5e5042d93c57fcfefff72c8",
    "text::copy": "a0b889016ba1b0ebc975e427f192ae5fdc9fc9ad042468bf27ff6ca85c7c7922",
})


# A source operand is named by its Core local ID. A compressed loop counter is
# an equality between register values, never an assumption about a taken branch.
def live_proofs(img, core, entries, addresses, incoming):
    from faults.selection import conditional_edges
    from faults.verify import dictionaries

    functions = {name(core["fns"][fid]):(pc,core["fns"][fid]) for pc,fid in entries.items()}
    literal = next(fid for pc,fid in entries.items() if name(core["fns"][fid])=="literal::format")
    functions["private literal::format"] = (img.address(f"_mk_reuse_fn{literal}"),core["fns"][literal])
    lines,rows=[],[]
    def check(caller,owner,site,kind,a,b,gates):
        pc,fn=functions[caller]
        source=functions[owner][1]
        require(fingerprint(core,fn)==REVIEWED[name(fn)] and fingerprint(core,source)==REVIEWED[owner],
                "changed source in live checked guard")
        src=next(n["kind"] for n in dictionaries(source["body"]) if n.get("site")==site)
        if kind=="bounds":
            chk=src["BoundsCheck"]
            require(chk["place"]=={"local":a,"proj":[]} and chk["index"]=={"Copy":b}, "changed checked slice/index")
            wanted=f"decide (lengths {a} ≤ locals {b})"
        else:
            expr=src["Let"]["rv"]["Binary"]
            rhs={"Const":{"Int":{"ty":"Usize","value":"1"}}} if b is None else {"Copy":b}
            require(expr=={"op":kind,"lhs":{"Copy":a},"rhs":rhs}, "changed checked arithmetic expression")
            r="(1 : Word)" if b is None else f"(locals {b})"
            wanted=(f"coreOverflow .add (locals {a}).toNat {r}.toNat" if kind=="Add" else
                    f"decide (locals {a} < {r})")
        ident=owner+f"#s{site}."+("bounds" if kind=="bounds" else "overflow")+".1"
        dest,=[p for p,s in addresses[pc].items() if s==ident]
        direct=conditional_edges(img,pc,dest)
        if not direct:
            require(gates[0][1].startswith("carry"),"missing branch to live diagnostic")
            direct=[dest-4]
        require(len(direct)==len(gates), "changed guard count in "+ident)
        variants=[]
        for branch,(ops,tst,binds) in zip(direct,gates):
            n=len(ops)+(1 if tst.startswith("zero") else 2)
            start=branch-4*(n-1)
            require(not any(p in incoming for p in range(start+4,branch+4,4)), "jump enters a partial arithmetic expression")
            exp=f"liveGate {branch} {words(img.read(start,n*4))}"
            decoded=f"([{','.join('.'+op for op in ops)}],.{tst},{dest})"
            label="live"+str(branch)
            variables = "regs locals lengths" if kind=="bounds" else "regs locals"
            lines.extend([f"theorem decodedLive{branch} : {exp} = some {decoded} := by decide +kernel",
                          f"theorem {label} ({variables} : Nat → Word)"])
            lines.extend(f"    (h{i} : {h})" for i,h in enumerate(binds))
            lines.extend([f"    : ({exp}).map (fun g => liveTaken g.1 g.2.1 regs) = some ({wanted}) := by",
                          f"  rw [decodedLive{branch}]", "  simp only [Option.map_some,Option.some.injEq]"])
            if kind=="Add": lines.append("  rw [←sourceAddCarry]")
            reductions = ["liveTaken"] + (["regStep","assign"] if ops else []) + (["wordCompare"] if tst.startswith("compare") else [])
            lines.append("  simp [" + ",".join(reductions) + ", *]")
            lines.append("    <;> (unfold Word at *; first | (apply Bool.eq_iff_iff.mpr; simp; bv_omega) | bv_omega)")
            variants.append(dict(theorem=label,pc=branch,start=start,register_binding_predicates=binds))
        rows.append(dict(caller=caller,source_sites=[ident],diagnostic_pcs=[dest],guards=variants,
                         domain="At the decoded arithmetic/loop instructions with the listed register-to-source and counter-range bindings."))
    def bound(caller,owner,site,sl,ix,gates): check(caller,owner,site,"bounds",sl,ix,gates)
    def arith(caller,owner,site,op,a,b,*gates): check(caller,owner,site,op,a,b,gates)
    def dist(reg,ix,sl,negative=False):
        l=f"locals {ix}";n=f"lengths {sl}"
        return ([],f"zero {reg}",[f"regs {reg} = {l+' - '+n if negative else n+' - '+l}",f"{l} ≤ {n}"])
    utf="simdutf8::valid_utf8"
    bound(utf,utf,80,0,7,[dist(14,7,0)])
    arith(utf,utf,18,"Sub",2,7,([],"compare .ls 2 1",
          ["regs 2 = locals 2","locals 7 = regs 1 + 1","regs 1 < -1"]))
    arith(utf,utf,77,"Add",7,25,(["add 15 13 14"],"compare .ls 15 1",
          ["regs 13 = locals 25","regs 14 = locals 7","locals 7 = regs 1 + 1","regs 1 < -1"]))
    header="frame::write_header"
    bound(header,header,22,1,14,[([],"compare .eq 9 10",["regs 9 = lengths 1","regs 10 = locals 14","locals 14 ≤ lengths 1"])])
    bound(header,header,42,0,14,[dist(9,14,0)])
    put="payload::write_array";get="payload::read_array"
    arith(put,put,34,"Add",28,None,([],"carryImm 14 1",["regs 14 = locals 28"]))
    bound(put,"payload::put_le",6,0,8,[([],"compare .ls 8 1",["regs 8 = lengths 0","regs 1 = locals 8"]),dist(23,8,0,True)])
    arith(get,get,33,"Add",27,6,([],"carry 15 10",["regs 15 = locals 27","regs 10 = locals 6"]))
    arith(get,"payload::get_le",8,"Add",1,4,(["add 2 15 17","subImm 2 2 2"],"compare .lo 2 15",
          ["regs 15 = locals 1","regs 17 = locals 4 + 2"]))
    arith(get,get,40,"Add",1,32,(["addImm 16 15 1"],"compare .lo 16 1",
          ["regs 15 = locals 1 + locals 32 - 1","regs 1 = locals 1"]))
    arith(get,get,42,"Add",33,34,(["add 17 10 15"],"compare .lo 17 16",
          ["regs 15 = locals 33 - 1","regs 16 = locals 33","regs 10 = locals 34 + 1"]))
    putpre="payload::put_prefix"
    bound(putpre,putpre,19,0,13,[([],"compare .eq 10 1",["regs 10 = lengths 0","regs 1 = locals 13","locals 13 ≤ lengths 0"])])
    bound("payload::put_span","payload::copy_bytes",5,0,6,[dist(10,6,0,True)])
    bound("text::copy","text::copy",5,2,4,[dist(11,4,2)])
    arith("private literal::format","literal::format",36,"Add",27,28,
          (["addImm 24 22 1","add 19 21 24"],"compare .ls 19 22",
           ["regs 21 = locals 28","locals 27 = regs 22 + 1","regs 22 < -1"]))
    return lines,rows
