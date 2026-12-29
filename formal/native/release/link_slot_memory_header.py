"""Replay the linked header, bounded decoder and frame-writer footprint projections."""
import argparse
from dataclasses import replace
import struct
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import audit_module, encoded, run_checker, verify_frame as verify
from core_expr import Terms, boolean, num, typename
from macho import linkage, words
from frame_write import PathProof, Sample, bind as bind_frame, generate as frame_paths
from header_write import Header, bind
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack, Word, lit
from release.acyclic_progress import compile_module, get_report
from release.link_slot_memory import proposed_kind
from frame_read import Reader, Sample as ReaderSample
from release.checksum_domains import lean


PACKAGE = HERE / "term_projection"
MODEL = (PACKAGE / "header.lean.inc").read_text()
ANY_ORDER = (PACKAGE / "any_order.lean.inc").read_text()


def project(mode, data):
    return run_checker("release/term_projection", ["header-" + mode], [encoded(data)])


def trace_data(mode, state, roots, **details):
    terms = state.terms
    require(not terms.memory and not terms.extra_memories, "unexpected symbolic header memory")
    return dict(template=(PACKAGE / f"header_{mode}.lean.inc").read_text(),
                vars=list(terms.vars), widths=list(terms.vars.values()),
                lines=[[v.name, v.width, expr] for v, expr in terms.lines],
                roots=roots, **details)


class HeaderWindows(Header):
    """Record effective addresses from the ordinary symbolic execution and its two callees."""

    def __init__(self, image, callee, imports, padded):
        super().__init__(image, callee, imports, padded)
        self.windows = []
        self.private = []

    def summarize_block(self, symbol, pc, code):
        self.pc = self.image.address(symbol) + 4 * pc
        return super().summarize_block(symbol, pc, code)

    def access(self, addr, size, value=None):
        if value is not None:
            if isinstance(addr, Stack):
                self.private.append((self.pc, addr.offset, size))
            else:
                self.windows.append((self.pc, 'store', addr.term, lit(size).term))
        return super().access(addr, size, value)

    def call(self, dest):
        if dest == self.callee:
            desc = self.reg[0]
            require(isinstance(desc, Stack), 'write_word needs a local slice descriptor')
            begin = self.op(self.access(desc, 8), '+', self.reg[1])
            self.windows.append((self.pc, 'frame::write_word', begin.term, lit(8).term))
        elif self.imports.get(dest) == '_bzero':
            self.windows.append((self.pc, 'bzero', self.reg[0].term, self.reg[1].term))
        super().call(dest)


def conjunction(state, predicates):
    result = boolean(True)
    for p in predicates:
        result = state.terms.both(result, p)
    return result


def prove(state, symbol, out, name):
    # The existing executor logs each reached branch predicate and checks both source and
    # machine return values. The footprint theorem checks these predicates again.
    state.claim(symbol)
    accepted = conjunction(state, (w.term for w in state.domain))
    branches = conjunction(state, state.goals)
    data = trace_data("slots", state, [accepted.name, branches.name],
                      padded=name == "HeaderSlotPadded", model=MODEL,
                      windows=[[a.name, width.name] for _, _, a, width in state.windows])
    source = project("slots", data).decode()
    module = name + "Candidate"
    verify(out, module, name + ".checked", source, namespace_audit=True)
    return {
        'module': module,
        'proof_source_sha256': sha((out / (module + '.lean')).read_bytes()),
        'replayed_lrat_sha256': sha((out / 'refutation.lrat').read_bytes()),
        'reached_pcs': sorted(state.image.address(sym) + 4 * i for sym, i in state.seen),
        'public_writes': [{'pc': pc, 'kind': kind} for pc, kind, _, _ in state.windows],
        'stack_writes': sorted(set(state.private)),
    }


def stores(start, code, visits, writes, *, bounded):
    static = [start + 4 * i for i, w in enumerate(code) if proposed_kind(w) == "indirect"]
    doc = dict(bounded=bounded, start=start, length=len(code), static=static,
               visits=sorted(visits), writes=sorted(writes))
    return json.loads(project("stores", doc))


def run(image, corepath, out):
    out = out.resolve()
    raw = corepath.read_bytes()
    sym, callee = bind(image, json.loads(raw))
    imports, _ = linkage(image)
    start, body = image.symbol(sym)
    code = words(body)
    paths = {}
    reached, writes = set(), set()
    for padded, trace in [(False, 'Plain'), (True, 'Padded')]:
        state = HeaderWindows(image, callee, imports, padded)
        proof = prove(state, sym, out / trace, 'HeaderSlot' + trace)
        paths[trace] = proof
        reached.update(proof['reached_pcs'])
        writes.update(p for p, kind, _, _ in state.windows if kind == 'store')
    inventory = stores(start, code, reached, writes, bounded=False)
    receipt = dict(image_sha256=sha(image.data), core_sha256=sha(raw), paths=paths, **inventory,
                   preconditions=['40 ≤ start ≤ capacity, 16-byte schema, disjoint valid slices',
                                  'layout is the declared enum, payload ≤ 64 MiB, nonwrapping slices',
                                  'caller writable output loan separated from the live 8-byte saved LR slot'],
                   callee_effects=['frame::write_word writes its 8-byte output field', 'Darwin bzero writes its requested range'])
    write_json(out / 'link-slot-header.json', receipt)
    return receipt


class Bounded(Reader):
    """Read the same two descriptors and bind both u64 fields to eight actual wire bytes."""
    nested_symbols=()

    def __init__(self,image,ids,terms,sample,maximum):
        super().__init__(image,ids,terms,"inspect_header",sample)
        self.maximum=Word(terms.var("maximum",64),maximum)
        self.reg[2]=self.maximum
        for start,value in [(23,sample.size),(31,sample.crc)]:
            for j in range(8):
                self.bytes[start+j]=Word(terms.var(f"wire{start+j}",8),value>>(8*j)&255)
        def field(start):
            value=lit(0)
            for j in range(8):
                cell=self.resize(self.bytes[start+j],64)
                value=self.op(value,"|||",self.op(cell,"<<<",lit(8*j))) if j else cell
            return value
        self.size,self.crc=field(23),field(31)
        def byte(i,b):
            return self.op(self.resize(self.bytes[i],64),"==",lit(b))
        magic=dict(enumerate(b"NRT0\0"))
        good=[self.op(self.cap,">=",lit(40)),self.op(self.schema_len,"==",lit(16))]
        good += [byte(i,b) for i,b in {**magic,22:0}.items()]
        flags=self.op(byte(39,0),"||",byte(39,2))
        good.append(self.op(self.op(byte(5,0),"&&",flags),"||",self.op(byte(5,1),"&&",byte(39,0))))
        good.extend(self.op(self.bytes[6+i],"==",self.schema_bytes[i]) for i in range(16))
        good.append(self.op(self.size,"<=",self.maximum))
        self.ok=good[0]
        for condition in good[1:]:
            self.ok=self.op(self.ok,"&&",condition)
        self.calls=[]

    def op(self,a,k,b):
        if k=="<<<":
            return Word(self.terms.op(a.term,k,b.term),a.sample<<b.sample & ((1<<a.term.width)-1))
        return super().op(a,k,b)

    def summarize_block(self,symbol,pc,code):
        self.at_word=pc
        return super().summarize_block(symbol,pc,code)

    def call(self,dest):
        require(dest==self.ids["read_word"],"unexpected bounded-header callee")
        self.calls.append((self.at_word,self.reg[1].sample))
        return super().call(dest)


def binding(image,core):
    names=("inspect_header","inspect_header_bounded","read_word")
    rows=[f for f in core["fns"] if f["name"]["module"]=="frame" and f["name"]["name"] in names]
    layouts=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
             ("Layout","Option","Header") for k in ("Struct","Enum"))]
    digest=sha(json.dumps([rows,layouts],sort_keys=True,separators=(",",":")).encode())
    require(digest=="8f5ca0a4cc74bd17ce9dabc3b9a0bdda014726fbcc1a3dcb47ac20675f4c81a9",
            "review signed bounded-header contract or data layout")
    entries=image.core_entries(core)
    selected={f["name"]["name"]:(i,*entries[i]) for i,f in enumerate(core["fns"]) if f in rows}
    require(set(selected)==set(names),"missing header entries")
    return selected,digest


def bounded_cases():
    base_sample=ReaderSample(size=3)
    cases=[(base_sample,3),(base_sample,2),(replace(base_sample,size=0),0),
           (replace(base_sample,size=2**64-1),2**64-1),(replace(base_sample,cap=39),3),
           (replace(base_sample,schema_len=8),3)]
    cases.extend((replace(base_sample,bad=i),3) for i in (0,1,2,3,4,22))
    cases.extend((replace(base_sample,mismatch=i),3) for i in range(16))
    cases.extend((replace(base_sample,minor=m,flags=f),3) for m,f in [(0,1),(0,2),(1,0),(1,2),(2,0)])
    return cases


def reader_trace(image,entries):
    terms=Terms(); seen=set(); paths=set(); calls=set()
    cover,claims=boolean(False),boolean(True)
    ids={k:v[1] for k,v in entries.items()}
    i,_,_=entries["inspect_header_bounded"]
    symbol=f"_mk_fn{i}"
    for sample,maximum in bounded_cases():
        trace=Bounded(image,ids,terms,sample,maximum)
        pred,holds,domain=trace.result(symbol)
        paths.add(pred);seen.update(trace.seen);calls.update(trace.calls)
        cover=terms.either(cover,pred)
        claims=terms.both(claims,terms.either(terms.no(pred),holds))
    require(all(name == symbol for name,_ in seen) and calls, "bounded header left its body")
    conclusion=terms.either(terms.no(domain),terms.both(cover,claims))
    return dict(binders=terms.binders(), conclusion=conclusion.name,
                lines=[[v.name,typename(v.width),rhs] for v,rhs in terms.lines],
                seen=sorted(i for _,i in seen), calls=sorted(calls), guards=len(paths))


def equality_control(image,entries,pc):
    fid,base,body=entries["inspect_header_bounded"]
    ix=(pc-base)//4
    original=words(body)[ix]
    require(original%16==9,"expected B.LS inclusive maximum check")
    bad=(original & ~15)|3
    changed=bytearray(body)
    struct.pack_into("<I",changed,ix*4,bad)
    symbol=f"_mk_fn{fid}"
    class Mutant:
        def symbol(self,key):
            require(key==symbol,"unrelated header mutation target")
            return base,bytes(changed)
    ids={k:v[1] for k,v in entries.items()}
    tags=[]
    for candidate in (image,Mutant()):
        trace=Bounded(candidate,ids,Terms(),ReaderSample(size=3),3)
        trace.trace(symbol)
        tags.append(trace.result_bytes[0].sample)
    require(tags==[1,0],"equality mutation did not change the native return tag")
    return {"pc":pc,"word":original,"replacement":bad,"size":3,"maximum":3,"returned_tags":tags}


def streaming(image, core, out, bounds):
    """Check the bounded streaming decoder and the default header wrapper."""
    out,bounds = out.resolve(),bounds.resolve()
    entries,bound = binding(image,core)
    ranks = get_report(bounds,"bounds.json",sha(image.data))["transitive"]
    require(ranks["source_sha256"] == sha((bounds/"Transitive.lean").read_bytes()),
            "changed linked transitive ranks")
    data = reader_trace(image,entries)
    _,start,body = entries["inspect_header_bounded"]
    data["control"] = equality_control(image,entries,start+4*(data["calls"][0][0]+2))
    data["entries"] = [[name,fid,pc,ranks["entry_bounds"]["frame::"+name]]
                       for name,(fid,pc,_) in entries.items()]
    pkg = HERE/"frame_paths"
    templates = [HERE/"streaming_header.lean.inc",pkg/"Bounded.lean.inc",pkg/"Finishes.lean.inc",pkg/"Refines.lean.inc"]
    text,source,report = json.loads(run_checker("release/frame_paths",["bounded"],
        [encoded(data),body,entries["inspect_header"][2],entries["read_word"][2]],trailing=templates))
    sat = out/"refinement"
    verify(sat,"StreamHeaderFields","streamedHeaderRefines",text)
    lean(out,"StreamingHeader",source,paths=[bounds])
    report["helper_calls"] = [tuple(site) for site in report["helper_calls"]]
    report.update(image_sha256=sha(image.data),core_binding_sha256=bound,source_sha256=sha(source.encode()),
                  functional_obligation_sha256=sha((sat/"StreamHeaderFields.lean").read_bytes()),
                  cnf_sha256=sha((sat/"problem.cnf").read_bytes()),lrat_sha256=sha((sat/"refutation.lrat").read_bytes()),
                  input_limit="arbitrary u64 inclusive maximum",wrapper_limit=67108864,
                  header_bytes=40,mutation=data["control"],
                domain="two valid initialized slice descriptors, readable immutable input/schema spans and disjoint aligned 32-byte indirect Option<Header> result, valid private stack",
                claim="all 32 ABI result bytes, exact typed fields and wire acceptance, including arbitrary size/checksum octets, malformed inputs and inclusive bound")
    write_json(out/"streaming-header.json",report)
    return report


class ResultWrites(Bounded):
    def __init__(self, *args):
        super().__init__(*args)
        self.windows = []

    def access(self, addr, size, value=None):
        if value is not None and not isinstance(addr, Stack):
            self.windows.append((self.at_word, addr.term, size))
        return super().access(addr, size, value)


def run_result(image, corepath, out):
    out = out.resolve()
    raw = corepath.read_bytes()
    entries, binding_hash = binding(image, json.loads(raw))
    ids = {name: row[1] for name, row in entries.items()}
    index, start, data = entries['inspect_header_bounded']
    symbol = f'_mk_fn{index}'
    terms = Terms()
    paths, seen, reached, windows = set(), set(), set(), set()
    cover = boolean(False)
    facts = boolean(True)
    for sample, cap in bounded_cases():
        trace = ResultWrites(image, ids, terms, sample, cap)
        selected, correct, domain = trace.result(symbol)
        paths.add(selected)
        seen.update(trace.seen)
        for i, addr, width in trace.windows:
            reached.add(start + 4 * i)
            windows.add((addr, width))
        cover = terms.either(cover, selected)
        facts = terms.both(facts, terms.either(terms.no(selected), correct))

    require(all(sym == symbol for sym, _ in seen), "bounded header left its body")
    inventory = stores(start, words(data), [start + 4 * i for _, i in seen], reached, bounded=True)
    result = trace.dst.term
    no_wrap = terms.op(result, '<=', num(2**64 - 1 - 32, 64))
    domain = terms.both(domain, no_wrap)
    guarded = terms.both(cover, facts)
    windows = sorted((a.name, n) for a, n in windows)
    doc = trace_data("result", trace, [domain.name, guarded.name, *(a for a, _ in windows)],
                     windows=windows, model=MODEL, any_order=ANY_ORDER)
    source = project("result", doc).decode()
    module = "BoundedHeaderSlotCandidate"
    verify(out, module, "BoundedHeaderSlot.checked", source, namespace_audit=True)
    receipt = dict(image_sha256=sha(image.data), core_sha256=sha(raw), core_binding_sha256=binding_hash,
                   module_sha256=sha((out / (module + '.lean')).read_bytes()),
                   lrat_sha256=sha((out / 'refutation.lrat').read_bytes()),
                   symbolic_paths=len(paths), **inventory,
                   writable_result_size=32, precondition='nonwrapping 32-byte exclusive result and immutable input slices')
    write_json(out / 'link-slot-header-result.json', receipt)
    return receipt


class TraceHeader(Header):
    def __init__(self, image, callee, imports, padded):
        super().__init__(image, callee, imports, padded)
        self.visits = []
        self.predicates = []
        self.word_sites = []

    def summarize_block(self, symbol, pc, code):
        self.visits.append(self.image.address(symbol) + 4 * pc)
        return super().summarize_block(symbol, pc, code)

    def branch(self, condition):
        self.predicates.append((self.visits[-1], condition))
        return super().branch(condition)

    def call(self, target):
        if target == self.callee:
            self.word_sites.append(self.visits[-1])
        super().call(target)


def guard_input(state, padded):
    domain = conjunction(state, (item.term for item in state.domain))
    return trace_data("guards", state, [domain.name], padded=padded,
                      predicates=[[pc, guard.term.name, bool(guard.sample)]
                                  for pc, guard in state.predicates])


def progress(image, core, out, control):
    out, control = out.resolve(), control.resolve()
    out.mkdir(parents=True, exist_ok=True)
    symbol, callee = bind(image, core)
    start, code = image.symbol(symbol)
    checksum = sha(image.data)
    ranks = get_report(control, "bounds.json", checksum)["transitive"]
    require(sha((control / "Transitive.lean").read_bytes()) == ranks["source_sha256"],
            "transitive proof changed")
    imports, _ = linkage(image)
    bzero, = [pc for pc, name in imports.items() if name == "_bzero"]
    sources, paths, guard_paths = {}, [], []
    for padded, label in ((False, "Plain"), (True, "Padded")):
        state = TraceHeader(image, callee, imports, padded)
        state.claim(symbol)
        source, binders, arguments = json.loads(project("guards", guard_input(state, padded)))
        module = "HeaderGuards" + label
        folder = out / label
        verify(folder, module, module + ".guards", source, namespace_audit=True)
        sources[label] = {f: sha((folder / f).read_bytes())
                          for f in (module + ".lean", "problem.cnf", "refutation.lrat")}
        guard_paths.append(folder)
        paths.append(dict(padded=padded, visits=state.visits, word_sites=state.word_sites,
                          binders=binders, arguments=arguments))

    doc = dict(start=start, code=words(code), callee=callee, bzero=bzero, paths=paths,
               bound=ranks["entry_bounds"]["frame::write_word"],
               template=(PACKAGE / "header_progress.lean.inc").read_text(),
               entry=(PACKAGE / "header_entry.lean.inc").read_text().rstrip("\n"),
               model=(HERE / "header_progress.lean.inc").read_text())
    source, entries = json.loads(project("progress", doc))
    proof = compile_module(out, "HeaderProgress", source, [out, control, *guard_paths])
    report = dict(image_sha256=checksum, entries=entries, proof_sha256=proof, guard_proofs=sources,
                  domain="valid disjoint output and 16-byte schema, 40 <= start <= capacity, "
                         "legal Layout and payload <= 64 MiB, valid private stack and returning Darwin bzero")
    write_json(out / "header-progress.json", report)
    return report


class WriterWindows(PathProof):
    def __init__(self,*args):
        super().__init__(*args)
        self.windows=[]

    def summarize_block(self,symbol,pc,code):
        self.store_pc=self.image.address(symbol)+4*pc
        return super().summarize_block(symbol,pc,code)

    def call(self,dest):
        if dest==self.ids['write_header'] or dest==self.ids['write_word']:
            desc=self.reg[0]
            require(isinstance(desc,Stack),'missing private output descriptor')
            base=self.access(desc,8)
            if dest==self.ids['write_header']:
                ptr,width=base,self.reg[3]
                name='frame::write_header'
            else:
                ptr,width=self.op(base,'+',self.reg[1]),lit(8)
                name='frame::write_word'
        else:
            require(dest==self.ids['crc'],'wrong frame-copy callee')
            ptr,width=self.reg[0],self.reg[2]
            name='crc64_xz_copy'
        self.windows.append((self.store_pc,name,ptr.term,width.term))
        super().call(dest)


def frame_slots(image,corepath,out):
    out=out.resolve()
    raw=corepath.read_bytes()
    funcs,ids=bind_frame(image,json.loads(raw))
    symbol=funcs['write_frame']
    start,body=image.symbol(symbol)
    terms=Terms()
    cover,good=boolean(False),boolean(True)
    seen,paths,events=set(),set(),set()
    # The same source partition used by frame_write.generate, checked against it below.
    cases=[Sample(),Sample(length=40),Sample(length=0),Sample(length=120),Sample(cap=20),
           Sample(length=125829120,cap=134217728,src=134217728),Sample(schema=9),
           Sample(src=3),Sample(length=80,src=100),Sample(align=3),Sample(align=3,length=100000000)]
    for case in cases:
        path=WriterWindows(image,ids,terms,'write_frame',case)
        selected,holds=path.result(symbol)
        cover=terms.either(cover,selected)
        good=terms.both(good,terms.either(terms.no(selected),holds))
        seen.update(path.seen)
        paths.add(selected)
        events.update((pc,name,selected,addr,width) for pc,name,addr,width in path.windows)
    domain=path.conjunction(v.term for v in path.domain)
    facts=terms.both(cover,good)
    _,ordinary_words,ordinary_paths=frame_paths(image,symbol,ids,'write_frame')
    data = trace_data("frame", path, [domain.name, facts.name], model=MODEL, any_order=ANY_ORDER,
                      start=start, words=len(body)//4, expected=[ordinary_words, ordinary_paths],
                      paths=[s.name for s in paths],
                      reached=sorted(image.address(sym)+4*i for sym, i in seen),
                      indirect=[start+4*i for i, w in enumerate(words(body)) if proposed_kind(w)=='indirect'],
                      events=[[pc, name, s.name, a.name, w.name] for pc, name, s, a, w in events])
    source, rows = json.loads(project("frame", data))
    module = 'FrameWriterSlotCandidate'
    audit_module(out, 'SliceDistance')
    verify(out, module, 'FrameWriterSlot.checked', source, namespace_audit=True)
    report = dict(image_sha256=sha(image.data), core_sha256=sha(raw),
                  source_sha256=sha((out/(module+'.lean')).read_bytes()),
                  lrat_sha256=sha((out/'refutation.lrat').read_bytes()), **rows)
    write_json(out/'link-slot-frame-writer.json', report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--frame", action="store_true", help="check write windows of the complete frame writer")
    mode.add_argument("--streaming", type=Path, metavar="BOUNDS", help="check the streaming header and wrapper")
    mode.add_argument("--result", action="store_true", help="check the bounded decoder result")
    mode.add_argument("--progress", type=Path, metavar="CONTROL", help="check both writer paths")
    for arg in ("image", "core", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    image = Image(args.image)
    if args.frame:
        report = frame_slots(image, args.core, args.out)
        print(report['reachable_words'], report['symbolic_paths'], len(report['indirect_store_pcs']))
    elif args.streaming:
        print(streaming(image, json.loads(args.core.read_bytes()), args.out, args.streaming))
    elif args.result:
        result = run_result(image, args.core, args.out)
        print(result["instructions"], result["symbolic_paths"], len(result["indirect_store_pcs"]))
    elif args.progress:
        result = progress(image, json.loads(args.core.read_bytes()), args.out, args.progress)
        print(result["entries"])
    else:
        result = run(image, args.core, args.out)
        print(len(result["indirect_store_pcs"]), len(result["reached_indirect_stores"]),
              len(result["unreachable_on_source_domain"]))
