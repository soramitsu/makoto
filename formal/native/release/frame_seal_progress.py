"""Compose every native return path of the public frame reader and writers with its actual header, word and CRC callees."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import frame_read
import frame_closed
from frame_closed import scalar
from utf8 import Routine
import frame_write
import header_write
from core_expr import Terms, boolean, typename
from core_binding import replay as replay_lrat, audit_module, encoded, run_checker
from macho import linkage, signed, words
from prepared_frame import Stack, Word, lit
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report, scan_claims
from release.checksum_domains import HELPER, Sites, Reader, Writer, cases, lean
from release.link_slot_memory_header import Bounded, binding as bounded_binding, bounded_cases


class Handoffs(Sites):
    def call(self, dest):
        if self.externals.get(dest) == "_bzero":
            require(isinstance(self,Header), "unexpected public frame zero fill")
            offset = lit(40)
            self.eq(self.reg[0], self.op(self.out,"+",offset))
            self.eq(self.reg[1], self.op(self.start,"-",offset))
            for cond in (self.op(offset,"<=",self.start), self.op(self.start,"<=",self.cap)):
                self.goals.append(cond.term)
            self.memory[self.current_pc] = dest
        name = self.names.get(dest)
        if name in {"write_header", "write_word", "inspect_header", "inspect_header_bounded", "read_word"}:
            regs = [0] if name in {"write_word", "read_word"} else [0, 1]
            slots = []
            for r in regs:
                ptr = self.reg[r]
                if isinstance(ptr, Stack):
                    slots.append((ptr.offset, 16))
                else:
                    # The caller may forward its original immutable descriptor.
                    require(isinstance(self, frame_read.Reader), "untracked external descriptor")
                    self.eq(ptr, self.schema_desc if r == 1 else self.in_desc)
            if name in {"inspect_header", "inspect_header_bounded"}:
                result = self.reg[8]
                require(isinstance(result, Stack), "header result not in the private frame")
                slots.append((result.offset, 32))
            for offset, size in slots:
                require(self.sp.offset <= offset and offset + size <= 0 and offset % 8 == 0,
                        "unaligned or incomplete private descriptor")
            for index, (off, size) in enumerate(slots):
                require(all(off+size <= other or other+n <= off for other,n in slots[index+1:]),
                        "overlapping private ABI records")
            if name in {"write_word", "read_word"}:
                at = self.reg[1]
                self.goals.extend((self.op(at, "<=", self.cap).term,
                                   self.op(lit(8), "<=", self.op(self.cap, "-", at)).term))
            expected = name, -self.sp.offset, tuple(slots)
            require(self.sites.setdefault(self.current_pc, expected) == expected, "ambiguous frame at call")
        super().call(dest)


class Header(Handoffs, header_write.Header):
    pass


class DomainReader(Handoffs, frame_read.Reader):
    pass


class BoundedReader(Handoffs, Bounded):
    pass


class DomainWriter(Handoffs, frame_write.PathProof):
    pass


def inspection_cases():
    s = frame_read.Sample
    return [s(), s(cap=0), s(schema_len=8), s(size=100000000),
            *(s(bad=i) for i in (0,1,2,3,4,22)), *(s(mismatch=i) for i in range(16)),
            *(s(minor=m, flags=f) for m,f in [(0,1),(0,2),(1,0),(1,2),(2,0)])]


def public_domains(image, core, out, previous=None):
    """Check the public frame transfers and all six caller-domain proofs."""
    out = out.resolve()
    previous = previous.resolve() if previous else None
    imports, _ = linkage(image)
    public = {pc: core["fns"][i]["name"]["name"] for i,(pc,_) in image.core_entries(core).items()
              if core["fns"][i]["name"]["module"] == "frame"}
    data = dict(entries=sorted(public.items()), imports=sorted(imports.items()), wrapper=0, bodies=[])
    code = bytearray()
    inspection = "inspect_header"
    if "inspect_header_bounded" in public.values():
        inspection = "inspect_header_bounded"
        entries, _ = bounded_binding(image, core)
        _, _, wrapper = entries["inspect_header"]
        data["wrapper"] = len(wrapper)
        code.extend(wrapper)
    statements, groups = [], []
    for name in ("write_header",inspection,"seal_frame","open_frame","write_frame"):
        sites, memory, path_words = {}, {}, set()
        if name == "write_header":
            symbol, callee = header_write.bind(image,core)
            for padded in (False,True):
                state = Header(image,callee,imports,padded)
                state.sites, state.names, state.memory, state.externals = sites, public, memory, imports
                statements.append(state.claim(symbol))
                groups.append((name,"padded" if padded else "plain"))
                path_words.update(state.seen)
        else:
            reader = name in {"open_frame", inspection}
            symbols, ids = (frame_read if reader else frame_write).bind(image, core)
            cover, claims = boolean(False), boolean(True)
            terms = Terms()
            if name == "inspect_header_bounded":
                states = (BoundedReader(image, ids, terms, sample, maximum) for sample,maximum in bounded_cases())
            else:
                samples = inspection_cases() if name == "inspect_header" else cases(name)
                states = ((DomainReader if reader else DomainWriter)(image, ids, terms, name, sample) for sample in samples)
            for state in states:
                state.sites, state.names, state.memory, state.externals = sites, public, memory, imports
                if reader:
                    selected, holds, domain = state.result(symbols[name])
                else:
                    selected, holds = state.result(symbols[name])
                    domain = state.conjunction(item.term for item in state.domain)
                path_words.update(state.seen)
                cover = terms.either(cover, selected)
                claims = terms.both(claims, terms.either(terms.no(selected), holds))
            prop = terms.either(terms.no(domain), terms.both(cover, claims))
            tactic = "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})"
            statements.append(terms.theorem("calls", prop, tactic))
            groups.append((name,"calls"))
        start, = (addr for addr, fn in public.items() if fn == name)
        symbol, body = image.function(start)
        code.extend(body)
        data["bodies"].append(dict(name=name, start=start, size=len(body),
                                   sites=[[pc,*site] for pc,site in sorted(sites.items())],
                                   memory=sorted(memory.items()),
                                   seen=sorted(i for sym,i in path_words if sym == symbol)))
    pkg = HERE/"frame_paths"
    templates = [pkg/"Forwarded.lean.inc", HERE/"streaming_header.lean.inc",
                 pkg/"Calls.lean.inc", HERE.parent/"core_axioms.lean.inc"]
    forward,modules,rows,import_rows = json.loads(run_checker("release/frame_paths",["handoff"],
        [encoded(data), code, encoded(statements)], trailing=templates))
    require(bool(forward) == bool(data["wrapper"]), "missing default header proof")
    if forward:
        lean(out/"default-header", "Flow", (HERE.parent/"Flow.lean").read_text())
        lean(out/"default-header", "ForwardedHeader", forward)
    for (name,group),source in zip(groups,modules,strict=True):
        chunk = out/name/group
        if name == "write_frame":
            audit_module(chunk, "SliceDistance")
        if name == "open_frame":
            audit_module(chunk, "FramePadding")
        lean(chunk, "FrameCalls", source, sat=True, previous=previous/name/group if previous else None)
    for row in rows:
        if "frame_bytes" in row and "forwarded_registers" not in row:
            row["private_records"] = tuple(map(tuple,row["private_records"]))
    mutations = header_write.mutations(image, core)
    result = {"mutation_controls": mutations, "image_sha256": sha(image.data), "domain": "valid disjoint caller loans and private Darwin stack",
              "sites": rows, "memory_imports": import_rows}
    write_json(out/"domains.json",result)
    return result


class FrameWriter(Handoffs, Writer):
    def summarize_block(self, symbol, pc, code):
        address = self.image.address(symbol) + 4*pc
        self.visited.append(address)
        resume = super().summarize_block(symbol, pc, code)
        if resume is not None:
            # The existing distance lift decodes SUB/SUBS/CSEL/CMP/B.HS and
            # checks the live source, destination and count against the loans.
            require(self.copy and code[pc] == 0xcb0002a8 and
                    resume == pc+4+signed((code[pc+4] >> 5) % 2**19,19),
                    'unexpected summarized frame-writer branch')
            dest = self.op(self.out, '+', self.start)
            forward, backward = self.op(dest, '-', self.src), self.op(self.src, '-', dest)
            higher = self.op(dest, '>', self.src)
            distance = Word(self.terms.select(higher.term,forward.term,backward.term),
                            forward.sample if higher.sample else backward.sample)
            self.visited.extend(address + 4*j for j in range(1,5))
            require(self.branch(self.op(self.size,'<=',distance)), 'copy-distance branch witness')
        return resume

    def branch(self, condition):
        self.decisions.append((self.visited[-1], condition))
        return super().branch(condition)

    def call(self, dest):
        self.transfers.append((self.visited[-1], dest))
        return super().call(dest)


def sequence(items):
    return '['+','.join(items)+']'


def traces(image, core, name):
    symbols, ids = frame_write.bind(image, core)
    terms, paths = Terms(), {}
    for sample in cases(name):
        state = FrameWriter(image, ids, terms, name, sample)
        state.copy, state.observed = name == 'write_frame', set()
        state.externals, _ = linkage(image)
        state.names = {v:k for k,v in ids.items()}
        state.sites, state.memory = {}, {}
        state.visited, state.decisions, state.transfers = [], [], []
        _, facts = state.result(symbols[name])
        key = tuple((pc,bool(c.sample)) for pc,c in state.decisions)
        calls = tuple(state.transfers)
        row = (tuple((pc,c.term.name) for pc,c in state.decisions), facts.name, calls, len(state.visited))
        require(paths.setdefault(key,row) == row, 'ambiguous public frame execution')
    addr, raw = image.symbol(symbols[name])
    domain = state.conjunction(x.term for x in state.domain)
    return terms, addr, raw, ids, paths, domain.name, state.start.term.name, state.size.term.name


def run(image, core, out, header, control, crc, *, name='seal_frame', replay=None):
    out, header, control, crc = (p.resolve() for p in (out,header,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    require(name in ('seal_frame','write_frame'), 'unknown public writer')
    copy = name == 'write_frame'
    paths_module, module = ('WritePaths','WriteFrame') if copy else ('SealPaths','SealFrame')
    digest = sha(image.data)
    h = get_report(header,'header-progress.json',digest)
    c = get_report(crc,'progress.json',digest)
    t, start, raw, ids, paths, domain, offset, size = traces(image,core,name)
    require(h['entries']['frame::write_header']['pc'] == ids['write_header'] and c['address'] == ids['crc']
            and c['helper'] == '_mk_crc64_xz_copy', 'wrong seal-frame callee')
    require(sha((header/'HeaderProgress.lean').read_bytes()) == h['proof_sha256']
            and sha((crc/'Crc64Progress.lean').read_bytes()) == c['obligation_sha256'],
            'stale seal-frame callee proof')
    for label in ('Plain', 'Padded'):
        folder = header / label
        expected = h['guard_proofs'][label]
        require(set(expected) == {f'HeaderGuards{label}.lean', 'problem.cnf', 'refutation.lrat'}
                and all(sha((folder / name).read_bytes()) == value for name, value in expected.items()),
                'header guard source or LRAT evidence changed')
        replay_lrat(folder / 'problem.cnf', folder / 'refutation.lrat')
    deps = [out,header,header/'Plain',header/'Padded',control,crc]
    data = dict(name=name,start=start,domain=domain,offset=offset,size=size,
                args=' '.join(t.vars),bind=t.binders(),
                lines=[(x.name,typename(x.width),rhs) for x,rhs in t.lines],
                targets=sorted((addr,k) for k,addr in ids.items() if k in ('crc','write_header','write_word')),
                paths=[[fixed,*row] for fixed,row in paths.items()])
    models = [HERE/'frame_paths'/(part+'.lean.inc') for part in ('Partition','NativeWriter','Done','ApplyHeader')]
    models.extend([HERE.parent/'core_axioms.lean.inc',HERE/'frame_seal_progress.lean.inc'])
    partition,source,records = json.loads(run_checker('release/frame_paths',['writers'],[encoded(data),raw],trailing=models))
    for record in records:
        record['guards'] = list(map(tuple,record['guards']))
        record['calls'] = list(map(tuple,record['calls']))
    loans = out/'arguments'
    if copy:
        audit_module(loans,'SliceDistance')
    lean(loans,paths_module,partition,sat=True,paths=deps,previous=replay.resolve() if replay else None)
    proof = compile_module(out,module,source,[*deps,loans])
    result = {'image_sha256':digest,'entry':'frame::'+name,'pc':start,'theorem':module+'.nativeReturns',
              'paths':records,'proof_sha256':proof,'partition_sha256':sha((loans/(paths_module+'.lean')).read_bytes()),
              'domain':'valid disjoint Darwin loans, legal Layout, private stack, returning libc and AArch64 PMULL'}
    write_json(out/('frame-write-progress.json' if copy else 'frame-seal-progress.json'),result)
    return result


class OpenReader(Handoffs, Reader):
    pass


def reader_loans(image, core):
    symbols,ids = frame_read.bind(image,core)
    start,raw = image.symbol(symbols['open_frame'])
    inspected = 'inspect_header_bounded' if 'inspect_header_bounded' in ids else 'inspect_header'
    t = Terms()
    cover, holds = boolean(False), boolean(True)
    sites, crc = {}, set()
    for sample in cases('open_frame'):
        st = OpenReader(image, ids, t, 'open_frame', sample)
        st.externals, _ = linkage(image)
        st.copy, st.observed, st.sites, st.memory = False, crc, sites, {}
        st.names = {addr:name for name,addr in ids.items()}
        path, result, domain = st.result(symbols['open_frame'])
        cover = t.either(cover,path)
        holds = t.both(holds,t.either(t.no(path),result))
    require(len(sites)==len(crc)==1 and next(iter(sites.values()))[0]==inspected, 'unexpected reader handoffs')
    claim = t.either(t.no(domain),t.both(cover,holds))
    tactic = 'bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})'
    theorem = t.theorem('openReaderLoans',claim,tactic)
    return start, raw, inspected, ids[inspected], ids['crc'], next(iter(sites)), next(iter(crc)), theorem


def open_frame(image, core, out, control, crc, replay=None):
    """Prove the frame reader returns through its header, padding scan and checksum call."""
    out, control, crc = (p.resolve() for p in (out,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest = sha(image.data)
    ranks = get_report(control,'bounds.json',digest)['transitive']
    crc_result = get_report(crc,'progress.json',digest)
    require(sha((control/'Transitive.lean').read_bytes()) == ranks['source_sha256'] and
            sha((crc/'Crc64Progress.lean').read_bytes()) == crc_result['obligation_sha256'],'stale native reader callees')
    start, body, inspected, header, helper, hpc, cpc, theorem = reader_loans(image,core)
    require(helper == crc_result['address'] and crc_result['helper'] == '_mk_crc64_xz_copy','wrong reader CRC target')
    cap = ranks['entry_bounds']['frame::'+inspected]
    args, program, head, calls, nonzero = scan_claims(
        image,start,body,theorem,mode='frame',header=header,helper=helper,header_site=hpc,helper_site=cpc,bound=cap)
    loans = out/'arguments'
    lean(loans,'OpenReaderLoans',args,sat=True,previous=replay.resolve() if replay else None)
    proof = compile_module(out,'OpenFrame',program,[out,loans,control,crc])
    result = dict(image_sha256=digest,entry='frame::open_frame',pc=start,proof_sha256=proof,words=len(body)//4,
                  padding=dict(head=head,all_zero=head+16,nonzero=nonzero,bound='4 * padding length'),
                  calls=dict(calls),callee_header_bound=cap,
                  arguments={n:sha((loans/n).read_bytes()) for n in ('OpenReaderLoans.lean','problem.cnf','refutation.lrat')},
                  domain='typed nonwrapping input and schema, private stack, disjoint result, terminating Darwin ABI helpers')
    write_json(out/'frame-open-progress.json',result)
    return result


class Caller(Sites, frame_closed.Fixture):
    def call(self, destination):
        name = self.ids.get(destination)
        if name == "crc":
            return super().call(destination)
        inspector = name in {"inspect_header", "inspect_header_bounded"}
        require(inspector or name in {"write_word","write_frame","write_header"}, "unmodeled frame callee")
        registers = (0,) if name == "write_word" else (0,1,4) if name == "write_frame" else (0,1)
        slots = []
        for reg in registers:
            offset = self.get(reg).offset
            require(offset % 8 == 0, "unaligned slice descriptor")
            base, count = self.descriptor(reg)
            # Prove every immutable input byte used as a source slice is defined.
            # Mutable output storage may be overwritten through its exclusive loan.
            writable = not inspector and reg == 0
            if not writable:
                self.bytes(base, count)
            slots += [dict(register=reg, displacement=-offset, length=16, alignment=8, kind="descriptor"),
                      dict(register=reg, displacement=-base, length=count, alignment=1,
                           kind="mutable data" if writable else "immutable data")]
        if inspector:
            slot = self.get(8)
            require(isinstance(slot, Stack) and slot.offset % 8 == 0, "unaligned private Header result")
            slots.append(dict(register=8, displacement=-slot.offset, length=32, alignment=8, kind="indirect return"))
        depth = -self.sp.offset
        for s in slots:
            require(s["length"] <= s["displacement"] <= depth, "private object outside caller frame")
        site = self.current_pc
        super().call(destination)  # checks writable overlap, scalar domains and public prefix constraints
        row = (depth,slots)
        require(self.observed.setdefault(site, row)==row, "inconsistent fixture ABI at repeated call")


class GuardOverlap(ValueError):
    """The caller or a callee can write a byte of the saved guard."""


class GuardedCaller(Caller):
    """Observe both actual stores and complete writable callee loans."""

    def __init__(self, image, ids, site):
        super().__init__(image, ids)
        self.site = site
        self.spill = site["fp_offset"] - site["frameDepth"]
        self.observed = {}
        self.footprints = []
        self.callsites = []
        self.in_call = False
        self.saved_guard = False

    def record(self, offset, size, kind):
        require(self.sp.offset <= offset <= offset + size <= 0, "write lies outside the live private frame")
        if size and offset < self.spill + 8 and self.spill < offset + size:
            raise GuardOverlap(f"{kind} at {self.current_pc:#x}: [{offset},{offset+size}) intersects "
                               f"guard [{self.spill},{self.spill+8})")
        self.footprints.append(dict(pc=self.current_pc, kind=kind, below_sp=-offset, size=size))

    def access(self, addr, size, value=None):
        if value is not None:
            pc = self.current_pc
            if pc == self.site["save"] + 12:
                require(isinstance(addr, Stack) and addr.offset == self.spill and size == 8 and value == self.canary,
                        "fixture stored another word at the canary site")
                self.saved_guard = True
            elif self.site["save"] + 12 < pc <= self.site["branch"]:
                require(self.saved_guard and isinstance(addr, Stack), "unbound post-save write")
                if not self.in_call:
                    self.record(addr.offset, size, "caller store")
        return super().access(addr, size, value)

    def call(self, target):
        callee = self.ids.get(target)
        require(self.sp.offset == -self.site["allocation"], "callee has a different incoming stack bound")
        require(self.saved_guard, "fixture called before preserving its canary")
        if callee == "crc":
            require(scalar(self.get(0)) == 0, "CRC helper needs a writable destination")
            # Keep even a zero-length caller loan. The helper may still
            # use its private stack below the caller's incoming SP.
            bounds = None
            self.record(self.sp.offset, 0, "callee crc (private stack only)")
        elif callee in ("inspect_header", "inspect_header_bounded"):
            slot = self.get(8)
            require(isinstance(slot, Stack), "unexpected Header return buffer")
            bounds = (slot.offset, 32)
        elif callee in ("write_word", "write_header", "write_frame"):
            bounds = self.descriptor(0)
        else:
            raise ValueError("unknown writable effect")
        if bounds:
            self.record(*bounds, "callee " + callee)
        self.callsites.append(dict(pc=self.current_pc, target=target, callee=callee, writable=bounds))
        self.in_call = True
        try:
            super().call(target)
        finally:
            self.in_call = False


def fixture_domains(imagefile, corefile, out, previous=None):
    im = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    out = out.resolve()
    entries = im.core_entries(core)
    by_addr = {a:f["name"]["module"]+"::"+f["name"]["name"] for i,f in enumerate(core["fns"])
               if i in entries for a,_ in [entries[i]]}
    ids = {a: name.split("::")[1] for a, name in by_addr.items() if name.startswith("frame::")}
    ids[im.address(HELPER)] = "crc"
    fixtures,code = [],bytearray()
    for fid,(start,body) in entries.items():
        fn = core["fns"][fid]
        if fn["name"]["module"] != "frame" or not fn["test"]:
            continue
        require(fn["ret"]=="Unit" and not any(fn[k] for k in ("params","requires","effects")),
                "closed Unit fixture required")
        name = "_mk_fn" + str(fid)
        require(im.symbol(name) == (start,body), "fixture entry changed")
        trace = Caller(im,ids)
        trace.observed = {}
        unit = trace.check(name)
        fixtures.append(dict(fid=fid, start=start, size=len(body), unit=unit,
                             observed=[[pc,*row] for pc,row in trace.observed.items()],
                             seen=sorted(i for symbol,i in trace.seen if symbol == name)))
        code.extend(body)
    data = dict(entries=sorted(by_addr.items()), fixtures=fixtures)
    templates = [HERE/"frame_paths/Loans.lean.inc", HERE/"frame_paths/Slot.lean.inc"]
    source,results = json.loads(run_checker("release/frame_paths",["domains"],[encoded(data),code],trailing=templates))
    lean(out,"ClosedFrameLoans",source)
    report=dict(image_sha256=sha(im.data),core_sha256=sha(corefile.read_bytes()),sites=results,
                assumptions=["valid private Darwin stack; incoming SP is aligned",
                             "stable process canary", "certified frame and CRC64 callees"])
    if previous is not None:
        require(json.loads(previous.read_bytes()) == report, "fixture call-site replay mismatch")
    write_json(out/"fixture-domains.json",report)
    return report


class Fixture(Caller):
    def summarize_block(self,symbol,pc,code):
        self.visited.append(self.image.address(symbol) + 4*pc)
        return super().summarize_block(symbol,pc,code)

    def branch(self,condition):
        self.guards.append((self.visited[-1],condition))
        return super().branch(condition)

    def call(self,dest):
        name = self.ids[dest]
        depth = -self.sp.offset
        args = {}
        if name == 'crc':
            require(scalar(self.get(0)) == 0,'fixture CRC wrote output')
            args.update(data=-self.get(1).offset,count=scalar(self.get(2)))
        else:
            for reg in ((0,) if name=='write_word' else (0,1,4) if name=='write_frame' else (0,1)):
                offset,count = self.descriptor(reg)
                args[reg] = (-self.get(reg).offset,-offset,count)
            if name in ('write_frame','write_header'):
                for reg in ((2,3,5) if name=='write_frame' else (2,3,4)):
                    args[reg] = scalar(self.get(reg))
        self.callsites.append((self.visited[-1],dest,name,depth,args))
        super().call(dest)


def fixtures(image, core, out, writer, header, control, crc):
    out,writer,header,control,crc=(p.resolve() for p in (out,writer,header,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest=sha(image.data)
    receipt=get_report(writer,'frame-write-progress.json',digest)
    require(sha((writer/'WriteFrame.lean').read_bytes())==receipt['proof_sha256'] and
            sha((writer/'arguments/WritePaths.lean').read_bytes())==receipt['partition_sha256'],'stale frame writer proof')
    ranks=get_report(control,'bounds.json',digest)['transitive']['entry_bounds']
    entries=image.core_entries(core)
    names={base:core['fns'][i]['name']['name'] for i,(base,_) in entries.items() if core['fns'][i]['name']['module']=='frame'}
    names[image.address('_mk_crc64_xz_copy')]='crc'
    imports,_=linkage(image)
    stops=sorted(addr for addr,name in imports.items() if name in ('___stack_chk_fail','_exit'))
    paths = [out,writer,writer/'arguments',header,header/'Plain',header/'Padded',control,crc]
    templates = [HERE/'frame_paths'/(part+'.lean.inc') for part in ('Fixture','Helper','Scalar','Header','Writer')]
    rows={}
    for fid,(start,body) in entries.items():
        fn=core['fns'][fid]
        if not fn['test'] or start not in names:
            continue
        require(fn['ret']=='Unit' and not any(fn[k] for k in ('params','requires','effects')),'non-closed frame test')
        state=Fixture(image,names)
        state.observed={}
        state.visited,state.guards,state.callsites=[],[],[]
        unit=state.check('_mk_fn'+str(fid))
        t = state.terms
        data = dict(fid=fid, start=start, names=sorted(names), imports=sorted(imports), stops=stops,
                    binders=t.binders(), args=' '.join(t.vars), unit=unit, limits=ranks,
                    lines=[[v.name,typename(v.width),rhs] for v,rhs in t.lines],
                    guards=[[p,g.term.name,bool(g.sample)] for p,g in state.guards],
                    visits=len(state.visited), calls=state.callsites)
        source,row = json.loads(run_checker('release/frame_paths',['fixture'],[encoded(data),body],trailing=templates))
        require(row['module']=='FrameFixture'+str(fid), 'different frame fixture module')
        row['proof_sha256'] = compile_module(out,row['module'],source,paths)
        row['reached_transfers'] = [tuple(site) for site in row['reached_transfers']]
        rows['frame::'+names[start]] = row
    expected=7 if 'inspect_header_bounded' in names.values() else 5
    require(len(rows)==expected,'missing or unexpected frame fixture')
    result={'entries':rows,'image_sha256':digest,'domain':'closed Unit fixtures, aligned private Darwin stack, stable process guard and proved callee ABI'}
    write_json(out/'frame-fixture-progress.json',result)
    return result


def encoder_seal(image, core, out, seal, header, control, crc):
    out, seal, header, control, crc = (p.resolve() for p in (out,seal,header,control,crc))
    out.mkdir(parents=True, exist_ok=True)
    from native_suite import bind_buffers, caller_cases
    bind_buffers("fields", core)
    entries = {'::'.join(core['fns'][i]['name'][key] for key in ('module','name')): Routine(*row)
               for i,row in image.core_entries(core).items()}
    encoder, child = entries['encoder::seal'], entries['frame::seal_frame']
    digest = sha(image.data)
    proof = get_report(seal,'frame-seal-progress.json',digest)
    require(proof['pc'] == child.base and proof['proof_sha256'] == sha((seal/'SealFrame.lean').read_bytes())
            and proof['partition_sha256'] == sha((seal/'arguments/SealPaths.lean').read_bytes()),
            'seal wrapper callee proof changed')
    caller_cases(encoder, "encoder", "seal", child.base)
    templates = [HERE/'frame_paths/Encoder.lean.inc', HERE/'encoder_seal_machine.lean.inc',
                 HERE/'encoder_seal_progress.lean.inc']
    data = dict(start=encoder.base, target=child.base, seen=sorted(encoder.seen))
    code = b''.join(w.to_bytes(4,'little') for w in encoder.words)
    source,row = json.loads(run_checker('release/frame_paths',['encoder'],[encoded(data),code],trailing=templates))
    proof_hash = compile_module(out,'EncoderSeal',source,
                                [out,seal,seal/'arguments',header,header/'Plain',header/'Padded',control,crc])
    result = {'image_sha256':digest, 'entry':'encoder::seal', **row, 'proof_sha256':proof_hash,
              'domain':proof['domain'], 'theorem':'EncoderSeal.nativeReturns'}
    write_json(out/'encoder-seal-progress.json',result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'):
        cli.add_argument(k,type=Path)
    cli.add_argument('archives',nargs='*',type=Path,help='[HEADER] CONTROL CRC except for domains and public')
    cli.add_argument('--entry',choices=('seal_frame','write_frame','open_frame','fixtures','encoder','domains','public'),
                     default='seal_frame')
    cli.add_argument('--frame-proof',type=Path,help='write_frame archive for fixtures or seal_frame archive for encoder')
    cli.add_argument('--replay-arguments',type=Path)
    cli.add_argument('--replay',type=Path,help='previous fixture-domains.json for domains, or previous proof directory for public')
    a = cli.parse_args()
    if a.entry not in ('public','domains') and a.replay:
        cli.error('--replay applies to domains and public')
    if a.entry == 'public':
        if a.archives or a.frame_proof or a.replay_arguments:
            cli.error('public expects IMAGE CORE OUT and optionally --replay DIR')
        report = public_domains(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.replay)
        print('Verified public frame call domains:',len(report['sites']))
    elif a.entry == 'domains':
        if a.archives or a.frame_proof or a.replay_arguments:
            cli.error('domains expects IMAGE CORE OUT and optionally --replay REPORT')
        report = fixture_domains(a.image,a.core,a.out,a.replay)
        print('Verified private frame call domains:',len(report['sites']))
    elif a.entry in ('fixtures','encoder'):
        if len(a.archives) != 3 or a.frame_proof is None or a.replay_arguments:
            cli.error('fixtures and encoder expect --frame-proof DIR IMAGE CORE OUT HEADER CONTROL CRC')
        check = fixtures if a.entry == 'fixtures' else encoder_seal
        result = check(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.frame_proof,*a.archives)
        print(list(result['entries']) if a.entry == 'fixtures' else result['entry'])
    elif a.frame_proof is not None:
        cli.error('--frame-proof applies to fixtures and encoder')
    elif a.entry == 'open_frame':
        if len(a.archives) != 2:
            cli.error('open_frame expects IMAGE CORE OUT CONTROL CRC')
        result = open_frame(Image(a.image),json.loads(a.core.read_bytes()),a.out,*a.archives,replay=a.replay_arguments)
        print(result['entry'])
    else:
        if len(a.archives) != 3:
            cli.error('frame writers expect IMAGE CORE OUT HEADER CONTROL CRC')
        result = run(Image(a.image),json.loads(a.core.read_bytes()),a.out,*a.archives,name=a.entry,replay=a.replay_arguments)
        print(result['entry'])
