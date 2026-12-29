"""Prove the parser and both literal formatter entries return for every admissible cache and slice state."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import Terms, boolean, typename
from macho import linkage, literal, signed, words
from core_binding import audit_module, encoded, run_checker
from literal_io import Cache, Cached, Literal, Sample, bind, conjoin
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack, Word, lit
from release.acyclic_progress import compile_module, get_report, scan_claims
from release.checksum_domains import Sites, lean
from release.frame_seal_progress import sequence
from release.header_writer import projection


class Trace(Cached):
    def branch(self, condition):
        self.decisions.append((self.visits[-1],condition))
        return super().branch(condition)

    def summarize_block(self, symbol, pc, code):
        at = self.image.address(symbol)+4*pc
        self.visits.append(at)
        resume = super().summarize_block(symbol,pc,code)
        if resume is None:
            return None
        if code[pc] == 0x9ad7092a:
            require(resume==pc+4,'unexpected wrapped-index dispatch')
            self.visits.extend(at+4*i for i in range(1,4))
            return resume
        require(code[pc] in (0xeb01029f,0xeb01001f) and
                resume == pc+6+signed((code[pc+6]>>5)%2**19,19),'unmodeled copy dispatch')
        first = code[pc]==0xeb01029f
        loan = 'tag' if first else 'body'
        self.geometry.update({at+4: (loan,False), at+24:(loan,True)})
        dest = self.out if first else self.op(self.out,'+',self.start)
        src, n = (self.tag,self.t) if first else (self.body,self.b)
        self.visits.append(at+4)
        require(not self.branch(self.op(src,'==',dest)),'intersecting positive-length input and output')
        pos, neg = self.op(dest,'-',src),self.op(src,'-',dest)
        hi = self.op(self.op(src,'<=',dest),'&&',self.op(pos,'!=',lit(0)))
        delta = Word(self.terms.select(hi.term,pos.term,neg.term),pos.sample if hi.sample else neg.sample)
        self.visits.extend(at+4*i for i in range(2,7))
        require(self.branch(self.op(n,'<=',delta)),'copy entered the overlapping arm')
        return resume

    def call(self, dest):
        if dest in (self.ids['utf'],self.ids['crc']):
            self.calls.append((self.visits[-1],dest))
        return super().call(dest)


def paths(image, core, bits):
    _, ids = bind(image,core)
    imports, _ = linkage(image)
    terms = Terms()
    result, geometry = {}, {}
    samples = [Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9), Sample(tag_utf=0),Sample(body_utf=0),
               Sample(tag=0),Sample(body=0),Sample(tag=0,body=0)]
    for sample in samples:
        state = Trace(image,ids,imports,terms,sample,(bits&1,bits>>1))
        state.visits,state.decisions,state.calls,state.geometry=[],[],[],geometry
        state.trace(ids['cache'])
        state.check_updates(sample)
        # Keep the dynamic operand checks for this entire execution. The separate
        # literal result theorem handles the serialized bytes and return value.
        facts = domain = boolean(True)
        for fact in state.goals:
            facts = terms.both(facts,fact)
        for condition in state.domain:
            domain = terms.both(domain,condition.term)
        fixed = tuple((pc,bool(v.sample)) for pc,v in state.decisions)
        abi = state.terms.both(facts,state.op(state.end,'<=',state.cap).term) if any(
            d == ids['crc'] for _,d in state.calls) else facts
        row = (tuple((pc,v.term.name) for pc,v in state.decisions),abi.name,tuple(state.calls),len(state.visits))
        require(result.setdefault(fixed,row)==row,'ambiguous formatter branch trace')
    require(len(result)==9, 'uncovered formatter branch class')
    return terms,result,domain.name,geometry


def path_claim(image,core,out,bits,crc):
    terms,rows,domain,geometry=paths(image,core,bits)
    args, binders = ' '.join(terms.vars), terms.binders()
    ns = f'FormatCases{bits}'
    declarations = ['import audit.Norito.SliceDistance', 'import Std.Tactic.BVDecide','import Lean',
                    f'namespace {ns}', 'set_option linter.unusedVariables false', 'set_option linter.unusedSimpArgs false', 'set_option maxRecDepth 65536',
                    'set_option maxHeartbeats 6400000']
    def decl(name,ty,expr):
        return f'def {name} {binders} : {ty} :=\n' + projection('bindings', terms, [[expr]])
    declarations += ["abbrev W := BitVec 64",
        'theorem copyDecision (out cap src len off : W) (outOK : out ≤ 0xffffffffffffffff-cap)',
        '    (srcOK : src ≤ 0xffffffffffffffff-len)',
        '    (disjoint : cap=0 ∨ len=0 ∨ out+cap ≤ src ∨ src+len ≤ out)',
        '    (offset : off ≤ cap) (fit : len ≤ cap-off) (positive : len ≠ 0) :',
        '    src ≠ out+off ∧ len ≤ (if src ≤ out+off ∧ (out+off)-src ≠ 0 then (out+off)-src else src-(out+off)) := by',
        '  have distance := Norito.SliceDistance.word_distance out cap src len off len outOK srcOK disjoint offset fit (by exact BitVec.le_refl _)',
        '  refine ⟨?_,distance⟩; intro same; rw [← same] at distance; simp at distance; exact positive distance',
        decl('valid','Bool',domain)]
    alternatives, abstract, selected, records, glue = [],[],[],[],[]
    for j,(guard,(actual,facts,calls,n)) in enumerate(rows.items()):
        known = sequence(f'({pc},{str(b).lower()})' for pc,b in guard)
        evaluated = sequence(f'({pc},{v})' for pc,v in actual)
        projected = sequence(f'({pc},{str(geometry[pc][1]).lower() if pc in geometry else v})' for pc,v in actual)
        declarations += [decl(f'eval{j}','List (Nat × Bool)',evaluated),
                         decl(f'projected{j}','List (Nat × Bool)',projected),
                         f'def fixed{j} : List (Nat × Bool) := {known}',
                         decl(f'abi{j}','Bool',facts)]
        claim = f'eval{j} {args} = fixed{j} ∧ abi{j} {args} = true'
        use_crc = any(dst==crc for _,dst in calls)
        if use_crc:
            claim += ' ∧ tagLen + 1 + bodyLen ≤ cap'
        alternatives.append('('+claim+')')
        abstract.append('('+claim.replace(f'eval{j}',f'projected{j}')+')')
        copied = {geometry[pc][0] for pc,_ in actual if pc in geometry}
        glue += [f'theorem restore{j} {binders} (ok : valid {args} = true) (abi : abi{j} {args} = true) :',
                 f'    eval{j} {args} = projected{j} {args} := by']
        if copied:
            glue += [f'  simp only [valid,abi{j},Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok abi']
        subst = []
        for name in sorted(copied):
            off = '0' if name=='tag' else '(tagLen+1)'
            dest = 'out' if name=='tag' else '(out+(tagLen+1))'
            size = name+'Len'
            glue += [f'  have ⟨ne{name},far{name}⟩ := copyDecision out cap {name} {size} {off} (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)',
                     f'  have {name}Eq : ({name} == {dest}) = false := by simpa using ne{name}',
                     f'  have {name}Far : decide ({size} ≤ (if (decide ({name} ≤ {dest}) && ({dest}-{name} != 0)) then {dest}-{name} else {name}-{dest})) = true := by simpa using far{name}']
            subst.extend([name+'Eq',name+'Far'])
        glue.append('  simp only ['+','.join([f'eval{j}',f'projected{j}',*subst])+']')
        selected.append((j,known,calls,n,use_crc))
        records.append(dict(cache_ready=bits,steps=n,guards=guard,callees=calls))
    declarations += [(HERE/'literal_format_capacity.lean.inc').read_text(),
        f'theorem arithmetic {binders} (ok : utf1 ≤ 1 ∧ utf2 ≤ 1) :\n  '+' ∨\n  '.join(abstract)+' := by',
        (HERE/'literal_format_partition.lean.inc').read_text(),
        *glue, f'theorem partition {binders} (ok : valid {args} = true) :\n  '+' ∨\n  '.join(alternatives)+' := by',
        '  have bools : utf1 ≤ 1 ∧ utf2 ≤ 1 := by',
        '    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok; grind',
        f'  rcases arithmetic {args} bools with '+' | '.join(['h']*len(selected))]
    for j,_,_,_,used in selected:
        operand = 'h.2.1' if used else 'h.2'
        exact = f'⟨(restore{j} {args} ok {operand}).trans h.1,h.2⟩'
        choices = (['right']*j)+(['left'] if j<len(selected)-1 else [])
        declarations.append('  · '+('; '.join([*choices,'exact '+exact])))
    declarations += ['namespace Audit',(HERE.parent/'core_axioms.lean.inc').read_text(),
        f'run_cmd checkCoreAxioms `{ns}.partition false','end Audit',f'end {ns}']
    out.mkdir(parents=True,exist_ok=True)
    audit_module(out,'SliceDistance')
    lean(out,ns,'\n'.join(declarations)+'\n')
    return (ns,selected,records,args,binders)


def generate(image,core,out,utf,crc_dir,control,*,vector=None,scalar=None):
    names, ids=bind(image,core)
    raw_start, raw=image.symbol(ids['cache']); pub,pubraw=image.symbol(names['format'])
    crc = ids['crc']; valid = ids['utf']; fingerprint=sha(image.data)
    ur=get_report(utf,'utf8-complete.json',fingerprint); cr=get_report(crc_dir,'progress.json',fingerprint)
    require(valid==ur['start'] and crc==cr['entries']['literal::prefix_crc']['address'] and
            sha((utf/'Utf8Complete.lean').read_bytes())==ur['source_sha256'] and
            sha((crc_dir/'Crc16Progress.lean').read_bytes())==cr['obligation_sha256'],'unbound formatter callees')
    def one(bits):
        part = f'cache{bits}'
        return path_claim(image,core,out/part,bits,crc)
    with ThreadPoolExecutor(max_workers=2) as pool:
        cases=list(pool.map(one,range(4)))
    return finish(image,out,raw_start,words(raw),pub,words(pubraw),valid,crc,utf,crc_dir,control,cases,ids['cache'],vector,scalar)


def finish(image,out,start,raw,pub,public,valid,crc,utf,crc_dir,control,cases,symbol,vector,scalar):
    deps=[out,utf,vector or utf/'vector',scalar or utf/'scalar',crc_dir,control,*(out/f'cache{i}' for i in range(4))]
    imports,_=linkage(image)
    memcpy,=[p for p,name in imports.items() if name=='_memcpy']
    _,_,_,args,bnd=cases[0]
    closures = sorted({s for _,traces,*_ in cases for _,_,calls,_,_ in traces for s in calls})
    require(len(closures)==3 and {q for _,q in closures}=={valid,crc},'changed formatter call inventory')
    # Both validators receive the full corresponding slice, with zero start.
    # The per-shape ABI facts were generated by Literal.call from the actual registers.
    tag_call,body_call = sorted(pc for pc,q in closures if q==valid)
    ds=['import ControlBounds','import Utf8Complete','import Crc16Progress','import Lean',
        *(f'import {ns}' for ns,*_ in cases),'namespace FormatProgress',
        'set_option maxRecDepth 65536','set_option maxHeartbeats 0','set_option linter.unusedVariables false',
        (HERE/'literal_format_progress.lean.inc').read_text(),
        f'def start := {start}',f'def raw : Array Nat := {literal(raw)}',
        f'def env : Norito.Native.Flow.Env := ⟨#[{crc},{valid}],#[{memcpy}],#[],#[]⟩',
        'def UTFDone (length : Nat) := ∀ choices clobbers bytes, ∃ pc dt ret,',
        '  Norito.Release.Utf8Progress.entry 0 length length = some pc ∧',
        '  Norito.Release.Utf8Progress.Run Norito.Release.Utf8Progress.decodedTable Norito.Release.Utf8Progress.nativeCost',
        '    84 choices clobbers bytes pc (Norito.Release.Utf8Progress.entryCount 0 length length) dt ret ∧',
        '    19+dt ≤ 88*length+404',
        'theorem utfReturns (n : BitVec 64) : UTFDone n.toNat := by',
        '  intro sel clobbers bytes; simpa only [Nat.sub_zero] using Norito.Release.Utf8Progress.validatorTerminates',
        '    0 n.toNat n.toNat ⟨by decide,n.isLt,n.isLt⟩ sel clobbers bytes',
        'def prefixReturns (n cap : BitVec 64) := ∃ (h : n.toNat ≤ cap.toNat), ∀ a b,',
        '  ofProof (Norito.Release.Crc16.prefixReturns cap.toNat n.toNat a b h cap.isLt)',
        'theorem crcReturns (n cap : BitVec 64) (h : n ≤ cap) : prefixReturns n cap :=',
        '  ⟨h, fun a b => Norito.Release.Crc16.prefixReturns cap.toNat n.toNat a b h cap.isLt⟩',
        f'def Child (cap tagLen bodyLen : BitVec 64) (atPC : Nat × Nat) : Prop :=',
        f'  if atPC = ({tag_call},{valid}) then UTFDone tagLen.toNat else',
        f'  if atPC = ({body_call},{valid}) then UTFDone bodyLen.toNat else',
        f'  if atPC = ({next(p for p,d in closures if d==crc)},{crc}) then prefixReturns (tagLen+1+bodyLen) cap else False']
    for bits,(ns,routes,*_) in enumerate(cases):
        ds += [f'namespace R{bits}',f'open {ns}']
        decls=[]
        for j,_,calls,n,used in routes:
            ts=sequence(f'({pc},{dest})' for pc,dest in calls)
            ds += [f'theorem path{j} : walk env start raw {n} start fixed{j} = some {ts} := by decide +kernel']
            decls.append(f'  | r{j} (guards : eval{j} {args} = fixed{j}) (abi : abi{j} {args} = true)\n'
                         f'      (run : walk env start raw {n} start (eval{j} {args}) = some {ts})\n'
                         f'      (calls : ∀ site ∈ ({ts} : List (Nat × Nat)), Child cap tagLen bodyLen site) : Done {args}')
        ds += [f'inductive Done {bnd} : Prop where',*decls,
               f'theorem returns {bnd} (ok : valid {args} = true) : Done {args} := by',
               f'  rcases partition {args} ok with '+' | '.join(['h']*len(routes))]
        for j,_,calls,n,used in routes:
            ds += ['  · obtain ⟨guards,abi'+(',extent⟩' if used else '⟩')+' := h',
                   f'    apply Done.r{j} guards abi (by simpa only [guards] using path{j})',
                   '    intro p belongs']
            if not calls:
                ds += ['    simp at belongs'];continue
            ds += ['    simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs',
                   '    rcases belongs with '+' | '.join(['rfl']*len(calls))]
            for pc,dest in calls:
                ds.append('    · exact '+('crcReturns _ _ extent' if dest==crc else
                           'utfReturns tagLen' if pc==tag_call else 'utfReturns bodyLen'))
        ds.append(f'end R{bits}')
    ds+=['def Ready {α} (a b c d : α) (first second : Bool) :=',
         '  if second then (if first then d else c) else if first then b else a',
         f'theorem helperReturns {bnd} (tagCached bodyCached : Bool) (ok : FormatCases0.valid {args} = true) :',
         '    Ready '+' '.join(f'(R{bits}.Done {args})' for bits in range(4))+' tagCached bodyCached := by',
         '  cases tagCached <;> cases bodyCached',
         *(f'  exact R{bits}.returns {args} ok' for bits in (0,2,1,3)),
         f'def publicRaw : Array Nat := {literal(public)}',
         f'theorem wrapperEntry : wrap {pub} publicRaw = some (start, false, false) := by decide +kernel',
         f'theorem publicReturns {bnd} (ok : FormatCases0.valid {args} = true) :',
         f'    wrap {pub} publicRaw = some (start,false,false) ∧ R0.Done {args} := ⟨wrapperEntry, R0.returns {args} ok⟩']
    # A successful positive-input trace actually executes the first validator.
    ns,routes,*_=cases[0]
    j,_,calls,n,_=next(r for r in routes if (tag_call,valid) in r[2])
    ds += [f'theorem reachedLoopRejected : walk env start (raw.set! {(tag_call-start)//4} 0x14000000) {n} start {ns}.fixed{j} = none := by decide +kernel',
           'end FormatProgress','open Lean in','run_cmd do',
           '  let allowed := #[`propext,`Quot.sound,`Classical.choice]']
    for ns,*_ in cases:
        ds += [f'  {ns}.Audit.checkCoreAxioms ``{ns}.partition false']
    ds+=['  for n in [``FormatProgress.helperReturns,``FormatProgress.publicReturns,``FormatProgress.reachedLoopRejected] do',
         '    for ax in ← collectAxioms n do unless allowed.contains ax do throwError "unexpected axiom {ax}"',
         '#print axioms FormatProgress.helperReturns']
    proof=compile_module(out,'FormatProgress','\n'.join(ds)+'\n',deps)
    result={'image_sha256':sha(image.data),'entries':{'literal::format':{'pc':pub,'theorem':'FormatProgress.publicReturns'},
             symbol:{'pc':start,'theorem':'FormatProgress.helperReturns'}},'proof_sha256':proof,
            'partition_sha256':{ns:sha((out/f'cache{i}'/(ns+'.lean')).read_bytes()) for i,(ns,*_) in enumerate(cases)},
            'admitted_paths':[r for _,_,rows,*_ in cases for r in rows],'cache_states':4,
            'domain':'canonical cache Booleans, readable immutable inputs, disjoint writable output and cache records, private Darwin stack, returning memcpy and PMULL'}
    write_json(out/'literal-format-progress.json',result)
    return result


class WriteTrace(Trace):
    def access(self, addr, size, value=None):
        if value is not None and not isinstance(addr, Stack):
            pc = self.visits[-1]
            if isinstance(addr, Cache):
                region, base = (('first','a'),('second','b'))[addr.slot]
                self.events_at_pc.append((pc,region,f'{base}+{addr.offset}',str(size)))
            else:
                self.events_at_pc.append((pc,'output',addr.term.name,str(size)))
            self.store_pcs.add(pc)
        return super().access(addr,size,value)

    def call(self, dest):
        if self.imports.get(dest) in ('_memcpy','_memmove'):
            self.events_at_pc.append((self.visits[-1],'output',self.reg[0].term.name,self.reg[2].term.name))
        return super().call(dest)


def sample_rows(image, ids, imports, bits):
    terms = Terms()
    samples = (Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9),Sample(tag_utf=0),
               Sample(body_utf=0),Sample(tag=0),Sample(body=0),Sample(tag=0,body=0))
    for sample in samples:
        state = WriteTrace(image, ids, imports, terms, sample, (bits&1,bits>>1))
        state.visits, state.decisions, state.calls, state.geometry = [], [], [], {}
        state.events_at_pc, state.store_pcs = [], set()
        state.trace(ids['cache'])
        state.check_updates(sample)
        yield state


def slot_group(image, core, ids, imports, bits, folder):
    # Keep the actual write trace independent of the existing path partition.
    ns, routes, _, args, binders = path_claim(image, core, folder, bits, ids['crc'])
    states = list(sample_rows(image, ids, imports, bits))
    terms = states[0].terms
    require(all(state.terms is terms for state in states), "inconsistent formatter term table")
    return dict(namespace=ns, args=args, binders=binders, bits=bits,
                routes=[[j, fixed, n] for j, fixed, _, n, _ in routes],
                lines=[[v.name, typename(v.width), rhs] for v, rhs in terms.lines],
                rows=[dict(visits=s.visits, calls=s.calls, events=s.events_at_pc, stores=sorted(s.store_pcs),
                           decisions=[[pc, v.term.name, bool(v.sample)] for pc, v in s.decisions])
                      for s in states])


def slots(image, corepath, out):
    """Replay the formatter's decoded events and saved-byte bounds in Lean."""
    from release.link_slot_memory import proposed_kind
    out = out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    source = corepath.read_bytes()
    core = json.loads(source)
    _,ids = bind(image,core)
    start,raw = image.symbol(ids['cache'])
    imports,_ = linkage(image)
    foreign = sorted(p for p,s in imports.items() if s in ('_memcpy','_memmove'))
    for name,file in [('Flow',HERE.parent/'Flow.lean'),('ControlBounds',HERE/'ControlBounds.lean.inc'),
                      ('GuardModel',HERE/'guards.lean.inc'),('LinkRegister',HERE/'link_register.lean.inc'),
                      ('LinkSlotMemory',HERE/'link_slot_memory.lean.inc'),('LiteralWrite',HERE/'link_slot_memory_literal.lean.inc')]:
        content = file.read_text()
        compile_module(out,name,('import Flow\n' if name=='GuardModel' else '')+content,[out])
    def observe(bits):
        return slot_group(image, core, ids, imports, bits, out/f'cache{bits}')

    with ThreadPoolExecutor(max_workers=2) as pool:
        groups = list(pool.map(observe, range(4)))
    indirect = [start+4*i for i, w in enumerate(words(raw)) if proposed_kind(w) == 'indirect']
    data = dict(base=start, entries=[ids['utf'], ids['crc']], foreign=foreign, indirect=indirect, groups=groups)
    pkg = HERE/'slot_claims'
    templates = [pkg/'Route.lean.inc', pkg/'Window.lean.inc', pkg/'snippets.json']
    machine, proofs, rows = json.loads(run_checker("release/slot_claims", [], [encoded(data), raw],
                                                   trailing=templates))
    require(len(proofs) == len(groups), 'incomplete formatter proof set')
    compile_module(out, 'LiteralMachine', machine, [out])

    def replay(item):
        i, text = item
        name = f'LiteralWindows{i}'
        folder = out/f'cache{i}'
        return name, compile_module(folder, name, text, [folder, out])

    with ThreadPoolExecutor(max_workers=2) as pool:
        theorems = dict(pool.map(replay, enumerate(proofs)))
    report = dict(image_sha256=sha(image.data), core_sha256=sha(source), theorems=theorems, **rows)
    write_json(out/'link-slot-literal.json', report)
    return report


def parse(image, core, out, utf8, crc, control, *, replay=None, vector=None, scalar=None):
    """Trace the linked literal parser and replay its argument and return obligations."""
    from literal_io import generate as arguments, mutation_controls

    out, utf8, crc, control = (p.resolve() for p in (out,utf8,crc,control))
    out.mkdir(parents=True,exist_ok=True)
    u = get_report(utf8,'utf8-complete.json',sha(image.data))
    c = get_report(crc,'progress.json',sha(image.data))
    symbols, ids = bind(image,core)
    require(sha((utf8/'Utf8Complete.lean').read_bytes()) == u['source_sha256'] and ids['utf'] == u['start']
            and sha((crc/'Crc16Progress.lean').read_bytes()) == c['obligation_sha256'] and
            ids['crc'] == c['entries']['literal::prefix_crc']['address'],'wrong literal parse callee')
    imports, probes = linkage(image)
    entry = symbols['parse']
    start, body = image.symbol(entry)
    src, seen, variants = arguments(image,entry,ids,imports,'parse')
    args, program, head, calls = scan_claims(image,start,body,src,utf=ids['utf'],prefix=ids['crc'])
    loans = out/'arguments'
    lean(loans,'ParseArguments',args,sat=True,previous=replay.resolve() if replay else None)
    paths = [out,loans,utf8,(vector or utf8/'vector').resolve(),(scalar or utf8/'scalar').resolve(),crc,control]
    proof = compile_module(out,'ParseProgress',program,paths)
    result = dict(image_sha256=sha(image.data),entry='literal::parse',pc=start,words=len(body)//4,reached_words=seen,
                  paths=variants,tag_compare_head=head,tag_compare_bound='6 * tag length',calls=dict(calls),
                  proof_sha256=proof,
                  arguments={n:sha((loans/n).read_bytes()) for n in ('ParseArguments.lean','problem.cnf','refutation.lrat')},
                  mutation_controls=mutation_controls(image,entry,ids,imports,'parse')+1,
                  domain='typed immutable tag and candidate, disjoint writable result, valid nonwrapping loans and private Darwin stack')
    write_json(out/'literal-parse-progress.json',result)
    return result


class LoanObserver(Sites):
    def call(self, dest):
        if self.imports.get(dest) == "_memcpy":
            dst, src, count = (self.reg[i] for i in range(3))
            first = src.sample == self.tag.sample
            base, size, offset = (self.tag,self.t,lit(0)) if first else (self.body,self.b,self.start)
            self.eq(src,base)
            self.eq(count,size)
            self.eq(dst,self.op(self.out,"+",offset))
            for condition in (self.op(offset,"<=",self.cap), self.op(count,"<=",self.op(self.cap,"-",offset))):
                self.goals.append(condition.term)
            self.external[self.current_pc] = dest
            return super().call(dest)
        if dest not in (self.ids["crc"],self.ids["utf"]):
            return super().call(dest)
        slot = self.reg[0]
        if isinstance(slot, Stack):
            require(self.sp.offset <= slot.offset <= -16 and slot.offset % 8 == 0,
                    "invalid literal slice descriptor at native call")
            offset = slot.offset - self.sp.offset
        else:
            self.eq(slot, self.od)
            offset = None
        super().call(dest)
        record = dest, -self.sp.offset, offset
        require(self.sites.setdefault(self.current_pc, record) == record, "ambiguous literal ABI")


class LoanParser(LoanObserver, Literal):
    pass


class LoanFormatter(LoanObserver, Cached):
    pass


def loan_claim(image, core, mode, mask, sites, external):
    names, ids = bind(image,core)
    imports, _ = linkage(image)
    t = Terms()
    caller = "literal::parse" if mode == "parse" else ids["cache"]
    if mode == "parse":
        samples = [Sample(),Sample(cap=4),Sample(cap=7),Sample(colon=0),Sample(sharp=0)]
        for n in (0,2):
            samples.extend(Sample(tag=n,mismatch=i) for i in (-1,0,1,2,3))
            samples.extend((Sample(tag=n,tag_match=0), Sample(tag=n,tag_utf=0)))
    else:
        samples = [Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9),Sample(tag_utf=0),Sample(body_utf=0),
                   Sample(tag=0),Sample(body=0),Sample(tag=0,body=0)]
    all_good, covered = boolean(True), boolean(False)
    for sample in samples:
        if mode == "parse":
            state = LoanParser(image,ids,imports,t,"parse",sample)
        else:
            state = LoanFormatter(image,ids,imports,t,sample,(mask & 1,mask >> 1))
        state.sites, state.external = sites, external
        state.trace(names["parse"] if mode == "parse" else caller)
        selected = conjoin(t,state.guards)
        domain = conjoin(t,[x.term for x in state.domain])
        # Include each symbolic address equality and summary precondition met
        # before RET, including the disjoint-copy branch and tag scan guards.
        covered = t.either(covered, selected)
        all_good = t.both(all_good,t.either(t.no(selected),conjoin(t,state.goals)))
    claim = t.either(t.no(domain), t.both(covered, all_good))
    tactic = "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})"
    return ("import audit.Norito.SliceDistance\nimport Lean\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n"
           "set_option maxHeartbeats 4000000\nset_option linter.unusedVariables false\n"
           + t.theorem("loans",claim,tactic) + (HERE.parent/"core_axioms.lean.inc").read_text()
           + "\nrun_cmd checkCoreAxioms `loans true\n")


def domains(image, core, out, previous=None):
    """Observe literal caller domains and check both wrappers against the image."""
    out = out.resolve()
    previous = previous.resolve() if previous else None
    _,ids = bind(image,core)
    functions = {core["fns"][i]["name"]["name"]: entry for i,entry in image.core_entries(core).items()
                 if core["fns"][i]["name"]["module"]=="literal"}
    prefix,prefix_code = functions["checksum"]
    public,public_code = functions["format"]
    helper,helper_code = image.symbol(ids["cache"])
    imports,_ = linkage(image)
    observation = dict(prefix=prefix, public=public, helper=helper, cache_name=ids["cache"],
                       utf=ids["utf"], crc=ids["crc"], imports=sorted(imports.items()))
    external,claims = {},{}
    for mode,masks in (("parse",[0]),("cache",range(4))):
        sites = {}
        for mask in masks:
            claims[mode+str(mask)] = loan_claim(image,core,mode,mask,sites,external)
        observation[mode] = [[pc,*site] for pc,site in sites.items()]
    observation["external"] = sorted(external.items())
    wrapper,report = json.loads(run_checker("release/literal_loans",[],
        [encoded(observation),prefix_code,public_code,helper_code],
        trailing=[HERE/"literal_loans/Wrappers.lean.inc"]))
    lean(out/"wrappers","LiteralWrappers",wrapper)
    for key,claim in claims.items():
        audit_module(out/key,"SliceDistance")
        lean(out/key,"LiteralLoans",claim,sat=True,previous=previous/key if previous else None)
    report["image_sha256"] = sha(image.data)
    write_json(out/"domains.json",report)
    return report


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):
        cli.add_argument(key,type=Path)
    for key in ('utf8','crc16','control'):
        cli.add_argument(key,type=Path,nargs='?')
    modes=cli.add_mutually_exclusive_group()
    modes.add_argument('--parse',action='store_true',help='check the literal parser with UTF8 CRC16 CONTROL')
    modes.add_argument('--domains',action='store_true',help='verify literal call domains using IMAGE CORE OUT')
    cli.add_argument('--replay',type=Path,help='replay the parser or domain refutations')
    modes.add_argument('--slots',action='store_true',help='check saved bytes for the formatter using IMAGE CORE OUT')
    for option in ('vector','scalar'):
        cli.add_argument('--'+option,type=lambda p:Path(p).resolve())
    a=cli.parse_args()
    if a.replay and not (a.parse or a.domains):
        cli.error('--replay requires --parse or --domains')
    if a.domains:
        if any([a.utf8, a.crc16, a.control, a.vector, a.scalar]):
            cli.error('--domains accepts only IMAGE CORE OUT and optionally --replay')
        domains(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.replay)
    elif a.slots:
        if any([a.utf8, a.crc16, a.control, a.vector, a.scalar]):
            cli.error('--slots accepts only IMAGE CORE OUT')
        print(slots(Image(a.image), a.core, a.out))
    elif a.parse:
        if not all([a.utf8, a.crc16, a.control]):
            cli.error('--parse requires UTF8 CRC16 CONTROL')
        print(parse(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.utf8,a.crc16,a.control,
                    vector=a.vector,scalar=a.scalar,replay=a.replay)['entry'])
    else:
        if not all([a.utf8, a.crc16, a.control]):
            cli.error('the formatter progress check requires UTF8 CRC16 CONTROL')
        print(generate(Image(a.image),json.loads(a.core.read_bytes()),a.out.resolve(),a.utf8.resolve(),
                       a.crc16.resolve(),a.control.resolve(),vector=a.vector,scalar=a.scalar)['entries'])
