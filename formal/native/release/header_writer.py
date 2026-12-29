"""Prove signed header body memory equality and the two public writers' rejection effects."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_binding import encoded, replay, run_checker
from core_expr import typename
from macho import PIN,linkage,words
from header_write import bind
from macho import Image,require
from norito import bind_source, signed_clauses, sha,write_json
from prepared_frame import Stack
from release.acyclic_progress import compile_module
from release.link_slot_memory_header import HeaderWindows,run as footprint


def model(core):
    table={f['name']['name']:i for i,f in enumerate(core['fns']) if f['name']['module']=='frame'}
    fn=core['fns'][table['write_header']]
    require(not fn['public'] and fn['ret']=='Unit' and [p['mode'] for p in fn['params']]==['RefMut','Ref','Value','Value','Value'],'changed header interface')
    code=signed_clauses(core, 'header-body')
    js=[0,1,2,3,4,5,22,39]
    return ((HERE/'header_writer_model.lean.inc').read_text().replace('CORE_BODY',code)
            .replace('HAVE_EQUIVALENCES','\n  '.join(f'have h{j} : j={j} ↔ j.toNat={j} := eql j {j} (by decide)' for j in js))
            .replace('J_BYTE_EQUIVALENCES',','.join('h'+str(j) for j in js)))


class Stores(HeaderWindows):
    def __init__(self,*args):
        super().__init__(*args); self.data=[]

    def access(self,addr,size,value=None):
        if value is not None and not isinstance(addr, Stack):
            self.data.append((addr.term.name,size,self.resize(value,size*8).term.name))
        return super().access(addr,size,value)

    def call(self,dest):
        if dest==self.callee:
            base=self.access(self.reg[0],8); count=self.access(Stack(self.reg[0].offset+8),8)
            require(self.reg[1].term.literal==23 and count.term==self.cap.term,'word helper received different input')
            self.data.append((base.term.name,'word',self.reg[2].term.name))
        elif self.imports.get(dest)=='_bzero':
            self.data.append((self.reg[0].term.name,self.reg[1].term.name,None))
        super().call(dest)


def native_source(trace,symbol,label):
    trace.claim(symbol)
    binders=trace.terms.binders(); args=' '.join(trace.terms.vars)
    mod='Written'+label; physical='HeaderSlot'+label
    lines=[f'import {physical}Candidate','import HeaderWriterModel','import HeaderWordStore','import Std.Tactic.BVDecide','set_option linter.unusedVariables false',
           'set_option linter.unusedSimpArgs false','set_option maxRecDepth 65536','set_option maxHeartbeats 3200000',
           f'namespace {mod}','open Norito.Release.HeaderWriter',f'def observeWith (write : BitVec 64 → BitVec 64 → BitVec 8 → BitVec 8) {binders} (p : BitVec 64) (old : BitVec 8) : BitVec 8 :=']
    for term,expr in trace.terms.lines:lines.append(f'  let {term.name} : {typename(term.width)} := {expr}')
    prev='old'
    for i,(addr,width,data) in enumerate(trace.data):
        delta=f'(p - {addr})'
        if width=='word':
            field=f'b{i}'; lines.append(f'  let {field} := write {data} {delta} {prev}');prev=field; continue
        if data is None: cond,value=f'{delta} < {width}','0'
        elif width==1: cond,value=f'p = {addr}',data
        else:
            bits=width*8; cond=f'{delta} < ({width} : BitVec 64)';value=f'({data} >>> ({delta}.setWidth {bits} * 8)).setWidth 8'
        field=f'b{i}';lines.append(f'  let {field} : BitVec 8 := if {cond} then {value} else {prev}');prev=field
    lines+=[f'  {prev}',
            'def expectedWord (v j : BitVec 64) (b : BitVec 8) := if j-23 < (8 : BitVec 64) then (v >>> ((j-23)*8)).setWidth 8 else b',
            f'def observed {binders} := observeWith (fun v j b => (HeaderWordStore.run capacity v j b).2) {args}',
            f'theorem nativeByte {binders} (p : BitVec 64) (old : BitVec 8) (h : {physical}.domain {args} = true) :',
            f'    observeWith expectedWord {args} p old = specByte layout start payload schemaBytes (p-out) old := by',
            f'  unfold {physical}.domain at h','  unfold observeWith expectedWord specByte','  bv_decide (config := {binaryProofs := false,trimProofs := false,timeout := 300})',
            f'theorem joined {binders} (p : BitVec 64) (old : BitVec 8) (h : {physical}.domain {args} = true) :',
            f'    observed {args} p old = coreByte layout.toNat start.toNat payload (atSchema schemaBytes) (p-out).toNat old ∧',
            f'    {physical}.guards {args} = true ∧ ({physical}.windows {args}).all ({physical}.fits out capacity) = true := by',
            '  have ok : 40 ≤ start.toNat := by',f'    unfold {physical}.domain at h','    simp only [Bool.and_eq_true,decide_eq_true_eq] at h','    have lo : (40 : BitVec 64) ≤ start := by grind','    exact lo',
            '  have enough : (40 : BitVec 64) ≤ capacity := by',f'    unfold {physical}.domain at h','    simp only [Bool.and_eq_true,decide_eq_true_eq] at h','    exact Nat.le_trans (show (40 : BitVec 64) ≤ start by grind) (show start ≤ capacity by grind)',
            '  have word : (fun v j b => (HeaderWordStore.run capacity v j b).2) = expectedWord := by',
            '    funext v j b; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (HeaderWordStore.normal capacity v j b enough)).2',
            '  unfold observed; rw [word]',
            f'  exact ⟨(nativeByte {args} p old h).trans (spec_source _ _ _ _ _ _ ok), {physical}.checked {args} h⟩',
            f'end {mod}',f'namespace {mod}.Audit',(HERE.parent/'core_axioms.lean.inc').read_text(),f'run_cmd checkCoreAxioms `{mod}.nativeByte true',f'end {mod}.Audit']
    return '\n'.join(lines)+'\n'


def sat_module(stage,mod,src,imports, *, keep_log=True):
    stage.mkdir(parents=True,exist_ok=True);file=stage/(mod+'.lean');file.write_text(src)
    sat=subprocess.check_output(['lake','env','which','cadical'],cwd=PIN,text=True).strip()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[stage,*imports])),MAKOTO_CORE_LRAT_DIR=str(stage),MAKOTO_CORE_CADICAL=sat)
    command = ['lean', f'-Dsat.solver={HERE.parent/"core_lrat.sh"}', '-DwarningAsError=true',
               '-R', stage, '-o', file.with_suffix('.olean'), file]
    if keep_log:
        log_path = stage/(mod+'.log')
        with log_path.open('w') as log:
            process = subprocess.run(command, cwd=PIN, env=env, stdout=log, stderr=log)
        if process.returncode:
            raise ValueError(log_path.read_text()[:5000])
    else:
        subprocess.run(command, cwd=PIN, env=env, check=True)
    subprocess.run(['leanchecker',mod],cwd=PIN,env=env,check=True);replay(stage/'problem.cnf',stage/'refutation.lrat')
    return {'source':sha(file.read_bytes()),'cnf':sha((stage/'problem.cnf').read_bytes()),'lrat':sha((stage/'refutation.lrat').read_bytes())}


def render(mode, data):
    return run_checker("release/term_projection", [mode], [encoded(data)]).decode()


def projection(mode, terms, roots, **data):
    if mode in ("refusal", "actions", "word", "open-result", "open-calls"):
        data["audit"] = (HERE.parent / "core_axioms.lean.inc").read_text()
    data["vars"] = list(terms.vars)
    data["lines"] = [(term.name, term.width, expression) for term, expression in terms.lines]
    data["roots"] = roots if mode == "bindings" else [[term.name for term in group] for group in roots]
    return render(mode, data)


def primitive_projection(image, core, fn, pc, raw, name):
    from core_arm import run as machine
    from core_expr import Terms
    from core_source import inputs

    terms = Terms()
    _, registers, domain = inputs(core, fn, terms)
    paths, rejected = machine(raw, registers, terms, domain, 64, False, pc, image)
    require(paths and not rejected, 'partial primitive machine model')
    return projection('primitive', terms, [terms.outcomes(paths, 64)], name=name)


def primitive_modules(image, core):
    # The Core equations, Layout discriminants and template joins are checked
    # in Makoto. The independent ARM observer supplies both outcome terms.
    selected = json.loads(run_checker('release/frame_checks', ['primitives'], [encoded(core)]))
    entries, blocks, identities = image.core_entries(core), [], {}
    for fid, name, declaration in selected:
        pc, body = entries[fid]
        blocks.append(primitive_projection(image, core, core['fns'][fid], pc, body, declaration))
        identities[name] = dict(id=fid, address=pc, bytes=len(body), machine_sha256=sha(body))
    sources = run_checker('release/frame_checks', ['modules'], [
        '\n\n'.join(blocks).encode(), (HERE/'frame_primitives.lean.inc').read_bytes(),
        (HERE.parent/'core_axioms.lean.inc').read_bytes()])
    return json.loads(sources), identities


def primitives(image, core, stage, definitions):
    stage = stage.resolve()
    stage.mkdir(parents=True, exist_ok=True)
    paths = [stage, definitions, PIN/'.lake/build/lib/lean']
    sources, identities = primitive_modules(image, core)
    compile_module(stage, 'FramePrimitiveProjection', sources['FramePrimitiveProjection'], paths)
    checks = {}
    for key, module in (('offset', 'NativeOffset'), ('crc', 'NativeCrc')):
        replayed = sat_module(stage/key, module, sources[module], paths, keep_log=False)
        paths.insert(0, stage/key)
        checks[key] = dict(theorem_sha256=replayed['source'], cnf_sha256=replayed['cnf'],
                           lrat_sha256=replayed['lrat'])
    stem = stage/'audit/Norito/Crc64Contract'
    stem.parent.mkdir(parents=True, exist_ok=True)
    source = stem.with_suffix('.lean')
    source.write_bytes((PIN/'audit/Norito/Crc64Contract.lean').read_bytes())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    subprocess.run(['lean', '-DwarningAsError=true', '-R', stage, '-o', stem.with_suffix('.olean'), source],
                   cwd=PIN, env=env, check=True)
    subprocess.run(['leanchecker', 'audit.Norito.Crc64Contract'], cwd=PIN, env=env, check=True)
    join = compile_module(stage, 'FramePrimitiveSource', sources['FramePrimitiveSource'], paths)
    report = dict(image_sha256=sha(image.data), entries=identities, checks=checks, source_join_sha256=join,
                  definitions_sha256=sha((definitions/'MakotoPkg/Defs.lean').read_bytes()),
                  theorems=['Norito.Release.FramePrimitives.linkedPayloadStart',
                            'Norito.Release.FramePrimitives.linkedExtendCrc'])
    write_json(stage/'frame-primitives.json', report)
    return report


def frame_paths(image, core, mode, terms):
    from frame_write import PathProof, Sample, bind as caller_binding

    names, targets = caller_binding(image, core)
    for sample in (Sample(), Sample(length=40), Sample(length=0), Sample(length=120), Sample(cap=20),
                   Sample(length=125829120, cap=134217728, src=134217728), Sample(schema=9), Sample(src=3),
                   Sample(length=80, src=100), Sample(align=3), Sample(align=3, length=100000000)):
        trace = PathProof(image, targets, terms, mode, sample)
        guard, good = trace.result(names[mode])
        yield trace, guard, good


def writer_refusal(image, core, mode):
    from core_expr import Terms, boolean, num

    t = Terms()
    selected = []
    for trace, guard, good in frame_paths(image, core, mode, t):
        path = (guard, good, t.resize(trace.reg[0].term, 8), boolean(bool(trace.events)), trace.reg[1].term)
        if path not in selected:
            selected.append(path)
    covered, claims, calls = boolean(False), boolean(True), boolean(False)
    tag, used = num(0, 8), num(0, 64)
    for guard, good, value, changed, count in selected:
        claims = t.both(claims, t.either(t.no(guard), good))
        used = t.select(guard, count, used)
        tag = t.select(guard, value, tag)
        covered = t.either(covered, guard)
        calls = t.select(guard, changed, calls)
    covered = t.both(covered, claims)
    domain = trace.conjunction(w.term for w in trace.domain)
    roots = [(covered, tag, calls), (used,), (domain,)]
    return tuple(json.loads(projection("refusal", t, roots, seal=mode == "seal_frame")))


def actions(image, core, mode):
    from core_expr import Terms, boolean, num

    t = Terms()
    program = {(): 0, ("header", "word"): 1, ("crc", "header", "word"): 2, ("header", "crc", "word"): 3}
    complete, claims, route = boolean(False), boolean(True), num(0, 2)
    for trace, guard, good in frame_paths(image, core, mode, t):
        complete = t.either(complete, guard)
        claims = t.both(claims, t.either(t.no(guard), good))
        route = t.select(guard, num(program[tuple(trace.events)], 2), route)
    roots = [(route,), (t.both(complete, claims),)]
    return tuple(json.loads(projection("actions", t, roots, seal=mode == "seal_frame")))


def admission(mode):
    data = dict(seal=mode == "seal_frame", audit=(HERE.parent / "core_axioms.lean.inc").read_text())
    return tuple(json.loads(render("admission", data)))


def parts_source():
    return render("parts", dict(template=(HERE / "frame_success.lean.inc").read_text()))


def missing_call_controls(image, core, mode):
    import struct
    from core_expr import Terms
    from frame_write import PathProof, Sample, bind as caller_binding

    entries, targets = caller_binding(image, core)
    entry = entries[mode]
    base, code = image.symbol(entry)
    labels = ["write_header", "crc", "write_word"]
    data = dict(base=base, targets=[targets[name] for name in labels], code=words(code))
    mutations = {}
    for key, index, replacement in json.loads(render("calls", data)):
        callee = labels[key]
        patched = bytearray(code)
        struct.pack_into("<I", patched, index*4, replacement)

        class MissingCall:
            def symbol(self, name):
                require(name == entry, "mutant left the public function")
                return base, patched

        try:
            PathProof(MissingCall(), targets, Terms(), mode, Sample()).result(entry)
        except ValueError as error:
            require("unknown instruction" not in str(error), "mutation escaped the supported decoder")
            mutations[callee] = dict(pc=base + 4*index, rejection=str(error))
        else:
            raise ValueError(f"omitting {callee} from {mode} escaped the check")
    return mutations


def word_projection(image,core,all_offsets=False):
    from core_expr import Terms,boolean,num
    from core_memory import Slice
    from core_arm import run as machine
    fid,= (i for i,fn in enumerate(core['fns']) if fn['name']=={'module':'frame','name':'write_word'})
    pc,code=image.core_entries(core)[fid];t=Terms();cap=t.var('cap',64); value=t.var('val',64)
    base=t.var('off',64) if all_offsets else num(23,64)
    desc=Slice(cap,True);regs={0:desc,-1:desc,1:base,2:value}
    chosen,refused=machine(code,regs,t,boolean(True),8,True,pc,image,observe_unit=True)
    require(chosen, 'no native word return: '+str(refused))
    cover,byte=t.outcomes(chosen,8)
    return projection("word", t, [(cover, byte)], arbitrary=all_offsets)


def word_bits():
    reads='\n'.join(f'  have h{i} : f {23+i} = (n >>> ({8*i}:Nat)).setWidth 8 := bytes {i} (by decide)' for i in range(8))
    # The fixed extraction theorem uses only eight concrete bytes. Its LRAT is retained separately.
    return ('import HeaderWire\nimport Std.Tactic.BVDecide\nnamespace HeaderStoreWordBits\n'
            'theorem assembled (n : BitVec 64) (f : Nat → BitVec 8)\n'
            '    (bytes : ∀ j < 8, f (23+j) = (n >>> (j*8)).setWidth 8) : Norito.Release.HeaderContract.word f 23 8 = n := by\n'
            +reads+'\n  simp only [Norito.Release.HeaderContract.word,Nat.reduceAdd,Nat.reduceMul,'+','.join('h'+str(i) for i in range(8))+']\n'
            '  bv_decide (config := {binaryProofs := false,trimProofs := false})\nend HeaderStoreWordBits\nnamespace HeaderStoreWordBits.Audit\n'+
            (HERE.parent/'core_axioms.lean.inc').read_text()+'\nrun_cmd checkCoreAxioms `HeaderStoreWordBits.assembled true\nend HeaderStoreWordBits.Audit\n')


def post_source():
    declarations=[]
    for i,w in [(0,'78'),(1,'82'),(2,'84'),(3,'48'),(4,'0'),(5,'(if tag l = 2 then 1 else 0)'),(22,'0'),(39,'(if tag l = 1 then 2 else 0)')]:
        declarations.append(f'have c{i} : Makoto.Seq.get (asSource a) {i} = {w} := by\n    have q : Makoto.Seq.get (asSource a) {i} = _ := gen {i}\n    rw [q,read _ (by omega)]; cases l <;> simp [wire,tag]')
    return (HERE/'header_writer_post.lean.inc').read_text().replace('GENERATED_READS','\n  '.join(declarations))


def refuse_source():
    sections=[]
    for copy in (False,True):
        name='CopyWriterRefusal' if copy else 'SealWriterRefusal'
        guard='copyGuard' if copy else 'sealGuard'
        pred='writeOK' if copy else 'sealOK'
        dom='out schema src cap sch sl arg' if copy else 'out schema cap sch arg'
        obs='out src cap sch sl n a arg' if copy else 'out cap sch n a arg'
        reg=obs if copy else 'cap sch n a arg'
        spec=('n.toNat ≤ sl.toNat ∧ sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) (sf_offset l a.toNat + n.toNat)'
              if copy else 'sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) n.toNat')
        binding=f'{name}.observed {obs}'
        used='sf_offset l a.toNat + n.toNat' if copy else '(n.toNat : Int)'
        proof_size=('''rw [sourceOffset l arg a abi] at accept ⊢
    unfold sf_fits at accept
    have capLt := cap.isLt
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega''' if copy else '')
        sections.append(f"""theorem {'copy' if copy else 'seal'}Result (l : T_Layout) (arg a cap out schema src sch sl n : BitVec 64)
    (abi : arg.setWidth 32 = layout l) (valid : {name}.valid {dom} = true) :
    let r := {binding}
    r.1 = true ∧
    (({spec}) → r.2.1 = 1 ∧ r.2.2 = true ∧ (({name}.returned {reg}).toNat : Int) = {used}) ∧
    (¬ ({spec}) → r.2.1 = 0 ∧ r.2.2 = false ∧
      ∀ (α : Type) (effects : α → α) (old : α), applyCalls r.2.2 effects old = old) := by
  have checked := {name}.outcome arg a cap out schema src sch sl n valid
  simp only [Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨covers,tagged⟩,calls⟩,returned⟩ := checked
  have same := {guard} l arg a cap sch sl n abi
  refine ⟨covers,?_,?_⟩
  · intro accept
    have yes := same.mpr accept
    rw [yes] at tagged calls returned
    refine ⟨tagged,calls,?_⟩
    rw [returned]; simp only [if_true,decide_true]
    {proof_size}
  · intro reject
    have no : {name}.{pred} arg a cap sch sl n = false := Bool.eq_false_iff.mpr (fun h => reject (same.mp h))
    rw [no] at tagged calls
    exact ⟨tagged,calls,fun α _ _ => by simp only [applyCalls,calls,Bool.false_eq_true,if_false]⟩""")
    return (HERE/'header_writer_refusal.lean.inc').read_text().replace('CALLER_THEOREMS','\n\n'.join(sections))


def join_source():
    terms=[]
    for label in ('Plain','Padded'):
        namespace='HeaderSlot'+label
        vals='od sd out schema packed cap reg start n'
        terms.append(f"""theorem linked{label} (od sd out schema : BitVec 64) (packed : BitVec 128) (cap reg start n : BitVec 64)
    (xs ys : List Byte) (mem : BitVec 64 → Byte) (l : T_Layout) (capABI : xs.length = cap.toNat) (schemaABI : ys.length = 16)
    (layoutABI : tag l = reg.toNat) (memoryABI : represented xs ys mem out packed)
    (valid : {namespace}.domain {vals} = true) :
    let post := output xs ys l start.toNat n
    signedOutput xs ys post l start.toNat n ∧
    (∀ p, Written{label}.observed {vals} p (mem p) =
      (if (p-out).toNat < xs.length then atByte post (p-out).toNat else mem p)) ∧
    {namespace}.guards {vals} = true ∧ ({namespace}.windows {vals}).all ({namespace}.fits out cap) = true := by
  have h := valid
  unfold {namespace}.domain at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have lower : (40 : BitVec 64) ≤ start := by grind
  have upper : start ≤ cap := by grind
  have limit : n ≤ (67108864 : BitVec 64) := by grind
  have bounds : 40 ≤ start.toNat ∧ start.toNat ≤ xs.length := ⟨lower,by rw [capABI]; exact upper⟩
  refine ⟨sourcePost xs ys l start.toNat n bounds schemaABI limit (capABI ▸ cap.isLt),?_,{namespace}.checked {vals} valid⟩
  intro p
  rw [(Written{label}.joined {vals} p (mem p) valid).1]
  by_cases inside : (p-out).toNat < xs.length
  · rw [if_pos inside, output_at _ _ _ _ _ _ lower inside, source_effect _ _ _ _ _ _ lower,
      memoryABI.1 p inside,layoutABI,schemaCongr _ _ memoryABI.2]
  · rw [if_neg inside,retainedChecksumAndSuffix _ _ _ _ _ _ lower (Or.inr (by omega))]""")
    return (HERE/'header_writer_join.lean.inc').read_text().replace('NATIVE_POST','\n\n'.join(terms))


def source_control(core, stage, paths):
    """Change a real signed Core store, then prove the physical byte disagrees at offset zero."""
    from copy import deepcopy
    altered=deepcopy(core)
    fn=next(f for f in altered['fns'] if f['name']=={'module':'frame','name':'write_header'})
    literal=fn['body'][1]['kind']['Assign']['src']['Const']['Int']
    require(literal=={'ty':'U8','value':'78'},'expected signed N magic store')
    literal['value']='77'
    program=model(altered).split('theorem source_effect')[0].replace('Norito.Release.HeaderWriter','Norito.Release.HeaderWriterControl')
    source=program+'''
theorem changedCoreDisagrees :
    coreByte 0 40 0 (fun _ => 0) 0 0 = 77 ∧
    wire 0 40 0 (fun _ => 0) 0 0 = 78 ∧
    coreByte 0 40 0 (fun _ => 0) 0 0 ≠ wire 0 40 0 (fun _ => 0) 0 0 := by decide
end Norito.Release.HeaderWriterControl
'''
    return compile_module(stage,'HeaderWriterControl',source,paths)


def run(inputs, header, primitives, out):
    from frame_write import bind as writer_bind,mutation_controls
    from header_write import mutations
    from release import header_contract
    inputs,header,primitives,out=(p.resolve() for p in (inputs,header,primitives,out))
    out.mkdir(parents=True,exist_ok=True)
    image,core,_,ids=header_contract.inputs(*(inputs/p for p in ('image','core','artifact','ofuda','definitions')))
    source=bind_source(image,(inputs/'core').read_bytes(),(inputs/'artifact').read_bytes(),
                       (inputs/'ofuda').read_bytes(),(inputs/'source-replay.jsonl').read_bytes())
    require((header/'MakotoPkg/Defs.lean').read_bytes()==(inputs/'definitions').read_bytes(),'generated source definitions mismatch')
    for path in (header/'header-source.json',primitives/'frame-primitives.json'):
        require(json.loads(path.read_bytes())['image_sha256']==ids['image_sha256'],'input theorem checks another image')
    sym,word=bind(image,core)
    imports,_=linkage(image)
    cert=json.loads((inputs/'ofuda').read_bytes())
    post_ids={}
    for fn in ('write_header','seal_frame','write_frame'):
        post_ids[fn]=[o['id'] for o in cert['obligations'] if o['id'].startswith('frame::'+fn+'#') and o['class']=='postcondition']
        require(post_ids[fn],'signed function has no proved postconditions')
    physical=footprint(image,inputs/'artifact',out/'physical')
    require(physical['image_sha256']==ids['image_sha256'],'physical proof checked another image')
    lib=PIN/'.lake/build/lib/lean'
    paths=[out,header,primitives,primitives/'offset',primitives/'crc',lib]
    modules={}
    def lean(name,src):
        modules[name]={'source':compile_module(out,name,src,paths)}
    def sat(where,name,src):
        stages=out/where
        paths.insert(0,stages)
        modules[name]=sat_module(stages,name,src,paths)
    lean('HeaderWriterModel',model(core))
    sat('word','HeaderWordStore',word_projection(image,core))
    sat('bits','HeaderStoreWordBits',word_bits())
    for label in ('Plain','Padded'):
        paths.insert(0,out/'physical'/label)
        trace=Stores(image,word,imports,label=='Padded')
        sat(label,'Written'+label,native_source(trace,sym,label))
    names,callee_ids=writer_bind(image,core)
    controls={'native_header':mutations(image,core)}
    for mode in ('seal_frame','write_frame'):
        name,src,_,_=writer_refusal(image,core,mode)
        sat(mode,name,src)
        controls[mode]=mutation_controls(image,names[mode],callee_ids,mode)
    lean('HeaderWriterPost',post_source())
    lean('HeaderWriterRefusal',refuse_source())
    lean('HeaderWriterLink',join_source())
    actual=signed_clauses(core, 'header')
    lean('HeaderWriterClauses',clauses_source(actual))
    controls['changed_core_magic']=source_control(core,out,paths)
    result=dict(source=source,image_sha256=ids['image_sha256'],ofuda=ids['ofuda'],core=ids['core'],
                definitions_sha256=ids['source_sha256'],generated_clauses_sha256=sha(actual.encode()),
                modules=modules,controls=controls,source_postconditions=post_ids,
                caller_abi='valid, separated Darwin slice loans; normalized layout; arbitrary prior caller-owned memory',
                platform_contract='Darwin bzero clears its requested range; private call frames are separate from caller loans',
                private_writer={'name':'frame::write_header','result':'Unit','domain':'40 ≤ start ≤ capacity, schema.len = 16, payload ≤ 64 MiB',
                                'theorems':['plainPost','paddedPost'],
                                'preservation':'all caller memory outside written bytes, including checksum bytes 31..38 and the suffix at start'},
                public_writers={name:['sealResult','sealNonePost'] if name=='frame::seal_frame' else ['copyResult','copyNonePost']
                                for name in ('frame::seal_frame','frame::write_frame')},
                physical_receipt_sha256=sha((out/'physical/link-slot-header.json').read_bytes()),
                indirect_stores={'reached':len(physical['reached_indirect_stores']),'source_unreachable':len(physical['unreachable_on_source_domain'])})
    write_json(out/'header-writer.json',result)
    return result

def clauses_source(actual):
    proofs=[]
    for label in ('Plain','Padded'):
        args='od sd out schema packed cap reg start n'
        ns='HeaderSlot'+label
        proofs.append(f"""theorem {label.lower()}Post (od sd out schema : BitVec 64) (packed : BitVec 128) (cap reg start n : BitVec 64)
    (xs ys : List Byte) (mem : BitVec 64 → Byte) (l : T_Layout) (capABI : xs.length = cap.toNat) (schemaABI : ys.length = 16)
    (layoutABI : tag l = reg.toNat) (memoryABI : represented xs ys mem out packed) (valid : {ns}.domain {args} = true) :
    ∃ post : List Byte, privatePost (asSource xs) (asSource post) (asSource ys) l start.toNat n.toNat ∧
      (∀ p, Written{label}.observed {args} p (mem p) =
      (if (p-out).toNat < xs.length then atByte post (p-out).toNat else mem p)) ∧
      {ns}.guards {args} = true ∧ ({ns}.windows {args}).all ({ns}.fits out cap) = true := by
  obtain ⟨checked,bytes,guards,windows⟩ := linked{label} {args} xs ys mem l capABI schemaABI layoutABI memoryABI valid
  exact ⟨_,exactPrivatePost _ _ _ _ _ _ checked,bytes,guards,windows⟩""")
    return (HERE/'header_writer_clauses.lean.inc').read_text().replace('SIGNED_POST',actual).replace('PHYSICAL_SOURCE_POST','\n\n'.join(proofs))


def word_source(core):
    fn = next(f for f in core["fns"] if f["name"] == {"module": "frame", "name": "write_word"})
    return render("word-source", dict(ret=fn["ret"], public=fn["public"], ensures=len(fn["ensures"]),
                                      body=signed_clauses(core, "word-body"), clauses=signed_clauses(core, "word"),
                                      template=(HERE / "frame_word_source.lean.inc").read_text()))


def changed_store(image, core, out, paths):
    import struct

    fid = next(i for i, f in enumerate(core["fns"]) if f["name"] == {"module": "frame", "name": "write_word"})
    entries = image.core_entries(core)
    pc, code = entries[fid]
    edit = json.loads(render("word-edit", words(code)))
    changed = bytearray(code)
    offset = 4 * edit.pop("index")
    struct.pack_into("<I", changed, offset, edit["altered"])

    class ChangedImage:
        def core_entries(self, _):
            return {**entries, fid: (pc, bytes(changed))}

        def __getattr__(self, name):
            return getattr(image, name)

    control = render("word-control", word_projection(ChangedImage(), core, True))
    return dict(edit, pc=pc+offset, source=compile_module(out, "FrameWordRangeControl", control, paths))


def word_proofs(inputs, header, writers, out):
    from release import header_contract

    inputs, header, writers, out = (p.resolve() for p in (inputs, header, writers, out))
    out.mkdir(exist_ok=True, parents=True)
    image, core, _, ids = header_contract.inputs(*(inputs / p for p in ("image", "core", "artifact", "ofuda", "definitions")))
    signed = bind_source(image, (inputs / "core").read_bytes(), (inputs / "artifact").read_bytes(),
                         (inputs / "ofuda").read_bytes(), (inputs / "source-replay.jsonl").read_bytes())
    require((header / "MakotoPkg/Defs.lean").read_bytes() == (inputs / "definitions").read_bytes(),
            "header and general word store inputs differ")
    writer = json.loads((writers / "header-writer.json").read_bytes())
    obligations = json.loads((inputs / "ofuda").read_bytes())["obligations"]
    report = json.loads(render("word-inputs", dict(ids=ids, writer=writer, obligations=obligations)))
    paths = [out, out / "native", writers, writers / "bits", header, PIN / ".lake/build/lib/lean"]
    sat = sat_module(out / "native", "FrameWordRange", word_projection(image, core, True), paths)
    checked = compile_module(out, "FrameWordSource", word_source(core), paths)
    report.update(source=signed, image_sha256=ids["image_sha256"], ofuda=ids["ofuda"], core=ids["core"],
                  proof=checked, native=sat, control=changed_store(image, core, out, paths))
    write_json(out / "frame-word.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check the linked word store against its signed postconditions.")
    parser.add_argument("frame_proofs", type=Path, help="frame archive containing inputs and header")
    parser.add_argument("writers", type=Path, help="directory containing header-writer.json")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    report = word_proofs(args.frame_proofs / "inputs", args.frame_proofs / "header", args.writers, args.out)
    print(f"Checked {report['private_routine']} against all of its signed postconditions.")
