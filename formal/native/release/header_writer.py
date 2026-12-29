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
from core_binding import encoded, replay, run_checker, frame_inputs, frame_packet, header_replay
from macho import PIN,words
from macho import Image,require
from norito import bind_source, signed_clauses, sha,write_json
from release.acyclic_progress import compile_module


def model(core):
    table={f['name']['name']:i for i,f in enumerate(core['fns']) if f['name']['module']=='frame'}
    fn=core['fns'][table['write_header']]
    require(not fn['public'] and fn['ret']=='Unit' and [p['mode'] for p in fn['params']]==['RefMut','Ref','Value','Value','Value'],'changed header interface')
    code=signed_clauses(core, 'header-body')
    js=[0,1,2,3,4,5,22,39]
    return ((HERE/'header_writer_model.lean.inc').read_text().replace('CORE_BODY',code)
            .replace('HAVE_EQUIVALENCES','\n  '.join(f'have h{j} : j={j} ↔ j.toNat={j} := eql j {j} (by decide)' for j in js))
            .replace('J_BYTE_EQUIVALENCES',','.join('h'+str(j) for j in js)))


def native_source(image, core, label):
    packet = frame_packet(image, core, "write_header", "header-written", label.lower())
    packet.update(template=(HERE/"term_projection/header_written.lean.inc").read_text(),
                  audit=(HERE.parent/"core_axioms.lean.inc").read_text())
    return render("header-written", packet)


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


def term_record(mode, terms, roots, **data):
    if mode in ("refusal", "actions", "word", "open-result", "open-calls"):
        data["audit"] = (HERE.parent / "core_axioms.lean.inc").read_text()
    data["vars"] = list(terms.vars)
    data["lines"] = [(term.name, term.width, expression) for term, expression in terms.lines]
    data["roots"] = roots if mode == "bindings" else [[term.name for term in group] for group in roots]
    return data


def projection(mode, terms, roots, **data):
    return render(mode, term_record(mode, terms, roots, **data))


def primitive_terms(image, core, fn, pc, raw):
    from core_arm import run as machine
    from core_expr import Terms
    from core_source import inputs

    terms = Terms()
    _, registers, domain = inputs(core, fn, terms)
    paths, rejected = machine(raw, registers, terms, domain, 64, False, pc, image)
    require(paths and not rejected, 'partial primitive machine model')
    return term_record('primitive', terms, [terms.outcomes(paths, 64)])


def primitive_projection(image, core, fn, pc, raw, name):
    return render('primitive', dict(primitive_terms(image, core, fn, pc, raw), name=name))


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


def writer_refusal(image, core, mode):
    packet = frame_packet(image, core, mode, "refusal")
    packet["audit"] = (HERE.parent/"core_axioms.lean.inc").read_text()
    return tuple(json.loads(render("refusal", packet)))


def actions(image, core, mode):
    packet = frame_packet(image, core, mode, "actions")
    packet["audit"] = (HERE.parent/"core_axioms.lean.inc").read_text()
    return tuple(json.loads(render("actions", packet)))


def admission(mode):
    data = dict(seal=mode == "seal_frame", audit=(HERE.parent / "core_axioms.lean.inc").read_text())
    return tuple(json.loads(render("admission", data)))


def parts_source():
    return render("parts", dict(template=(HERE / "frame_success.lean.inc").read_text()))


def missing_call_controls(image, core, mode):
    table, links = frame_inputs(image, core, mode)
    selection = json.loads(table)
    entries = selection["entries"]
    targets = [entries["frame::write_header"]["base"], json.loads(links)[0][0],
               entries["frame::write_word"]["base"]]
    data = dict(entries["frame::" + mode], targets=targets)
    selection["edits"] = json.loads(render("calls", data))
    return json.loads(run_checker("frame_trace", [mode], [encoded(selection), links],
                                  trailing=["missing-controls"]))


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
    from core_binding import header_inputs
    inputs,header,primitives,out=(p.resolve() for p in (inputs,header,primitives,out))
    out.mkdir(parents=True,exist_ok=True)
    image,core,_,ids=header_inputs(*(inputs/p for p in ('image','core','artifact','ofuda','definitions')))
    source=bind_source(image,(inputs/'core').read_bytes(),(inputs/'artifact').read_bytes(),
                       (inputs/'ofuda').read_bytes(),(inputs/'source-replay.jsonl').read_bytes())
    require((header/'MakotoPkg/Defs.lean').read_bytes()==(inputs/'definitions').read_bytes(),'generated source definitions mismatch')
    for path in (header/'header-source.json',primitives/'frame-primitives.json'):
        require(json.loads(path.read_bytes())['image_sha256']==ids['image_sha256'],'input theorem checks another image')
    cert=json.loads((inputs/'ofuda').read_bytes())
    post_ids={}
    for fn in ('write_header','seal_frame','write_frame'):
        post_ids[fn]=[o['id'] for o in cert['obligations'] if o['id'].startswith('frame::'+fn+'#') and o['class']=='postcondition']
        require(post_ids[fn],'signed function has no proved postconditions')
    physical=header_replay("slots",image,inputs/'artifact',out/'physical')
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
        sat(label,'Written'+label,native_source(image,core,label))
    controls={'native_header':frame_packet(image,core,"write_header")[-1]["mutation_checks"]}
    for mode in ('seal_frame','write_frame'):
        name,src,_,_=writer_refusal(image,core,mode)
        sat(mode,name,src)
        controls[mode]=frame_packet(image,core,mode)[-1]["mutation_checks"]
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
    from core_binding import header_inputs

    inputs, header, writers, out = (p.resolve() for p in (inputs, header, writers, out))
    out.mkdir(exist_ok=True, parents=True)
    image, core, _, ids = header_inputs(*(inputs / p for p in ("image", "core", "artifact", "ofuda", "definitions")))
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
