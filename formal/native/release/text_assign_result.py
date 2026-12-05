"""Bind the Darwin ARM64 Text assignment and its UTF-8 callee to the signed package."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, PIN
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.module_identity import check_archive, objects, stale_archive_control
from release.normal_effects import proof_directory
from text_object import bind, release_assign
from utf8 import Routine


def signed_clauses(core, fn):
    require(fn['public'] and fn['ret'] == 'Bool' and fn['params'] ==
            [{'local': 0, 'mode': 'RefMut'}, {'local': 1, 'mode': 'Ref'}], 'changed assignment ABI')

    def expr(term):
        kind = term['kind']
        if kind == 'Result':
            return '(ok = true)'
        (op, value), = kind.items()
        if op == 'Local':
            return ['after', 'input'][value]
        if op in ('View', 'Lift'):
            return expr(value)
        if op == 'Old':
            require(value['kind'] == {'Local': 0}, 'unexpected old assignment expression')
            return 'before'
        if op == 'Int':
            require(value.isdigit(), 'invalid integer literal')
            return '(' + value + ' : Int)'
        if op == 'Bound':
            return 'b' + str(value)
        if op == 'Binary':
            tag, left, right = value
            infix = {'And':'∧', 'Or':'∨', 'Eq':'=', 'Le':'≤', 'Lt':'<', 'Implies':'→'}[tag]
            if tag == 'Eq' and left['ty'] == 'Bool':
                infix = '↔'
            return f'({expr(left)} {infix} {expr(right)})'
        if op == 'Field':
            base, idx = value
            ty = core['types'][base['ty']['Struct']]['Struct']
            require(ty['name'] == {'module':'text','name':'Text'}, 'wrong field source')
            return f"({expr(base)}).f_{ty['fields'][idx]['name']}"
        if op == 'Call':
            fid, args = value
            require(core['spec_fns'][fid]['name'] == {'module':'simdutf8','name':'accepts'},
                    'unknown signed predicate')
            return '(MakotoPkg.m_simdutf8.sf_accepts ' + ' '.join(map(expr, args)) + ')'
        if op == 'If':
            test, yes, no = map(expr, value)
            return f'(if {test} then {yes} else {no})'
        if op == 'SeqLen':
            return '(Makoto.Seq.len ' + expr(value) + ')'
        if op in ('SeqIndex', 'SeqSubrange'):
            name = 'get' if op == 'SeqIndex' else 'subrange'
            return '(Makoto.Seq.' + name + ' ' + ' '.join(map(expr, value)) + ')'
        if op == 'Forall':
            (b,), body = value
            lo, hi = map(expr, b['range'])
            return f"(∀ b{b['id']} : Int, {lo} ≤ b{b['id']} ∧ b{b['id']} < {hi} → {expr(body)})"
        if op == 'Let':
            b, rhs, body = value
            return f"(let b{b['id']} : Int := {expr(rhs)}; {expr(body)})"
        raise ValueError('unsupported assignment contract expression ' + op)

    clauses = fn['ensures']
    require(len(clauses) == 4 and all(c['origin'] == 'SpecFile' for c in clauses),
            'expected the four public Text assignment postconditions')
    return ('def signedPost (before after : MakotoPkg.m_text.T_Text) (input : List Int) (ok : Bool) : Prop :=\n  '
            + ' ∧\n  '.join(expr(c['prop']) for c in clauses))


def run(public_file, out):
    report_bytes = public_file.read_bytes()
    public = json.loads(report_bytes)
    archive = proof_directory(public_file, public)
    inputs = archive / 'inputs'
    image = Image(inputs / 'image')
    raw = (inputs / 'core').read_bytes()
    core = json.loads(raw)
    signed = bind_source(image, raw, (inputs/'artifact').read_bytes(), (inputs/'ofuda').read_bytes(),
                         (inputs/'source-replay.jsonl').read_bytes())
    require(public['signed'] == signed and public['image_sha256'] == sha(image.data), 'different UTF-8 source or image')
    bind(core)
    fids = {(f['name']['module'], f['name']['name']): i for i, f in enumerate(core['fns'])}
    entries = image.core_entries(core)
    caller_id = fids['text', 'assign']
    fn = core['fns'][caller_id]
    start, code = entries[caller_id]
    callee = entries[fids['simdutf8', 'valid_utf8']][0]
    imports, _ = linkage(image)
    observed = {}
    words = release_assign(Routine(start,code), callee, imports, observed)
    controls = []
    for offset, bit in [(0x10, 5), (0x18, 10), (0x1c, 16), (0x20, 24), (0x3c, 10),
                        (0x40, 0), (0x44, 5), (0x48, 0), (0x4c, 0), (0x50, 0),
                        (0x54, 5), (0x68, 12), (0x70, 0), (0xa8, 0), (0x140, 5),
                        (0x144, 5), (0x148, 5)]:
        changed = bytearray(code)
        old, = struct.unpack_from('<I', changed, offset)
        new = old ^ (1 << bit)
        struct.pack_into('<I', changed, offset, new)
        try:
            release_assign(Routine(start,changed), callee, imports, {})
        except ValueError as exc:
            controls.append(dict(pc=start+offset,original=old,replacement=new,reason=str(exc)))
        else:
            raise ValueError(f'accepted changed assignment at {offset:#x}')
    out.mkdir(exist_ok=True, parents=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=out.resolve()))
    paths = [stage,archive,archive/'full-word',archive/'block',archive/'block/words',PIN/'.lake/build/lib/lean']
    check_archive(public, archive, paths)
    heap = compile_module(stage, 'SpanHeap', (HERE/'span_heap.lean.inc').read_text(), paths)
    post = signed_clauses(core, fn)
    template = (HERE/'text_assign_result.lean.inc').read_text()
    source = template.replace('SIGNED_POST',post).replace('MACHINE_SHIFT',str(observed['shift'])).replace(
        'MACHINE_OFFSET',str(observed['used']))
    proof = compile_module(stage,'TextAssignResult',source,paths)
    altered = deepcopy(fn)
    def change_bound(term):
        kind = term.get('kind') if isinstance(term,dict) else None
        if kind == {'Int':'65535'}:
            term['kind'] = {'Int':'65534'}
            return 1
        if isinstance(term,dict):
            return sum(change_bound(v) for v in term.values())
        if isinstance(term,list):
            return sum(change_bound(v) for v in term)
        return 0
    require(change_bound(altered['ensures'][0]['prop'])==1,'missing size boundary')
    wrong = signed_clauses(core, altered)
    ctrl = compile_module(stage,'TextAssignControl', '''import TextAssignResult
namespace Norito.Release.TextAssignControl
''' + wrong + '''
theorem changedLimit (before after : MakotoPkg.m_text.T_Text) (input : List Int)
    (maxSize : Makoto.Seq.len input = 65535) :
    ¬signedPost before after input true := by
  intro bad
  have impossible := (bad.1.mp rfl).1
  omega
/-- The source accepts a maximal object filled with ASCII NULs. Lowering the
    public size bound by one rejects this very same assignment. -/
theorem maximumASCII (before : MakotoPkg.m_text.T_Text) :
    let input := List.replicate 65535 (0 : Int)
    let after : MakotoPkg.m_text.T_Text := ⟨input,65535⟩
    TextAssignResult.signedPost before after input true ∧ ¬signedPost before after input true := by
  let xs := List.replicate 65535 (0 : SpanHeap.Byte)
  let input := List.replicate 65535 (0 : Int)
  have rep (n : Nat) : Utf8Pack.source (List.replicate n (0 : SpanHeap.Byte)) = List.replicate n (0 : Int) := by
    simp [Utf8Pack.source]
  have repr : Utf8Pack.source xs = input := rep _
  have length : Makoto.Seq.len input = 65535 := Makoto.Seq.len_replicate ..
  have clear : ∀ i : Int, 0 ≤ i ∧ i < Makoto.Seq.len (Utf8Pack.source xs) →
        Makoto.Seq.get (Utf8Pack.source xs) i < 128 := by
    rw [repr,length]
    intro i hi
    rw [Makoto.Seq.get_replicate _ _ hi.1 hi.2]
    decide
  have accepted := TextAssignResult.ascii xs clear
  rw [repr] at accepted
  have whole (n : Nat) : Makoto.Seq.subrange (List.replicate n (0 : Int)) 0 n = List.replicate n (0 : Int) := by
    simp [Makoto.Seq.subrange]
  have full : Makoto.Seq.subrange input 0 65535 = input := whole 65535
  dsimp only
  refine ⟨⟨?_,fun _ => rfl,?_,?_⟩,changedLimit _ _ input length⟩
  · exact ⟨fun _ => ⟨by change Makoto.Seq.len input≤65535;omega,accepted⟩,fun _ => rfl⟩
  · intro two; change Makoto.Seq.len input=2 at two; omega
  · exact ⟨⟨length.symm,by change 65535≤Makoto.Seq.len input;omega⟩,full⟩
end Norito.Release.TextAssignControl
''',paths)
    check_archive(public, archive, paths)
    result = dict(public_receipt_sha256=sha(report_bytes),signed=signed,image_sha256=sha(image.data),
                  entry='text::assign',start=start,validator=callee,machine_sha256=sha(code),
                  function_words=len(code)//4,reachable_words=words,observed=observed,native_controls=controls,
                  signed_post_sha256=sha(post.encode()),source_control_sha256=ctrl,span_heap_sha256=heap,
                  proof_sha256=proof,proof_directory=stage.name,theorem='Norito.Release.TextAssignResult.verified',
                  compiled_modules=objects(stage,paths),stale_module_control=stale_archive_control(stage,paths),
                  domain='Darwin arm64 mapped nonwrapping mutable Text, disjoint immutable slice and descriptor, '
                         'private native stack, returning Darwin memcpy.')
    write_json(stage/'text-assign-result.json', result)
    write_json(out/'text-assign-result.json', result)
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path)
    cli.add_argument('out',type=Path)
    args=cli.parse_args()
    result=run(args.public,args.out)
    print(result['theorem'],result['reachable_words'],len(result['native_controls']))
