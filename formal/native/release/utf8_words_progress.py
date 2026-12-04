"""Prove entry-to-RET progress of the private linked SIMD UTF-8 scanner on its source span domain."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from flow import linkage, literal, signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.utf8_progress import certificate, module_source, rank_theorems
from release.utf8_progress_scalar import proposals
from utf8 import Routine, Simd, run as verify_utf8

NAME = "simdutf8::utf8_words"
# Offsets in the release clone. The prologue theorem checks both valid-span
# successors. The decoded vector table checks its only scalar dispatch.
FAST, EMPTY, HEAD = 0x2c8, 0x3c, 0x478


def run(image, core, out, utf8, *, vector=None, scalar=None):
    out, utf8 = out.resolve(), utf8.resolve()
    out.mkdir(exist_ok=True, parents=True)
    fingerprint = sha(image.data)
    previous = get_report(utf8, 'utf8-complete.json', fingerprint)
    vector = (vector or utf8/'vector').resolve()
    scalar = (scalar or utf8/'scalar').resolve()
    deps = [out, vector, scalar]
    entries = image.core_entries(core)
    by_name = {'::'.join(core['fns'][i]['name'][k] for k in ('module', 'name')): (pc, raw)
               for i, (pc, raw) in entries.items()}
    base, raw = by_name[NAME]
    ref, refraw = by_name['simdutf8::valid_utf8']
    imports, _ = linkage(image)
    require(ref == previous['start'], 'wrong public validator in scan proof')
    native = verify_utf8(image,core,release=True)
    semantics = native[NAME]
    memcpy, = [p for p,n in imports.items() if n == '_memcpy']
    public = words(refraw)
    expected, _ = module_source(ref,public,memcpy,*certificate(ref,public,memcpy))
    require((vector/'Utf8Progress.lean').read_bytes() == expected.encode(),
            'vector decoder or public control certificate differs from its linked code')
    # The scalar transition rule is shared with the public validator. Its
    # exact implementation and the vector decoder enter the Lean proof closure.
    require((scalar/'Utf8ScalarModel.lean').read_bytes() == (HERE/'utf8_progress_scalar.lean.inc').read_bytes(),
            'scalar semantics differs from the checked public decoder')
    source = (HERE/'utf8_words.lean.inc').read_text()
    compile_module(out, 'WordsModel', source, deps)
    code = words(raw)
    ops, iv, credit, dead = certificate(base, code, memcpy, entries=(FAST, EMPTY, HEAD))
    scale = 1 + max(credit.values())
    setup = ['import WordsModel', 'namespace Norito.Release.WordScan',
             'open Norito.Release.Utf8Progress (Op Row rank Safe eval)',
             'set_option maxHeartbeats 6000000', 'set_option maxRecDepth 32768',
             'set_option linter.unusedVariables false', 'set_option linter.unusedSimpArgs false',
             f'def raw : Array Nat := {literal(code)}', f'def scale : Nat := {scale}']
    setup.extend(rank_theorems(base, memcpy, base+HEAD, ops, iv, credit, dead, 'wordDecode'))
    # The scalar CBZ success edge enters the ordinary empty-span epilogue.
    # Its failure edge reaches a separate false-result epilogue near the end.
    good = (EMPTY+20)//4
    bad = (0x51c+24)//4
    tail_rows, _, roots, reached = proposals(code, head=HEAD//4, returns={good,bad}, dispatch=None)
    maximum = max(roots)
    setup += [f'def scalarRanks : Array Nat := {literal(tail_rows,hex)}',
              f'def scalar := tailOp raw {good} {bad}',
              'end Norito.Release.WordScan']
    compile_module(out, 'WordsImage', '\n'.join(setup)+'\n', deps)

    live = [i for i,row in enumerate(tail_rows) if row]
    def check(part):
        name = f'WordsTailRows{part}'
        lines = ['import WordsImage', 'namespace Norito.Release.WordScan',
                 'set_option maxHeartbeats 0', 'set_option maxRecDepth 32768']
        for pc in live[part::4]:
            lines.append(f'theorem at{pc} : validRow scalar scalarRanks {pc} = true := by decide +kernel')
        lines.append('end Norito.Release.WordScan')
        compile_module(out, name, '\n'.join(lines)+'\n', deps)
        return name
    with ThreadPoolExecutor(max_workers=2) as pool:
        chunks = list(pool.map(check,range(4)))
    lines = [*('import '+name for name in chunks), 'import Lean', 'namespace Norito.Release.WordScan',
             'open Norito.Release.Utf8Progress (Reaches rank exits)',
             'open Norito.Release.Utf8Scalar (pack height)',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 65536', 'set_option linter.unusedSimpArgs false',
             f'def liveRows : List Nat := {live}',
             'theorem checkedTail : (List.range scalarRanks.size).all (validRow scalar scalarRanks) = true := by',
             '  have sparse : (List.range scalarRanks.size).filter (fun i => scalarRanks[i]! != 0) = liveRows := by decide +kernel',
             '  apply List.all_eq_true.mpr', '  intro i hi',
             '  by_cases none : scalarRanks[i]?.getD 0 = 0',
             '  · simp [validRow,none]', '  · have inside := List.mem_range.mp hi',
             '    have put : i ∈ liveRows := by',
             '      rw [← sparse, List.mem_filter]; refine ⟨hi,?_⟩',
             '      simpa [getElem!_pos scalarRanks i inside,Array.getElem?_eq_getElem inside] using none',
             '    simp only [liveRows,List.mem_cons,List.not_mem_nil,or_false] at put',
             '    rcases put with '+' | '.join('rfl' for _ in live)]
    lines.extend(f'    · exact at{pc}' for pc in live)
    lines += [f'theorem roots : (List.range 16).all (fun n => n == 0 || (0 < height scalarRanks (pack {HEAD//4} n 0 0) && '
              f'height scalarRanks (pack {HEAD//4} n 0 0) ≤ {maximum})) = true := by decide +kernel',
              f'theorem scalarReturns (n : Nat) (lo : 0 < n) (hi : n < 16) (byte : Nat → Bool) :',
              f'    ∃ dt r, TailRun scalar byte (pack {HEAD//4} n 0 0) dt r ∧ dt ≤ {maximum} := by',
              '  have h := List.all_eq_true.mp roots n (List.mem_range.mpr hi)',
              '  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h',
              '  obtain ⟨pos,bound⟩ := h.resolve_left (by omega)',
              '  obtain ⟨dt,r,done,cap⟩ := tailSound checkedTail pos byte',
              '  exact ⟨dt,r,done,by omega⟩',
              f'def entry (first last size : Nat) := Norito.Release.TextImports.wordsPrelude {base} (raw.extract 0 15).toList first last size',
              'theorem starts (first last size : Nat) (inside : first ≤ last ∧ last ≤ size) :',
              f'    entry first last size = some (if first = last then {base+EMPTY} else {base+FAST}) := by',
              '  rcases inside with ⟨lo,hi⟩',
              f'  change some (if last < first then {base+84} else if size < last then {base+84} else',
              f'    if last-first != 0 then {base+FAST} else {base+EMPTY}) = _',
              '  simp only [Nat.not_lt.mpr lo, Nat.not_lt.mpr hi, ↓reduceIte]',
              '  by_cases same : first = last',
              '  · simp [same]',
              '  · have positive : last-first ≠ 0 := by omega',
              '    simp [same,positive]',
              f'def cost (pc : Nat) := if (raw[(pc-{base})/4]?.getD 0) &&& 0xffc003ff = 0xf100005f then 2 else 1',
              'theorem nativeReturns (first last size : Nat) (inside : first ≤ last ∧ last ≤ size ∧ size < 2^64)',
              '    (pick : Nat → Nat → Bool) (clobber : Nat → BitVec 64) (byte : Nat → Bool) :',
              '    ∃ pc dt, entry first last size = some pc ∧',
              f'      WholeRun decodedTable cost scalar {HEAD//4} pick clobber byte pc (last-first) dt ∧',
              f'      15+dt ≤ {2*scale}*(last-first)+{15+2*scale+maximum} := by',
              '  let pc := if first = last then '+str(base+EMPTY)+' else '+str(base+FAST),
              '  have begun : entry first last size = some pc := starts first last size ⟨inside.1,inside.2.1⟩',
              f'  have ranked : Reaches decodedTable ({scale}*(last-first)+{scale}) pc (last-first) := by',
              '    rw [authenticated]; dsimp [pc]; split <;> rename_i h']
    for loc in (base+EMPTY,base+FAST):
        lines += [f'    · apply exits table scale safe _ _ _ r{loc} rfl <;> simp [r{loc},rank,scale] <;> omega']
    lines += ['  have small : ∀ atPC, cost atPC ≤ 2 := by intro atPC; unfold cost; split <;> decide',
              '  obtain ⟨dt,done,cap⟩ := complete small scalarReturns pick clobber byte ranked',
              '  exact ⟨pc,dt,begun,done,by omega⟩']
    branch, = [p for p,o in ops.items() if o[0]=='choose']
    witness = Simd(Routine(base,raw), image)
    witness.data = [255]*64
    witness.x[1] = 0
    start_load, = [j for j,w in enumerate(code) if w == 0xad400420]
    witness.run(start_load*4,branch-base)
    require(witness.reads == [(0,32),(32,32)]
            and witness.x[8] == ('le32',(('max',(255,)*16),0,0,0)),
            'concrete 64-byte input did not take the linked high-bit branch')
    i = (branch-base)//4
    word = code[i] & ~(0x3fff<<5)
    known = [base+FAST]
    while known[-1] != branch:
        kind,*args = ops[known[-1]]
        require(kind in ('next','atLeast'), 'unexpected high-bit witness prefix')
        known.append(args[0] if kind=='next' else args[1] if 64>=args[0] else args[2])
        require(len(known)<40,'cyclic high-bit witness')
    lines += [f'def bad := raw.set! {i} {word}',
              f'theorem altered : wordDecode bad {base} {memcpy} {base+HEAD} {branch} = some (.choose {branch} {branch+4}) := by decide +kernel',
              'def follows : List Nat → Bool',
              '  | [] => false | [_] => true | p :: q :: more => match decodedTable p with',
              '    | some r => match Norito.Release.Utf8Progress.eval r.op 64 true 0 with',
              '      | .next dst n => dst == q && n == 64 && follows (q::more) | _ => false',
              '    | none => false',
              f'theorem reached : entry 0 64 64 = some {base+FAST} ∧ follows {known} = true ∧',
              '    ((List.replicate 16 (255 : Nat)).foldl max 0 &&& 128) ≠ 0 := by decide +kernel',
              f'def changed p := if p={branch} then some {{r{branch} with op := .choose {branch} {branch+4}}} else table p',
              f'theorem infinite (fuel : Nat) : ¬ Reaches changed fuel {branch} 64 := by',
              '  induction fuel with | zero => simp [Reaches] | succ n ih =>',
              '    rintro ⟨r,h,all⟩; simp [changed] at h; subst r; exact ih (all true 0)',
              'end Norito.Release.WordScan', 'open Lean in','run_cmd do',
              '  for n in [``Norito.Release.WordScan.nativeReturns,``Norito.Release.WordScan.infinite,``Norito.Release.WordScan.reached] do',
              '    for ax in ← collectAxioms n do',
              '      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected dependency {ax}"',
              '#print axioms Norito.Release.WordScan.nativeReturns']
    proof = compile_module(out, 'WordsComplete', '\n'.join(lines)+'\n', deps)
    result={'image_sha256':fingerprint,'name':NAME,'start':base,'machine_sha256':sha(raw),'words':len(code),
            'reachable_semantics_words':semantics,'scalar_states':reached,'vector_rows':len(ops),
            'scalar_maximum':maximum,'linear_bound':{'scale':scale*2,'constant':15+scale*2+maximum},
            'domain':'typed start ≤ end ≤ slice length, nonwrapping readable slice, private 160-byte Darwin stack and returning memcpy',
            'mutation':{'pc':branch,'original_word':code[i],'replacement_word':word,'span_bytes':64},
            'proof_sha256':proof}
    write_json(out/'utf8-words-progress.json',result)
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out','utf8'):
        cli.add_argument(key,type=Path)
    cli.add_argument('--vector',type=Path)
    cli.add_argument('--scalar',type=Path)
    a=cli.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.utf8,vector=a.vector,scalar=a.scalar))
