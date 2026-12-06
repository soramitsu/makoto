"""Verify the CRC-only vector block schedule and its physical input footprint."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_success_imports import validated_imports
from release.module_identity import closure, assert_objects

# Physical PCs are local instruction indices in _mk_crc64_xz_copy. The contract
# for each entry lists the pending, already-loaded bytes ahead of x10, the
# admitted x11 interval and any x14 value required by a following comparison.
BLOCKS = [
 (675,0,0,None,None,'0','[.subTmp 112,.branch 3 950]'),
 (677,0,112,None,112,'112','[.cmp true 128,.branch 3 863]'),
 (683,112,240,None,112,'128','[.consume 240,.cmp false 256,.branch 3 777]'),
 (691,0,256,None,None,'0','[.forget,.forget,.forget,.forget]'),
 (701,0,256,None,None,'256','[.consume 256,.cmp false 255,.branch 8 701]'),
 (777,0,0,255,None,'0','[.forget,.forget,.forget,.forget,.cmp false 128,.branch 3 865]'),
 (821,0,128,255,None,'0','[]'),
 (822,0,128,255,None,'128','[.consume 128,.cmp false 127,.branch 8 822]'),
 (862,0,0,127,None,'0','[.jump 865]'),
 (863,112,112,239,112,'0','[.fromTemp]'),
 (865,0,0,127,None,'0','[.forget,.forget,.forget,.forget,.cmp false 63,.branch 9 914]'),
 (893,0,64,127,None,'64','[.consume 64]'),
 (914,0,0,63,None,'0','[.forget,.forget,.forget,.forget,.subTmp 32,.branch 3 945]'),
 (934,0,32,63,32,'32','[.fromTemp]'),
 (945,0,0,31,None,'0','[]'),
 (950,0,0,111,None,'0','[.cmp false 16,.branch 3 961]'),
 (952,0,16,111,None,'0','[]'),
 (953,0,16,111,None,'16','[.consume 16,.cmp false 15,.branch 8 953]'),
 (961,0,0,15,None,'0','[]')]
END=973
MOVED={683:240,701:256,822:128,863:112,893:64,934:32,953:16}


def module(code):
    generated=['def raw : Nat → Option (List Nat)']
    clauses=['def rows : Nat → Option (Nat × Row)']
    constraints=['def inv (pc n : Nat) (s : State) : Prop :=','  s.ptr+s.left=n ∧ n<2^64 ∧ match pc with']
    for (p,d,low,high,tmp,width,ops),end in zip(BLOCKS,[r[0] for r in BLOCKS[1:]]+[END]):
        generated.append(f'  | {p} => some [{",".join(hex(x) for x in code[p:end])}]')
        clauses.append(f'  | {p} => some ({end},⟨{ops},{MOVED.get(p,0)},(List.range {width}).map ({d}+·)⟩)')
        inv=([f'{low}≤s.left'] if low else [])+([f's.left≤{high}'] if high is not None else [])+([f's.tmp=some (s.left-{tmp})'] if tmp else [])
        constraints.append(f'  | {p} => '+ (' ∧ '.join(inv) or 'True'))
    generated+=['  | _ => none',*clauses,'  | _ => none',*constraints,f'  | {END} => s.left<16 ∧ True','  | _ => False',
                'def debt (p : Nat) : Nat := if p=683 ∨ p=863 then 112 else 0']
    proofs=[]
    for (p,d,low,high,tmp,width,ops),end in zip(BLOCKS,[r[0] for r in BLOCKS[1:]]+[END]):
        generated+=[f'theorem raw{p} : (raw {p}).bind (project {p}) = ((rows {p}).map Prod.snd) ∧',
                    f'    (raw {p}).get!.length = {end-p} := by decide +kernel']
        threshold={675:112,677:240,683:496,701:512,777:128,822:256,865:64,914:32,950:16,953:32}
        proofs += [f'theorem step{p} (n : Nat) (s : State) (ok : inv {p} n s) : law {p} n s := by',
                   '  obtain ⟨ptr,left,tmp⟩ := s',
                   '  obtain ⟨total,lim,bounds⟩ := ok',
                   '  try dsimp only at total bounds',
                   '  try simp only [inv] at bounds']
        targets={675:(950,677),677:(863,683),683:(777,691),701:(777,701),777:(865,821),822:(862,822),
                 865:(914,893),914:(945,934),950:(961,952),953:(961,953)}
        t = 'some (subWord left 112)' if p==675 else 'some (subWord left 32)' if p==914 else 'none' if '.forget' in ops else 'tmp'
        sub={683:240,701:256,822:128,863:112,893:64,934:32,953:16}.get(p,0)
        st=f'⟨ptr+{MOVED.get(p,0)},left-{sub},{t}⟩'
        default=865 if p==862 else end
        if p in threshold:
            proofs += [f'  by_cases below : left<{threshold[p]}']
        for q in targets.get(p,(default,)):
            pref = '  · ' if p in targets else '  '
            space = '    ' if p in targets else '  '
            proofs += [pref+f'refine ⟨{q},{st},_,_,_,_,?_,rfl,by decide,rfl,by decide +kernel,?_,?_,?_,?_⟩',
                       space+'all_goals simp_all [step,rows,execOps,flag,subWord,inv,used,amount,debt,measure]',
                       space+'all_goals repeat\' first | split | split at *',
                       space+'all_goals (try simp_all) <;> omega']
    pcs=[p for p,*_ in BLOCKS]
    proofs += ['theorem reachable {p n s} (valid : inv p n s) (openPC : p≠CrcLaneImage.readExit) :',
               '    '+' ∨ '.join('p='+str(p) for p in pcs)+' := by',
               '  have domain := valid.2.2','  unfold CrcLaneImage.readExit at openPC',
               '  split at domain <;> simp_all',
               'theorem rawAt {p n s} (valid : inv p n s) (openPC : p≠CrcLaneImage.readExit) :',
               '    (raw p).bind (project p) = (rows p).map Prod.snd := by',
               '  rcases reachable valid openPC with '+' | '.join('rfl' for p in pcs)]
    proofs += [f'  · exact raw{p}.1' for p in pcs]
    proofs += ['theorem fallThrough {p n s r fall ws} (valid : inv p n s) (openPC : p≠CrcLaneImage.readExit)',
               '    (code : raw p=some ws) (row : rows p=some (fall,r)) : fall=p+ws.length := by',
               '  rcases reachable valid openPC with '+' | '.join('rfl' for p in pcs)]
    for p in pcs:
        proofs += [f'  · simp only [raw,rows,Option.some.injEq,Prod.mk.injEq] at code row',
                   f'    rw [←row.1,←code]; rfl']
    proofs += ['theorem laws {p n s} (valid : inv p n s) (openPC : p≠CrcLaneImage.readExit) : law p n s := by',
           '  rcases reachable valid openPC with '+' | '.join('rfl' for _ in pcs)]
    proofs += [f'  · exact step{p} n s valid' for p in pcs]
    controls=[(675,676,0xb,'branch condition'),(701,774,0x400,'remaining count'),
              (822,822,0x8000,'SIMD pair offset'),(953,953,0x20,'source base'),
              (934,938,0x8000,'post-index stride')]
    for p,pc,mask,label in controls:
        w=code[pc] ^ mask
        generated.extend([f'/-- A changed {label} must fail the original projection. -/',
                          f'theorem changed{pc} : project {p} ((raw {p}).get!.set {pc-p} {hex(w)}) ≠',
                          f'    ((rows {p}).map Prod.snd) := by decide +kernel'])
    return (HERE/'crc_read_schedule.lean.inc').read_text().replace('GENERATED','\n'.join(generated)).replace('LAWS','\n'.join(proofs))


def run(image_file, frame_file, out):
    frame, root = validated_imports(frame_file)
    digest=sha(image_file.read_bytes())
    require(frame['image_sha256']==digest,'different CRC helper image')
    _, data = Image(image_file).symbol('_mk_crc64_xz_copy')
    out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(dir=out.resolve(),prefix='proofs-'))
    search=[stage,root,PIN/'.lake/build/lib/lean']
    proof=compile_module(stage,'CrcReadSchedule',module(words(data)),search)
    compiled=closure([stage/'CrcReadSchedule.olean'],search,artifact_roots=search)
    inputs={n:v for n,v in compiled.items() if n!='CrcReadSchedule'}
    assert_objects({n:frame['compiled_modules'][n] for n in inputs},inputs)
    report=dict(proof_directory=stage.name,theorem='Norito.Release.CrcReadSchedule.fromEntry',
                image_sha256=digest,helper_sha256=sha(data),frame_receipt_sha256=sha(frame_file.read_bytes()),
                mutation_count=5,vector_words=END-BLOCKS[0][0],
                domain='CRC-only vector phase after scalar initialization, unsigned 64-bit remaining count, nonwrapping input address.',
                compiled_modules=compiled,proof_sha256=proof,first=BLOCKS[0][0],stop=END,blocks=len(BLOCKS))
    write_json(stage/'crc-read-schedule.json',report)
    write_json(out/'crc-read-schedule.json',report)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('image','frame','out'):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    print(run(args.image,args.frame,args.out)['theorem'])
