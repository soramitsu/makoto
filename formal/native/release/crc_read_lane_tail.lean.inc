import CrcReadSchedule
import CrcCopyResult

namespace Norito.Release.CrcReadLaneTail
open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Schedule Norito.Crc64Machine
open CrcLaneDecode (remW)
open CrcReadSchedule (State)

abbrev Regs := FinalState
abbrev Count := CrcReadSchedule.State

def lowK : Word := 0xe05dd497ca393ae4
def highK : Word := 0xdabe95afc7875f40

/-- Preserve all other vector registers, including the live coefficient in Q0. -/
def putV (s : Regs) (r : Nat) (v : Wide) : Regs := {s with v := fun i => if i==r then v else s.v i}

/-- PMULL2 and the post-indexed LDR Q instructions complement the decoder used
    by the final twelve-instruction reduction. x10 and x11 are tracked in Count. -/
def vectorOp (input : Wide) (s : Regs) (w : Nat) : Option Regs :=
  if w &&& 0xffffffe0 == 0x3cc10540 then some (putV s (w%32) input)
  else if w &&& 0xffe0fc00 == 0x4ee0e000 then
    some (putV s (w%32) (clmul (hi (s.v ((w/32)%32))) (hi (s.v ((w/65536)%32)))))
  else finalStep s w

def loaded (bs : List (BitVec 8)) : Wide := little ((bs.drop 8).take 8) ++ little (bs.take 8)

/-- The vector operations in the loop precede the decrement, comparison and B.HI. -/
def absorb (s : Regs) (input : Wide) : Option Regs :=
  ((CrcReadSchedule.raw 953).get!).take 5 |>.foldlM (vectorOp input) s

def setup (s : Regs) : Option Regs := ((CrcReadSchedule.raw 952).get!).foldlM (vectorOp 0) s
def final (s : Regs) : Option Word := finalize ((CrcReadSchedule.raw 961).get!) s 8

def coeffs (s : Regs) := s.x 12=foldToWord ∧ s.x 9=reciprocal ∧ s.x 8=reductionPolynomial ∧
  s.x 13=lowK ∧ hi (s.v 0)=highK

def ready (s : Regs) := coeffs s ∧ lo (s.v 2)=lowK

private theorem init (s : Regs) (cfg : coeffs s) :
    ∃ t, setup s=some t ∧ t.v 1=s.v 1 ∧ ready t := by
  let t := putV s 2 ((s.x 13).setWidth 128)
  refine ⟨t,rfl,rfl,cfg,?_⟩
  change lo ((s.x 13).setWidth 128)=lowK
  simp [lo, cfg.2.2.2.1]

private theorem eqFold (s : Regs) (input : Wide) (cfg : ready s) :
    ∃ t, absorb s input=some t ∧ ready t ∧
      t.v 1=fold (lo (s.v 1)) (hi (s.v 1)) lowK highK ^^^ input := by
  let a := putV s 3 input
  let b := putV a 4 (clmul (lo (a.v 1)) (lo (a.v 2)))
  let c := putV b 3 (b.v 3 ^^^ b.v 4)
  let d := putV c 1 (clmul (hi (c.v 1)) (hi (c.v 0)))
  let t := putV d 1 (d.v 3 ^^^ d.v 1)
  refine ⟨t,rfl,cfg,?_⟩
  change (input ^^^ clmul (lo (s.v 1)) (lo (s.v 2))) ^^^ clmul (hi (s.v 1)) (hi (s.v 0)) = _
  rw [cfg.2,cfg.1.2.2.2.2]; unfold fold; ac_rfl

def chunk (bs : List (BitVec 8)) (enough : 16≤bs.length) : Chunk :=
  ⟨bs.take 8,(bs.drop 8).take 8,by simp;omega,by simp;omega⟩

theorem chunkBytes (bs : List (BitVec 8)) (enough : 16≤bs.length) :
    (chunk bs enough).bytes ++ bs.drop 16 = bs := by
  change bs.take 8 ++ (bs.drop 8).take 8 ++ bs.drop 16 = _
  rw [List.append_assoc,←show (bs.drop 8).drop 8 = bs.drop 16 by rw [List.drop_drop],List.take_append_drop,List.take_append_drop]

theorem register (s : Regs) (bs : List (BitVec 8)) (enough : 16≤bs.length) (cfg : ready s) :
    ∃ t, absorb s (loaded bs)=some t ∧ ready t ∧
      CrcLaneDecode.RegisterStep 953 (.absorb 1) [remW (s.v 1)] bs [remW (t.v 1)] (bs.drop 16) := by
  obtain ⟨t,ran,config,word⟩ := eqFold s (loaded bs) cfg
  refine ⟨t,ran,config,?_⟩
  let c := chunk bs enough
  let g : CrcLaneDecode.Group := ⟨false,true,1⟩
  have dec : CrcLaneDecode.group 953=some g := rfl
  have bytes : [c].flatMap Chunk.bytes ++ bs.drop 16=bs := by simpa [c] using chunkBytes bs enough
  have result := CrcLaneDecode.qualified dec s.v (CrcLaneDecode.wordAt [c])
  rw [CrcLaneDecode.sourceWords g rfl s.v [c] rfl] at result
  have leftReg : CrcLaneDecode.regList g (CrcLaneDecode.left g s.v (CrcLaneDecode.wordAt [c])) = [remW (s.v 1)] := rfl
  rw [leftReg] at result
  have reduced : remW (t.v 1) = blocks 1 (remW (s.v 1)) ^^^ c.residue := by
    rw [word]
    have k : (1,lowK,highK) ∈ hardwarePairs := by decide +kernel
    have f := fold_load_correct k (lo (s.v 1)) (hi (s.v 1)) (loaded bs)
    have input : remW (loaded bs) = c.residue := by
      dsimp only [loaded,remW,lo,hi,c,chunk,Chunk.residue]
      rw [BitVec.setWidth_append_eq_right,BitVec.extractLsb'_append_eq_left]
    exact f.trans (congrArg (_ ^^^ ·) input)
  have raw : CrcLaneDecode.outputs 953 s.v (CrcLaneDecode.wordAt [c]) = some [remW (t.v 1)] := by
    rw [reduced]; exact result
  have move := CrcLaneDecode.RegisterStep.absorb dec rfl s.v (bs.drop 16) [c] rfl raw
  rwa [bytes,leftReg] at move

theorem barrett (s : Regs) (cfg : coeffs s) :
    final s = some (remW (s.v 1)) ∧ CrcLaneDecode.Finish 973 (remW (s.v 1)) (remW (s.v 1)) := by
  have cpu := finish4Residue s cfg.1 cfg.2.1 cfg.2.2.1
  exact ⟨cpu,.read s cfg.1 cfg.2.1 cfg.2.2.1 cpu⟩
/-- Concrete data operations for the tail. Branch and pointer operations on these
    same blocks are decoded by CrcReadSchedule.step. -/
def effects (p : Nat) (s : Regs) (bs : List (BitVec 8)) : Option (Regs × List (BitVec 8)) :=
  match p with
  | 675 | 950 => some (s,bs)
  | 952 => (setup s).map (·,bs)
  | 953 => (absorb s (loaded bs)).map (·,bs.drop 16)
  | _ => none

/-- Each instruction block follows its decoded counter branch and executes its
    lane operations on the corresponding bytes. The end is the actual X8 read
    by the CRC continuation immediately after Barrett reduction. -/
inductive Joined : Nat → Count → Regs → List (BitVec 8) → Count → Regs → List (BitVec 8) → Word → Prop
  | finish (edge : CrcReadSchedule.step 961 s=some (973,t)) (result : final v=some x8) :
      Joined 961 s v bs t v bs x8
  | more {p s v bs q t w rest z f suffix x8 a kids}
      (control : CrcReadSchedule.step p s=some (q,t))
      (data : effects p v bs=some (w,rest))
      (action : CrcLaneImage.block p=some (a,kids)) (taken : q∈kids)
      (regs : CrcLaneDecode.RegisterStep p a [remW (v.v 1)] bs [remW (w.v 1)] rest)
      (next : Joined q t w rest z f suffix x8) :
      Joined p s v bs z f suffix x8

theorem readResult {p s v bs t w rest x8 seed pending}
    (prior : CrcCopyResult.Read seed pending p [remW (v.v 1)] bs)
    (trace : Joined p s v bs t w rest x8) :
    CrcCopyResult.Read seed pending 973 [remW (w.v 1)] rest := by
  induction trace with
  | finish => exact .step prior rfl (by decide) (.hold _ _)
  | more _ _ action taken regs _ ih => exact ih (.step prior action taken regs)

private theorem done (s : Count) (v : Regs) (bs : List (BitVec 8)) (cfg : coeffs v) :
    Joined 961 s v bs s v bs (remW (v.v 1)) :=
  .finish (by cases s; rfl) (barrett v cfg).1

private theorem repeated (s : Count) (v : Regs) (bs : List (BitVec 8))
    (enough : 16≤s.left) (aligned : s.left=bs.length) (cfg : ready v) :
    ∃ t w rest, Joined 953 s v bs t w rest (remW (w.v 1)) ∧ t.left=rest.length ∧
      t.left<16 ∧ coeffs w := by
  obtain ⟨w,ran,stable,regs⟩ := register v bs (by omega) cfg
  let next : Count := ⟨s.ptr+16,s.left-16,s.tmp⟩
  have io : effects 953 v bs = some (w,bs.drop 16) := by simp [effects,ran]
  have count : next.left=(bs.drop 16).length := by simp [next,aligned]
  by_cases more : 16≤next.left
  · obtain ⟨t,f,rest,tail,ln,small,good⟩ := repeated next w (bs.drop 16) more count stable
    refine ⟨t,f,rest,.more (q:=953) ?_ io rfl (by decide) regs tail,ln,small,good⟩
    simp_all [CrcReadSchedule.step,CrcReadSchedule.rows,CrcReadSchedule.execOps,
      CrcReadSchedule.subWord,CrcReadSchedule.flag,next]
    omega
  · refine ⟨next,w,bs.drop 16,.more (q:=961) ?_ io rfl (by decide) regs (done next w _ stable.1),
      count,by omega,stable.1⟩
    simp_all [CrcReadSchedule.step,CrcReadSchedule.rows,CrcReadSchedule.execOps,
      CrcReadSchedule.subWord,CrcReadSchedule.flag,next]
    omega
termination_by s.left
decreasing_by change s.left-16<s.left; omega

/-- Entry to the common single-lane tail from either the wider SIMD stages or
    the short route. The actual program counters lead to the same decoded X8. -/
theorem fromTail (s : Count) (v : Regs) (bs : List (BitVec 8))
    (aligned : s.left=bs.length) (cfg : coeffs v) :
    ∃ t w rest, Joined 950 s v bs t w rest (remW (w.v 1)) ∧ t.left=rest.length ∧
      t.left<16 ∧ CrcLaneDecode.Finish 973 (remW (w.v 1)) (remW (w.v 1)) := by
  by_cases room : s.left<16
  · refine ⟨s,v,bs,.more (q:=961) ?_ rfl rfl (by decide) (.hold _ _) (done s v bs cfg),
      aligned,room,(barrett v cfg).2⟩
    cases s; simpa [CrcReadSchedule.step,CrcReadSchedule.rows,CrcReadSchedule.execOps,CrcReadSchedule.flag] using room
  · obtain ⟨u,setupOK,lane,coeff⟩ := init v cfg
    obtain ⟨t,w,rest,joined,len,small,valid⟩ := repeated s u bs (by omega) aligned coeff
    have reg : CrcLaneDecode.RegisterStep 952 .hold [remW (v.v 1)] bs [remW (u.v 1)] bs := by rw [lane]; exact .hold _ _
    refine ⟨t,w,rest,.more (q:=952) (t:=s) ?_ rfl rfl (by decide) (.hold _ _)
      (.more (q:=953) (by cases s; rfl) (by simp [effects,setupOK]) rfl (by decide) reg joined),
      len,small,(barrett w valid).2⟩
    cases s; simp_all [CrcReadSchedule.step,CrcReadSchedule.rows,CrcReadSchedule.execOps,CrcReadSchedule.flag]

/-- Start at the image's read entry for the range whose first B.LO skips the wide
    stages. Q1 and the constants are supplied by the preceding scalar prelude. -/
theorem fromEntry (v : Regs) (bs : List (BitVec 8)) (tmp : Option Nat)
    (small : bs.length<112) (cfg : coeffs v) :
    ∃ t w rest, Joined 675 ⟨0,bs.length,tmp⟩ v bs t w rest (remW (w.v 1)) ∧
      CrcCopyResult.Read (remW (v.v 1)) bs 973 [remW (w.v 1)] rest ∧ rest.length<16 ∧
      CrcLaneDecode.Finish 973 (remW (w.v 1)) (remW (w.v 1)) := by
  let next : Count := ⟨0,bs.length,some (CrcReadSchedule.subWord bs.length 112)⟩
  obtain ⟨t,w,rest,tail,len,less,finish⟩ := fromTail next v bs rfl cfg
  have code : CrcReadSchedule.step 675 ⟨0,bs.length,tmp⟩=some (950,next) := by
    simp [next,CrcReadSchedule.step,CrcReadSchedule.rows,CrcReadSchedule.execOps,CrcReadSchedule.flag,small]
  have trace := Joined.more code (by rfl : effects 675 v bs=_) rfl (by decide) (.hold _ _) tail
  exact ⟨t,w,rest,trace,readResult .entry trace,by omega,finish⟩

/-- A concrete certificate for a read-only helper call whose vector remainder is
    shorter than 112 bytes. The initial lane and coefficient registers are the
    interface with the scalar prelude. The data always comes from the given heap. -/
theorem shortVectorCall (orig : Norito.Release.CrcCopy.Mem) (src : Int) (n : Nat)
    (stack size : Int) (afterSave : Norito.Release.CrcCopy.Mem)
    (saved : CrcCopyResult.saved orig afterSave stack size)
    (privateStack : src+n≤stack ∨ stack+size≤src) (large : 16≤n)
    (v : Regs) (tmp : Option Nat) (cfg : coeffs v)
    (seed : remW (v.v 1) = CrcCopyResult.seed ((CrcCopyResult.bytes orig src n).take (CrcCopyResult.head n)) (n%16))
    (small : n-CrcCopyResult.head n < 112) :
    let bs := (CrcCopyResult.bytes afterSave src n).drop (CrcCopyResult.head n)
    ∃ t w rest, Joined 675 ⟨0,bs.length,tmp⟩ v bs t w rest (remW (w.v 1)) ∧
      CrcCopyResult.Run orig src none n stack size (CrcCopyResult.tailReg rest (remW (w.v 1))) afterSave := by
  let bs := (CrcCopyResult.bytes afterSave src n).drop (CrcCopyResult.head n)
  have room : bs.length<112 := by simpa [bs,CrcCopyResult.bytes] using small
  obtain ⟨t,w,rest,joined,read,short,finish⟩ := fromEntry v bs tmp room cfg
  have input : CrcCopyResult.bytes afterSave src n = CrcCopyResult.bytes orig src n := by
    unfold CrcCopyResult.bytes
    apply List.map_congr_left
    intro i member
    have bound := List.mem_range.mp member
    apply saved
    unfold CrcCopy.outside
    omega
  dsimp only [bs] at read
  rw [input,seed] at read
  exact ⟨t,w,rest,joined,.longRead rfl afterSave saved large read finish short⟩

open Lean in
run_cmd do
  for th in #[``register,``barrett,``fromTail,``fromEntry,``shortVectorCall] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected CRC tail axiom {ax}"

end Norito.Release.CrcReadLaneTail
