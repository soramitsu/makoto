import CrcCopyResult

namespace Norito.Release.CrcReadSchedule
open Norito.Native.Flow (bits)
open CrcLanes (Action)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

/-- x10 is measured from the start of the pending input. x11 and x14 carry the
    remaining length and temporary on this read-only path. -/
structure State where
  ptr : Nat
  left : Nat
  tmp : Option Nat

inductive Op
  | subTmp (n : Nat) | cmp (temporary : Bool) (n : Nat)
  | consume (n : Nat) | fromTemp | forget
  | jump (p : Nat) | branch (cc p : Nat)
  deriving DecidableEq, Repr
inductive Ins
  | idle | ctl (o : Op) | move (n : Nat) | load (offset size post : Nat)
  deriving DecidableEq, Repr

private def target (pc field width : Nat) :=
  if field < 2^(width-1) then pc+field else pc-(2^width-field)

def decode (pc w : Nat) : Option Ins := Id.run do
  let rd := bits w 0 5
  let rn := bits w 5 5
  let imm := bits w 10 12
  let h := w &&& 0xffc00000
  let u := w &&& 0xfffffc00
  if w >>> 26 == 5 then return some (.ctl (.jump (target pc (bits w 0 26) 26)))
  if w &&& 0xff000010 == 0x54000000 then
    let cc := bits w 0 4
    if [3,8,9].contains cc then return some (.ctl (.branch cc (target pc (bits w 5 19) 19)))
    return none
  if h == 0xf1000000 then
    if rd==14 && rn==11 then return some (.ctl (.subTmp imm))
    if rd==31 && [11,14].contains rn then return some (.ctl (.cmp (rn==14) imm))
    return none
  if h==0x91000000 && rd==10 && rn==10 then return some (.move imm)
  if h==0xd1000000 && rd==11 && rn==11 then return some (.ctl (.consume imm))
  if w==0xaa0e03eb then return some (.ctl .fromTemp)
  if [0xd2800000,0xf2800000].contains (w &&& 0xff800000) then
    if rd==14 then return some (.ctl .forget)
    if rd != 10 && rd != 11 then return some .idle
    return none
  if rn==10 then
    if h==0xad400000 && bits w 15 7 < 64 then return some (.load (16*bits w 15 7) 32 0)
    if h==0x3dc00000 then return some (.load (16*imm) 16 0)
    if h==0xacc00000 && bits w 15 7 < 64 then return some (.load 0 32 (16*bits w 15 7))
    if w &&& 0xffffffe0 == 0x3cc10540 then return some (.load 0 16 16)
  if [0x0ee0e000,0x4ee0e000,0x6e201c00,0x2e201c00].contains (w &&& 0xffe0fc00) ||
      [0x9e670000,0x4e080c00].contains u || w==0x4e180421 then return some .idle
  if [0x4e183c00,0x9e660000].contains u && ![10,11,14].contains rd then return some .idle
  if w==0xca090108 then return some .idle
  return none

structure Row where
  control : List Op
  moved : Nat
  reads : List Nat
  deriving DecidableEq, Repr

private def insertRange (pair : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [pair]
  | hd::tl => if pair.1≤hd.1 then pair::hd::tl else hd::insertRange pair tl

def project (base : Nat) (words : List Nat) : Option Row := do
  let mut ops := []
  let mut ptr := 0
  let mut loads := []
  for (word,i) in words.zipIdx do
    match ← decode (base+i) word with
    | .idle => pure ()
    | .ctl o => ops := ops ++ [o]
    | .move n => ptr := ptr+n
    | .load off size post =>
      loads := insertRange (ptr+off,size) loads
      ptr := ptr+post
  return ⟨ops,ptr,loads.flatMap fun (atByte,size) => (List.range size).map (atByte+·)⟩

def subWord (v k : Nat) := if k≤v then v-k else 2^64+v-k
def flag (cc l r : Nat) := if cc=3 then decide (l<r) else if cc=8 then decide (r<l) else decide (l≤r)

def execOps (fall : Nat) (s : State) (cmp : Option (Nat × Nat)) : List Op → Option (Nat × State)
  | [] => some (fall,s)
  | .fromTemp::os => do let t ← s.tmp; execOps fall {s with left:=t} cmp os
  | .forget::os => execOps fall {s with tmp:=none} cmp os
  | .consume k::os => execOps fall {s with left:=subWord s.left k} cmp os
  | .subTmp k::os => execOps fall {s with tmp:=some (subWord s.left k)} (some (s.left,k)) os
  | .cmp temp k::os => do
    let t ← (if temp then s.tmp else some s.left)
    execOps fall s (some (t,k)) os
  | [.jump p] => some (p,s)
  | [.branch cc p] => do let (l,r) ← cmp; return (if flag cc l r then p else fall,s)
  | _ => none

def amount : Action → Nat
  | .load n | .absorb n => 16*n
  | _ => 0

GENERATED

def used (p : Nat) (s : State) := s.ptr+debt p
def measure (n p : Nat) (s : State) := (n-used p s)*1024 + (1024-p)

def step (p : Nat) (s : State) : Option (Nat × State) := do
  let (fall,r) ← rows p
  execOps fall {s with ptr:=s.ptr+r.moved} none r.control

/-- The footprint uses source offsets in increasing order, retaining duplicates.
    Each block therefore has to account for each input byte exactly once. -/
def law (p n : Nat) (s : State) :=
  ∃ q t a kids r fall, step p s=some (q,t) ∧ CrcLaneImage.block p=some (a,kids) ∧ q∈kids ∧
    rows p=some (fall,r) ∧ r.reads=(List.range (amount a)).map (debt p+·) ∧
    used q t=used p s+amount a ∧ used q t≤n ∧ inv q n t ∧ measure n q t < measure n p s

LAWS

/-- Each transition projects the raw block at the current PC, follows the decoded
    comparison on the live registers, and consumes the physical SIMD load offsets.
    The list records normalized addresses within each block, including duplicates. -/
inductive Run : Nat → State → State → List Nat → Prop
  | done (s) : Run CrcLaneImage.readExit s s []
  | more {p s q t z events rawWords r fall moved kids}
      (code : raw p = some rawWords) (decoded : project p rawWords = some r)
      (endPC : fall=p+rawWords.length)
      (next : execOps fall {s with ptr:=s.ptr+r.moved} none r.control=some (q,t))
      (action : CrcLaneImage.block p=some (moved,kids)) (legal : q∈kids)
      (rest : Run q t z events) :
      Run p s z ((r.reads.map (s.ptr+·)) ++ events)

theorem terminates {p n s} (valid : inv p n s) :
    ∃ t, Run p s t ((List.range (t.ptr-used p s)).map (used p s+·)) ∧
      used p s≤t.ptr ∧ t.ptr+t.left=n ∧ t.left<16 := by
  by_cases endOfVector : p=CrcLaneImage.readExit
  · subst p
    have here : used CrcLaneImage.readExit s=s.ptr := by simp [used,debt,CrcLaneImage.readExit]
    exact ⟨s,by simpa [here] using Run.done s,by omega,valid.1,valid.2.2.1⟩
  obtain ⟨q,t,a,kids,r,fall,move,action,legal,row,reads,advance,_,next,smaller⟩ := laws valid endOfVector
  have src := rawAt valid endOfVector
  rw [row] at src
  cases source : raw p with
  | none => simp [source] at src
  | some ws =>
    have decoded : project p ws=some r := by simpa only [source,Option.bind_some,Option.map_some] using src
    have go : execOps fall {s with ptr:=s.ptr+r.moved} none r.control=some (q,t) := by simpa [step,row] using move
    obtain ⟨u,ran,order,total,tail⟩ := terminates next
    have chain := Run.more source decoded (fallThrough valid endOfVector source row) go action legal ran
    refine ⟨u,?_,by omega,total,tail⟩
    apply Eq.mp _ chain
    apply congrArg (Run p s u)
    rw [reads,List.map_map]
    have add : u.ptr-used p s = amount a+(u.ptr-used q t) := by omega
    rw [add,List.range_add,List.map_append,List.map_map]
    congr 1
    · apply List.map_congr_left; intro i _; simp [used,Function.comp,Nat.add_assoc]
    · apply List.map_congr_left; intro i _; simp [Function.comp];omega
termination_by measure n p s

/-- For every nonwrapping read-only input, the vector phase reads the exact
    contiguous prefix beginning at x10 and hands fewer than sixteen bytes to the
    scalar tail. All addresses below are relative to the incoming x10. -/
theorem fromEntry (n : Nat) (bounded : n<2^64) (tmp : Option Nat) :
    ∃ t, Run CrcLaneImage.readEntry ⟨0,n,tmp⟩ t (List.range t.ptr) ∧ t.ptr+t.left=n ∧ t.left<16 := by
  have valid : inv CrcLaneImage.readEntry n ⟨0,n,tmp⟩ := ⟨Nat.zero_add _,bounded,by trivial⟩
  obtain ⟨t,ran,_,total,tail⟩ := terminates valid
  exact ⟨t,by simpa [used,debt,CrcLaneImage.readEntry] using ran,total,tail⟩

#print axioms laws
#print axioms fromEntry
open Lean in
run_cmd do
  for decl in [``laws,``fromEntry] do
    for ax in ← collectAxioms decl do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected CRC count axiom {ax}"
end Norito.Release.CrcReadSchedule
