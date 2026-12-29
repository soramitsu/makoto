import FrameVectorExact

/-! Record the observable state before each pass. Shared addresses
    are identified by first appearance in the frame vector so no Rust
    pointer is exposed. Each row carries the pending transfers, cursor
    positions and typed values in all frames, including the callers. -/

namespace NativeProof.Frames.Vector.Trace
open RuntimeTrace TypeErasure Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def value : TypeErasure.Value → List Nat
  | .flag b => [0,b.toNat]
  | .number .word n => [1,n]
  | .number .size n => [2,n]
  | .number .shift n => [3,n]
  | .words xs => 4 :: xs.length :: xs
  | _ => [5]

private def slot (h : Heap) (addresses : List Nat) : Slot → List Nat
  | .uninit => [0]
  | .val v => 1 :: value v
  | .shared a => 2 :: addresses.eraseDups.idxOf a :: addresses.count a :: value (h.shared a)
  | .borrowed a => 3 :: value (h.borrowed a)
  | _ => [5]

private def link (l : Cursor.Link) : List Nat :=
  match l.pending with
  | none => [l.nparams,0]
  | some p => [l.nparams,1,p.dst,p.writeback.length] ++ p.writeback.flatMap fun (k,d) => [k,d]

private def cursor : Cursor.Cursor → List Nat
  | .block stmts pc => [0,stmts.length,pc]
  | .loop _ _ _ .top => [1]
  | .loop _ _ _ .head => [2]
  | .loop _ _ _ .body => [3]

private def frame (h : Heap) (addresses : List Nat) (f : Storage.Memory.Frame) : List Nat :=
  link f.link ++ [f.conts.length] ++ f.conts.flatMap cursor ++
    [f.slots.size] ++ f.slots.toList.flatMap (slot h addresses)

def snapshot (ticks : Nat) (h : Heap) (frames : List Storage.Memory.Frame) : List Nat :=
  let addresses := frames.flatMap fun f => f.slots.toList.filterMap Slot.address
  ticks :: frames.length :: frames.flatMap (frame h addresses)

abbrev Rows := List (List Nat)
abbrev Result := Rows × Nat × Bool

def collect (a : Allocator) (p : Program) : Nat → World → Rows → Option Result
  | _, ⟨_,.returned ticks (.flag answer) _⟩, rows => some (rows.reverse,ticks,answer)
  | fuel+1, x@⟨h,.active ticks frames⟩, rows => do
    let y ← Vector.next a p x
    collect a p fuel y (snapshot ticks h frames :: rows)
  | _, _, _ => none

inductive Emits (p : Program) : World → Rows → World → Prop where
  | stop {x} : Emits p x [] x
  | step {h n frames rows y z}
      (go : Pass Raw.Events.primitive p ⟨h,.active n frames⟩ y)
      (tail : Emits p y rows z) :
      Emits p ⟨h,.active n frames⟩ (snapshot n h frames :: rows) z

variable {p : Program} {a : Allocator} {x y : World} {fuel ticks : Nat}
    {answer : Bool} {seen rows : Rows}

theorem path (ok : Emits p x rows y) : Path Raw.Events.primitive p rows.length x y := by
  induction ok with
  | stop => exact .stop
  | step edge _ ih => exact .step edge ih

theorem result (a : Allocator) (p : Program) (fuel : Nat) (x : World) (seen : Rows) :
    (collect a p fuel x seen).map Prod.snd = Vector.run a p fuel x := by
  induction fuel generalizing x seen with
  | zero =>
    rcases x with ⟨_,st⟩
    cases st with
    | active => rfl
    | returned _ v => cases v <;> rfl
  | succ fuel ih =>
    rcases x with ⟨h,st⟩
    cases st with
    | returned _ v => cases v <;> rfl
    | active n frames =>
      rw [collect,Vector.run]
      cases Vector.next a p ⟨h,.active n frames⟩ with
      | none => rfl
      | some y => exact ih _ _

theorem emitted (ok : collect a p fuel x seen = some (rows,ticks,answer)) :
    ∃ suffix h s, rows = seen.reverse ++ suffix ∧ suffix.length ≤ fuel ∧
      Emits p x suffix ⟨h,.returned ticks (.flag answer) s⟩ := by
  induction fuel generalizing x seen with
  | zero =>
    rcases x with ⟨_,st⟩
    cases st with
    | active => cases ok
    | returned _ v =>
      cases v with
      | flag =>
        cases Option.some.inj ok
        exact ⟨[],_,_,by simp,Nat.le_refl _,.stop⟩
      | _ => cases ok
  | succ fuel ih =>
    rcases x with ⟨h,st⟩
    cases st with
    | returned _ v =>
      cases v with
      | flag =>
        cases Option.some.inj ok
        exact ⟨[],_,_,by simp,Nat.zero_le _,.stop⟩
      | _ => cases ok
    | active n frames =>
      obtain ⟨_,step,later⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨suffix,_,_,same,fits,more⟩ := ih later
      exact ⟨snapshot n h frames :: suffix,_,_,by simpa using same,
        Nat.succ_le_succ fits,.step (advanced step) more⟩

theorem matched (ok : collect a p fuel x [] = some (rows,ticks,answer)) :
    Vector.run a p fuel x = some (ticks,answer) ∧ rows.length ≤ fuel ∧
    ∃ h s, Emits p x rows ⟨h,.returned ticks (.flag answer) s⟩ := by
  obtain ⟨suffix,h,s,same,fits,more⟩ := emitted ok
  change rows = suffix at same
  subst suffix
  exact ⟨by rw [← result a p fuel x [],ok]; rfl,fits,h,s,more⟩

run_cmd do
  checkNativeProofAxioms ``path
  checkNativeProofAxioms ``result
  checkNativeProofAxioms ``emitted
  checkNativeProofAxioms ``matched

end NativeProof.Frames.Vector.Trace
