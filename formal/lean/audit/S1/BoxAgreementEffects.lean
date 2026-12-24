import BoxAgreementSlots

/-! Extra structural conditions for whole-box calls and stores.
When a procedure returns a word rather than a box, its destination
must be outside the owner mask. -/
namespace Makoto.S1.Linear.Agreement
open Bridge OpenBoxes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000


def landing (mask : Live) (dst : Option Nat) : Action → Bool
  | .send _ none => dst.all fun i => !(mask.contains i)
  | .send _ (some i) => dst == some i && mask.contains i
  | _ => false

def checkCall (mask : Live) (dst : Option Nat) (args : List Owned.Actual) (u : Action) :=
  Owned.legal (fun _ => false) (args.map Owned.Actual.mode) args dst &&
    (Owned.edits args).isEmpty && landing mask dst u

def copied (mask : Live) (i : Nat) (x : Arg) (a : Action) :=
  match a with
  | .move j k => mask.contains i && k == i && decide (x = Arg.reg j)
  | _ => !(mask.contains i) && passive a

variable {mask : Live} {dst : Option Nat} {args : List Owned.Actual} {s out : State}
    {v : Int} {l r : Frame} {u : Action} {i : Nat} {x : Arg}

theorem resumed (ok : checkCall mask dst args u = true)
    (ready : (Owned.prepare args s).isSome = true) :
    Mutable.outgoing args dst s out v =
      match dst with | some i => Bridge.set s i v | none => s := by
  simp only [checkCall,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨legal,empty⟩,_⟩ := ok
  obtain ⟨⟨_,_⟩,sent⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨first,_,done,_⟩ := Owned.transfer (out := out) legal
    ((Owned.prepare_iff legal).mp sent).1 (by simp [empty]) v
  have same : Owned.restore args s out = s := by
    funext j
    exact Owned.preserved (by simp [empty])
  have eq : Mutable.outgoing args dst s out v = Owned.resume args dst s out v := by
    simp [Mutable.outgoing,first,done]
  rw [eq]; cases dst <;> simp [Owned.resume,same]

theorem returned (good : checkCall mask dst args u = true)
    (ready : (Owned.prepare args s).isSome = true)
    (ok : Agree mask s l) (owner : applyAction l v u = some r) :
    Agree mask (Mutable.outgoing args dst s out v) r := by
  rw [resumed good ready]
  have place := (Bool.and_eq_true_iff.mp good).2
  cases u with
  | drop | move => contradiction
  | send is toSlot =>
    obtain ⟨⟨_,t⟩,sent,eq⟩ := Option.bind_eq_some_iff.mp owner
    have remaining := (taken ok sent).2
    change install t toSlot (boxed v) = some r at eq
    cases toSlot with
    | none =>
      cases eq
      cases dst with
      | none => exact remaining
      | some j => exact remaining.write (by simpa [landing] using place) v
    | some j =>
      simp only [landing,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at place
      cases place.1
      rw [install] at eq
      split at eq
      · cases eq; exact remaining.update place.2 v
      · contradiction

theorem copiedWord (checked : copied mask i x u = true) (ok : Agree mask s l)
    (owner : applyAction l v u = some r) :
    Agree mask (Bridge.set s i (Bridge.read s x)) r := by
  unfold copied at checked
  split at checked
  · simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,decide_eq_true_eq] at checked
    obtain ⟨⟨inside,rfl⟩,rfl⟩ := checked
    exact relocated ok inside owner
  · simp at checked
    exact (inert ok checked.2 owner).write checked.1 _

def effect (mask : Live) : Mutable.Step → Action → Bool
  | .put _ i x,u => copied mask i x u
  | .cmp _ i ..,u | .binary _ i ..,u => !(mask.contains i) && passive u
  | .check ..,u => passive u
  | .call _ dst _ args,u => checkCall mask dst args u

inductive Protect (mask : Live) : (State → Prop) → Body → Plan → Prop where
  | skip {q a} : passive a = true → Protect mask q .skip (.atom a)
  | act {q o a} : (∀ s t l r, Op.run o s (.ok t) → applyAction l 0 a = some r →
      Agree mask s l → Agree mask t r) → Protect mask q (.act o) (.atom a)
  | check {q f a} : passive a = true → Protect mask q (.check f) (.atom a)
  | ret {q v} : Protect mask q (.ret v) .finish
  | give {q v a} : passive a = true → Protect mask q (.ret v) (.seq (.atom a) .finish)
  | brk {q d} : Protect mask q (.brk d) (.brk d)
  | cont {q d} : Protect mask q (.cont d) (.cont d)
  | call {q : State → Prop} {id enter resume a} :
      (∀ s t v l r, q s → applyAction l v a = some r → Agree mask s l →
        Agree mask (resume s t v) r) → Protect mask q (.call id enter resume) (.atom a)
  | gate {q test e c a} : Protect mask (fun s => test s = true) c a →
      Protect mask q (.branch test c (.abort e)) a
  | seq {q c d a b} : Protect mask (fun _ => True) c a → Protect mask (fun _ => True) d b →
      Protect mask q (.seq c d) (.seq a b)
  | either {q test c d a b} : Protect mask (fun _ => True) c a → Protect mask (fun _ => True) d b →
      Protect mask q (.branch test c d) (.either a b)
  | loop {q inv ord c a} : Protect mask (fun _ => True) c a →
      Protect mask q (.loop inv ord c) (.loop a)

#print axioms resumed
#print axioms returned
#print axioms copiedWord
end Makoto.S1.Linear.Agreement
