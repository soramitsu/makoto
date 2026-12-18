import LocalCExtension

/-!
Read-only C operands. An lvalue used as a scalar performs a load.
A field selected through a pointer first loads the pointer itself.
Byte addresses refer to a supplied ABI and scalar values use unsigned
little-endian representations. A caller supplies valid subobject
bindings and pointer provenance. These rules do not apply to volatile,
atomic or concurrently modified operands.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory Byte Role covered window initialized)
open LocalCEvaluation (Tree Event Inserts Eval Policy Files)

inductive Read (α : Type) where
  | done (x : α)
  | fail
  | load (role : Role) (p n : Nat) (k : List Byte → Read α)

variable {α β γ : Type} {v : Visible} {m : Memory}

def Read.seq (r : Read α) (k : α → Read β) : Read β :=
  match r with
  | .done x => k x
  | .fail => .fail
  | .load role p n next => .load role p n (fun bs => (next bs).seq k)

def bytes (v : Visible) (m : Memory) (p n : Nat) : Option (List Byte) :=
  if covered v ⟨p,n⟩ true && (window m ⟨p,n⟩).all initialized then
    some ((window m ⟨p,n⟩).map LocalCFrame.value)
  else none

def Read.val (v : Visible) (m : Memory) : Read α → Option α
  | .done x => some x
  | .fail => none
  | .load _ p n k => (bytes v m p n).bind fun bs => (k bs).val v m

-- Insertion ranges over all continuations, even continuations fed
-- impossible pointer values. Reject a non-public effective address
-- before constructing a program access.
def Read.emit (v : Visible) (k : α → Tree β) : Read α → Tree β
  | .done x => k x
  | .fail => .stop
  | .load role p n next =>
    if covered v ⟨p,n⟩ true then
      match role with
      | .program => .access (.load p n) (fun e => (next e.reads).emit v k)
      | .probe => .probe (.load p n) (fun e => (next e.reads).emit v k)
    else .stop

theorem Read.val_seq (r : Read α) (k : α → Read β) :
    (r.seq k).val v m = (r.val v m).bind fun x => (k x).val v m := by
  induction r with
  | done | fail => rfl
  | load _ p n _ ih =>
    cases h : bytes v m p n <;> simp [Read.seq, Read.val, h, ih]

theorem Read.emit_seq (r : Read α) (k : α → Read β) (l : β → Tree γ) :
    (r.seq k).emit v l = r.emit v (fun x => (k x).emit v l) := by
  induction r with
  | done | fail => rfl
  | load role p n _ ih => cases role <;> simp only [Read.seq, Read.emit, ih]

-- The read value computed from the initialized range is the value
-- supplied to the continuation by the operational semantics.
theorem Read.exec {r : Read α} {x : α} {y : β} {k : α → Tree β}
    {policy : Policy} {f g : Files} {u : Memory} {es : List Event}
    (got : r.val v m = some x) (rest : Eval policy (k x) m f y u g es) :
    ∃ pre, Eval policy (r.emit v k) m f y u g (pre ++ es) := by
  induction r with
  | done =>
    simp [Read.val] at got
    subst x
    exact ⟨[], rest⟩
  | fail => contradiction
  | load role p n next ih =>
    obtain ⟨bs, read, tail⟩ := Option.bind_eq_some_iff.mp got
    unfold bytes at read
    split at read
    · rename_i valid
      obtain ⟨visible, live⟩ := Bool.and_eq_true_iff.mp valid
      cases read
      obtain ⟨pre, more⟩ := ih _ tail
      let a := LocalCFrame.Action.load p n
      let e := LocalCFrame.plan a (window m ⟨p,n⟩)
      have step : LocalCFrame.evaluate m a = some e := by
        simp [a, e, LocalCFrame.evaluate, LocalCFrame.source, LocalCFrame.target,
          LocalCFrame.legal, LocalCFrame.plan, live]
        simp [window]
      have same : LocalCFrame.install m a e = m := by
        funext i
        simp [LocalCFrame.install, a, LocalCFrame.inside, LocalCFrame.target]
      have cont : Eval policy ((next e.reads).emit v k) (LocalCFrame.install m a e) f y u g (pre ++ es) := by
        rw [same]
        exact more
      cases role <;> simp only [Read.emit, visible, ↓reduceIte]
      · exact ⟨.access a e :: pre, .access step cont⟩
      · exact ⟨pre, .probe step cont⟩
    · contradiction

-- Two read computations can have unrelated metadata values. At a
-- retained operand the continuation must receive the identical value.
def Twin (v : Visible) (r s : Read α) (rel : α → α → Prop := Eq) :=
  ∀ ⦃δ : Type⦄ (k l : α → Tree δ),
    (∀ x y, rel x y → Inserts v (k x) (l y)) → Inserts v (r.emit v k) (s.emit v l)

variable {r s : Read α} {R : α → α → Prop} {S : β → β → Prop}

theorem Twin.ret {x y : α} (h : R x y) : Twin v (.done x) (.done y) R := by
  intro _ k l step
  exact step x y h

theorem Twin.stop : Twin v r .fail R := by
  intro _ k l step
  exact .stop

theorem Twin.seq {k l : α → Read β} (first : Twin v r s R)
    (rest : ∀ a b, R a b → Twin v (k a) (l b) S) :
    Twin v (r.seq k) (s.seq l) S := by
  intro _ p q step
  rw [Read.emit_seq, Read.emit_seq]
  exact first _ _ fun a b h => rest a b h _ _ step

theorem Twin.same {k l : α → Read β} (first : Twin v r s)
    (rest : ∀ a, Twin v (k a) (l a) S) : Twin v (r.seq k) (s.seq l) S :=
  first.seq fun a _ eq => eq ▸ rest a

def fetch (role : Role) (p n : Nat) : Read (List Byte) :=
  .load role p n .done

theorem Twin.fetch (p n : Nat) :
    Twin v (LocalCTest.fetch .program p n) (LocalCTest.fetch .program p n) := by
  intro _ k l step
  simp only [LocalCTest.fetch, Read.emit]
  split
  · rename_i ok
    exact .access (Bool.and_eq_true_iff.mpr ⟨ok, rfl⟩) fun _ => step _ _ rfl
  · exact .stop

theorem Twin.skip {x : α} {p n : Nat} {k : List Byte → Read α}
    (rest : ∀ bs, Twin v (.done x) (k bs) R) :
    Twin v (.done x) (.load .probe p n k) R := by
  intro _ l q step
  simp only [Read.emit]
  split
  · exact .probe rfl fun e => rest e.reads l q step
  · exact .stop

run_cmd do
  checkNativeProofAxioms ``Read.val_seq
  checkNativeProofAxioms ``Read.emit_seq
  checkNativeProofAxioms ``Read.exec
  checkNativeProofAxioms ``Twin.ret
  checkNativeProofAxioms ``Twin.stop
  checkNativeProofAxioms ``Twin.seq
  checkNativeProofAxioms ``Twin.same
  checkNativeProofAxioms ``Twin.fetch
  checkNativeProofAxioms ``Twin.skip

end NativeProof.LocalCTest
