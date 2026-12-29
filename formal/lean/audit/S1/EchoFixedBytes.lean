import EchoFixedStep
import DataBytes

/-! Returning paths of a single activation on decoded bytes. A call
    continues at the actual saved return PC. This overapproximates
    callee behavior: the theorem does not require or prove that a child
    completes. It counts the protected drops on every such path. -/
namespace Makoto.S1.HostLive.FixedSlots
open Schema Raw
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- A trap or a return has no continuation in this activation. A
    suspension uses the exact stack saved by the machine. -/
def resume (e : Event Window) : Option (Spine Window) :=
  match e.status with
  | .abort _ => none
  | _ => match e.mark with
    | .ret => none
    | .call | .descend => e.state.saved.head?.map (·.stack)
    | _ => some e.state.live.stack

def ended (e : Event Window) : Bool :=
  match e.status with
  | .abort _ => false
  | _ => e.mark == .ret

inductive Drops (p : Schema.Program) (f : Func) : Spine Window → List Nat → Prop
  | done {c : Raw.Config Window} {b a}
      (returning : ended (Raw.step machine p b a c) = true) : Drops p f c.live.stack []
  | next {c : Raw.Config Window} {b a k xs}
      (go : resume (Raw.step machine p b a c) = some k) (tail : Drops p f k xs) :
      Drops p f c.live.stack ((pending f c.live.stack).toList ++ xs)

variable {α : Type} {p : Schema.Program} {f : Func} {s : Table α} {d : Option Nat}
  {e : Event Window} {k : Spine Window} {xs : List Nat}

private theorem resumes (ok : Preserved p f s d e) (go : resume e = some k) :
    (∀ i, d = some i → ∃ h, s i = some h) ∧ Active p f (update s d) k := by
  unfold resume at go
  unfold Preserved at ok
  split at go <;> try contradiction
  rename_i status
  split at ok
  · rename_i why bad; exact (status why bad).elim
  obtain ⟨got,live⟩ := ok
  refine ⟨got,?_⟩
  split at go
  · contradiction
  · rename_i call
    rw [call] at live
    obtain ⟨rfl,up,saved,held⟩ := live
    rw [saved,Option.map_some] at go
    cases go
    exact held
  · rename_i call
    rw [call] at live
    obtain ⟨rfl,up,saved,held⟩ := live
    rw [saved,Option.map_some] at go
    cases go
    exact held
  · cases go
    split at live <;> first | exact live | contradiction

private theorem exits (ok : Preserved p f s d e) (done : ended e = true) :
    ∀ i, s i = none := by
  unfold ended at done
  unfold Preserved at ok
  split at done <;> try contradiction
  split at ok
  · rename_i status _ why bad; exact (status why bad).elim
  rw [beq_iff_eq] at done
  rw [done] at ok
  exact ok.2.2

/-- The slots released along the path are precisely those present at
    the start of that path, each released once. -/
theorem accounted (live : Active p f s k) (path : Drops p f k xs) :
    xs.Nodup ∧ ∀ i, i ∈ xs ↔ (s i).isSome = true := by
  induction path generalizing s with
  | @done c b a ret =>
    have empty := exits (advance live b a) ret
    simp [empty]
  | @next c b a k xs go _ ih =>
    obtain ⟨got,ready⟩ := resumes (advance live b a) go
    obtain ⟨distinct,exactly⟩ := ih ready
    cases which : pending f c.live.stack with
    | none =>
      rw [which] at exactly
      exact ⟨distinct,exactly⟩
    | some j =>
      rw [which] at exactly
      obtain ⟨v,atSlot⟩ := got j which
      refine ⟨List.nodup_cons.mpr ⟨?_,distinct⟩,?_⟩
      · simp [exactly,update]
      · intro i
        by_cases same : i = j
        · simp [same,atSlot]
        · simp [same,exactly,update]

theorem once {body : Block} (ok : check p f = true) (code : f.body = some body)
    (path : Drops p f [.block (machine.start body)] xs) :
    xs.Nodup ∧ ∀ i, i ∈ xs ↔ i ∈ roots f := by
  let start : Table Unit := fun i => if (roots f).contains i then some () else none
  have ready : Supports (roots f) start := by intro i; simp [start]
  obtain ⟨_,found,active⟩ := setup ok ready 0
  rw [code] at found
  cases found
  obtain ⟨distinct,every⟩ := accounted active path
  exact ⟨distinct,fun i => (every i).trans (ready i)⟩

theorem fromBytes {bs : List UInt8} {fid : Nat} (read : decodeAll bs = some p)
    (ok : p.fns[fid]?.any (check p) = true) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ∃ f body, p.fns[fid]? = some f ∧ f.body = some body ∧
      ∀ released, Drops p f [.block (machine.start body)] released →
        released.Nodup ∧ ∀ i, i ∈ released ↔ i ∈ roots f := by
  obtain ⟨f,index,pass⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨body,found,_⟩ := checked pass
  exact ⟨uniqueAt read,f,body,index,found,fun _ path => once pass found path⟩

#print axioms accounted
#print axioms once
#print axioms fromBytes
end Makoto.S1.HostLive.FixedSlots
