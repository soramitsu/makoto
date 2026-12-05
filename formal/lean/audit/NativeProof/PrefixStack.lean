import audit.NativeProof.Prefix

namespace NativeProof.Prefix
open NativeProof.Worklist

structure CaseState (α : Type) where
  known : Known α
  marks : Marks

def Live (m : α → Bool) (xs : List Int) (c : CaseState α) : Prop :=
  Agrees c.known m ∧ Ready xs c.marks

/-- Include the currently executing case at the top of the stack. The other
case copies are still pending, including while a chosen prefix is emitted. -/
def Survives (m : α → Bool) (xs : List Int) (stack : List (CaseState α)) (emitted : Branches) : Prop :=
  (∃ c ∈ stack, Live m xs c) ∨ Covered xs emitted

inductive Action (α : Type) where
  | next
  | record (id : α) (r : Row)
  | gate (g : Gate α)
  | fork (id : α) (first : Bool)
  | stop (why : Reason)

def AllowedAction (m : α → Bool) (xs : List Int) : Action α → Prop
  | .record id r => m id = decide (0 ≤ value r xs)
  | .gate g => Models m g
  | _ => True

/-- The arithmetic projection of a successful Rust small step. A budget/type
error and an unassigned atom are excluded by the successful result. Parent
queue, stale-split and budget bookkeeping on a continuing case act as next. -/
def tick [DecidableEq α] (a : Action α) (s : List (CaseState α)) (bs : Branches) :
    Option (List (CaseState α) × Branches) := do
  let c :: tail := s | none
  match a with
  | .next => pure (s,bs)
  | .record id r =>
    let p ← c.known id
    pure (⟨c.known,c.marks ++ [(r,p)]⟩ :: tail,bs)
  | .gate g => match step c.known g with
    | none => pure (tail,bs)
    | some t => pure (⟨t,c.marks⟩ :: tail,bs)
  | .fork id first =>
    let (p,q) := forkValues (c.known id) first
    pure (⟨write c.known id p,c.marks⟩ :: ⟨write c.known id q,c.marks⟩ :: tail,bs)
  | .stop why => pure (tail, if emits actual why then bs ++ [materialize actual c.marks] else bs)

private theorem keepTail [DecidableEq α] (a : Action α) (c : CaseState α) (tail : List (CaseState α))
    (bs : Branches) (t : List (CaseState α)) (out : Branches) (h : tick a (c::tail) bs = some (t,out)) :
    (∀ z ∈ tail, z ∈ t) ∧ (∀ b ∈ bs, b ∈ out) := by
  cases a with
  | next => simp [tick] at h; obtain ⟨rfl,rfl⟩ := h; simp <;> grind
  | record id r =>
    cases eq : c.known id <;> simp [tick,eq] at h
    obtain ⟨rfl,rfl⟩ := h; simp <;> grind
  | gate g =>
    cases eq : step c.known g <;> simp [tick,eq] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp <;> grind
  | fork id first => simp [tick] at h; obtain ⟨rfl,rfl⟩ := h; simp <;> grind
  | stop why => simp [tick,prefix_kept] at h; obtain ⟨rfl,rfl⟩ := h; simp <;> grind

theorem tick_survives [DecidableEq α] (m : α → Bool) (xs : List Int) (a : Action α)
    (stack out : List (CaseState α)) (bs result : Branches) (good : Survives m xs stack bs)
    (meaning : AllowedAction m xs a) (done : tick a stack bs = some (out,result)) :
    Survives m xs out result := by
  cases stack with
  | nil => simp [tick] at done
  | cons c tail =>
    obtain ⟨tailKept,oldKept⟩ := keepTail a c tail bs out result done
    rcases good with ⟨z,mem,live⟩ | ⟨b,mem,pass⟩
    · rcases List.mem_cons.mp mem with rfl | rest
      · obtain ⟨agreement,ready⟩ := live
        cases a with
        | next => simp [tick] at done; obtain ⟨rfl,rfl⟩ := done; exact Or.inl ⟨_,by simp,agreement,ready⟩
        | record id r =>
          cases eq : z.known id with
          | none => simp [tick,eq] at done
          | some p =>
            simp [tick,eq] at done; obtain ⟨rfl,rfl⟩ := done
            refine Or.inl ⟨_,List.mem_cons_self,agreement,?_⟩
            intro f v mem
            rcases List.mem_append.mp mem with prev | new
            · exact ready f v prev
            · have hit : (f,v) = (r,p) := by simpa using new
              cases hit
              have h : p = m id := by simpa [allowed,eq] using agreement id
              exact meaning.symm.trans h.symm
        | gate g =>
          obtain ⟨t, ok, agrees⟩ := step_sound z.known m g agreement meaning
          simp [tick,ok] at done; obtain ⟨rfl,rfl⟩ := done
          exact Or.inl ⟨_,List.mem_cons_self,agrees,ready⟩
        | fork id first =>
          simp [tick] at done; obtain ⟨rfl,rfl⟩ := done
          rcases fork_agrees z.known m id first agreement with l | r
          · exact Or.inl ⟨_,List.mem_cons_self,l,ready⟩
          · exact Or.inl ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,r,ready⟩
        | stop why =>
          simp [tick,prefix_kept] at done; obtain ⟨rfl,rfl⟩ := done
          exact Or.inr ⟨_,by simp, (materialize_exact xs _).mpr ready⟩
      · exact Or.inl ⟨z,tailKept z rest,live⟩
    · exact Or.inr ⟨b,oldKept b mem,pass⟩

/-- The scheduler can revisit parents, stop early or interleave outstanding
cases. The coverage invariant concerns the whole stack and all prior leaves,
so it does not require a fair queue or any order on its identifiers. -/
theorem stack_drained [DecidableEq α] (m : α → Bool) (xs : List Int) (actions : List (Action α))
    (s : List (CaseState α)) (bs out : Branches) (initial : Survives m xs s bs)
    (meaning : ∀ a ∈ actions, AllowedAction m xs a)
    (done : actions.foldlM (fun (c : List (CaseState α) × Branches) a => tick a c.1 c.2)
      (s,bs) = some ([],out)) : Covered xs out := by
  induction actions generalizing s bs with
  | nil =>
    simp at done
    obtain ⟨rfl,rfl⟩ := done
    simpa [Survives] using initial
  | cons a more ih =>
    cases r : tick a s bs with
    | none => simp [List.foldlM_cons,r] at done
    | some p =>
      obtain ⟨next,last⟩ := p
      exact ih next last (tick_survives m xs a s next bs last initial (meaning a (by simp)) r)
        (fun b h => meaning b (by simp [h])) (by simpa [List.foldlM_cons,r] using done)

end NativeProof.Prefix
