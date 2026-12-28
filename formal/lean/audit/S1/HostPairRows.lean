import HostArrayRecipe

/-! Semantic recipes for the two independent slice updates in Pair. Only
    hypotheses used in the proofs are required. Both after-values and the
    returned difference are checked against the regenerated terms. -/
namespace Makoto.S1.Raw.Full.Goal.PairRows
open Schema ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def byte (k : Nat) : Term := .var (.free k (.Int .U8))
private def idx (k : Nat) : Term := .var (.free k (.Int .Usize))
private def buf (k : Nat) : Term := .var (.free k (.Slice (.Int .U8)))
private def eq (a b : Term) : Term := .bin .eq a b
private def head (a : Term) : Term := .get (.Int .U8) a (.int 0)
private def first (a : Term) : Term := .bin .lt (.int 0) (.len a)
private def wf (a : Term) : Term := .bin .and (.bin .le (.int 0) (.int 0)) (first a)
private def difference (a b : Term) : Term := .bin .mod (.bin .sub a b) (.int 256)
private def lengths := Term.bin .and (eq (.len (buf 0)) (.int 4)) (eq (.len (buf 1)) (.int 3))
private def written (dst src i v : Nat) := eq (buf dst) (.set false (buf src) (idx i) (byte v))
private def loaded (dst src i : Nat) := eq (byte dst) (.get (.Int .U8) (buf src) (idx i))

private theorem positive [Meaning] {p : Schema.Program} {ρ : Valuation} (h : lengths.holds p ρ) :
    (first (buf 0)).holds p ρ ∧ (first (buf 1)).holds p ρ := by
  simp [lengths,eq,first,Image.int,Image.num] at *
  omega

private def before (a : Term)
    (proof : ∀ [Meaning] (p : Schema.Program) (ρ : Valuation),
      lengths.holds p ρ → (first a).holds p ρ) : Recipe :=
  ⟨[lengths],first a,by
    intro _ p ρ h
    exact proof p ρ (h _ (by simp))⟩

private def spec (r : Recipe) : Recipe :=
  ⟨r.hyps,.bin .and (.bin .le (.int 0) (.int 0)) r.claim,by
    intro _ p ρ h
    rw [Term.holdsAnd,Term.holdsLe]
    exact ⟨Int.le_refl _,r.proof p ρ h⟩⟩

private def sameSize (old new : Term) (r : Recipe) (shape : r.claim = first old) : Recipe :=
  ⟨eq new.len old.len :: r.hyps,first new,by
    intro _ p ρ h
    rw [givenCons] at h
    have hp := r.proof p ρ h.2
    rw [shape] at hp
    have he := h.1
    rw [eq,Term.holdsEq] at he
    simpa only [first,Term.holdsLt,he] using hp⟩

private def updated (old new i v : Nat) (r : Recipe) (shape : r.claim = first (buf old)) : Recipe :=
  ⟨written new old i v :: r.hyps,first (buf new),by
    intro _ p ρ h
    rw [givenCons] at h
    have hp := r.proof p ρ h.2
    rw [shape] at hp
    have he := h.1
    rw [written,eq,Term.holdsEq,Term.valSet] at he
    simp only [first,Term.holdsLt,Term.valLen,he,Image.children,replace] at *
    split <;> simp_all only [List.length_set]⟩

private def edits := [lengths,eq (idx 4) (.int 0),written 5 0 4 2,
  eq (idx 6) (.int 0),written 7 1 6 3]

private theorem readWritten [Meaning] {p : Schema.Program} {ρ : Valuation} {old new i v : Nat}
    (pos : (first (buf old)).holds p ρ) (atZero : (eq (idx i) (.int 0)).holds p ρ)
    (after : (written new old i v).holds p ρ) :
    (head (buf new)).val p ρ = (byte v).val p ρ := by
  simp only [first,Term.holdsLt,Term.valLen,Term.valInt,Image.int,Image.num] at pos
  rw [eq,Term.holdsEq,Term.valInt] at atZero
  rw [written,eq,Term.holdsEq,Term.valSet,atZero] at after
  rw [head,Term.valGet,after]
  cases h : ((buf old).val p ρ).children with
  | nil => simp [h] at pos
  | cons => rfl

private theorem reads [Meaning] {p : Schema.Program} {ρ : Valuation} (h : Given p ρ edits) :
    (head (buf 5)).val p ρ = (byte 2).val p ρ ∧
    (head (buf 7)).val p ρ = (byte 3).val p ρ := by
  simp only [edits,givenCons,givenNil,and_true] at h
  obtain ⟨length,i,a,j,b⟩ := h
  exact ⟨readWritten (positive length).1 i a,readWritten (positive length).2 j b⟩

private def changed : Recipe :=
  ⟨edits,.bin .and (eq (head (buf 5)) (byte 2)) (eq (head (buf 7)) (byte 3)),by
    intro _ p ρ h
    rw [Term.holdsAnd,eq,eq,Term.holdsEq,Term.holdsEq]
    exact reads h⟩

private def result : Recipe :=
  ⟨eq (idx 8) (.int 0) :: loaded 9 5 8 :: eq (idx 10) (.int 0) :: loaded 11 7 10 ::
    eq (byte 12) (difference (byte 9) (byte 11)) :: edits,
    eq (byte 12) (difference (byte 2) (byte 3)),by
    intro _ p ρ h
    simp only [givenCons,loaded,eq,Term.holdsEq] at h
    obtain ⟨i,x,j,y,z,hs⟩ := h
    obtain ⟨a,b⟩ := reads hs
    simp only [head,Term.valGet] at a b
    rw [Term.valGet,i,a] at x
    rw [Term.valGet,j,b] at y
    simp only [eq,Term.holdsEq,difference,Term.valBin,x,y] at z ⊢
    exact z⟩

private def left := before (buf 0) (fun _ _ h => (positive h).1)
private def right := before (buf 1) (fun _ _ h => (positive h).2)

def rows : List (List Recipe) :=
  [[],[],[],[],[],[spec left,spec right,spec (sameSize (buf 0) (buf 5) left rfl),
    spec (sameSize (buf 1) (buf 6) right rfl),left,right,updated 0 5 4 2 left rfl,
    updated 1 7 6 3 right rfl,changed,result],
   [⟨[],.bin .and (eq (.len (.fill 4 (.int 0))) (.int 4)) (eq (.len (.fill 3 (.int 0))) (.int 3)),
      by intro _ _ _ _; exact ⟨rfl,rfl⟩⟩,
    ⟨[],.bin .and (eq (head (.fill 4 (.int 0))) (.int 0)) (eq (head (.fill 3 (.int 0))) (.int 0)),
      by intro _ _ _ _; exact ⟨rfl,rfl⟩⟩],[]]

end Makoto.S1.Raw.Full.Goal.PairRows
