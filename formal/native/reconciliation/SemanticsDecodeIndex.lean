import SemanticsDecodeNames

/-! Check the name and Thumb fetch requirement at every ordered row.
The pair of indices in the generated evidence is an untrusted hint. -/
namespace NiuePay.SemanticsDecode
open Dispatch InnerChain
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
noncomputable section

def high (t : Test) :=
  match t with
  | (6,10,n) => decide (n < 928)
  | (9,7,n) => decide (n < 116)
  | (10,6,n) => decide (n < 58)
  | (11,5,n) => decide (n < 29)
  | _ => false

theorem shortWord (w : Nat) (small : w < 65536) (t : Test) (ok : high t = true)
    (hit : hits false w t = true) : w / 2048 < 29 := by
  unfold high at ok
  split at ok <;> simp [hits,field,SailFields.slice] at * <;> omega

def lookup (p : Nat × Nat) : Option InnerJoin.Decoder :=
  blocks[p.1]?.bind fun b => b[p.2]?

def check (thumb : Bool) (r : Row) (p : Nat × Nat) :=
  match lookup p with
  | none => leaves[p.2]? == some r.target
  | some d => d.name == r.target && (!itNames.contains r.target || (thumb && r.need.any high))

def verify (thumb : Bool) : List Row → List (Nat × Nat) → Bool
  | [],[] => true
  | r::rs,p::ps => check thumb r p && verify thumb rs ps
  | _,_ => false

def Link (thumb : Bool) (r : Row) : Prop :=
  r.target ∈ leaves ∨
  ∃ j : Fin 3909, (decoder j).name = r.target ∧
    (itNames.contains r.target = true → thumb = true ∧ r.need.any high = true)

def Covers (thumb : Bool) (rs : List Row) := ∀ r ∈ rs, Link thumb r

theorem sound (thumb : Bool) (r : Row) (p : Nat × Nat) (ok : check thumb r p = true) :
    Link thumb r := by
  unfold check at ok
  cases h : lookup p with
  | none =>
    rw [h] at ok
    exact .inl (List.mem_of_getElem? (eq_of_beq ok))
  | some d =>
    rw [h] at ok
    have both := Bool.and_eq_true_iff.mp ok
    have mem : d ∈ InnerJoin.inventory := by
      rw [← blocks_eq]
      unfold lookup at h
      cases hb : blocks[p.1]? with
      | none => rw [hb] at h; contradiction
      | some b =>
        rw [hb] at h
        exact List.mem_flatten.mpr ⟨b,List.mem_of_getElem? hb,
          List.mem_of_getElem? (show b[p.2]? = some d from h)⟩
    obtain ⟨i,eq⟩ := List.get_of_mem mem
    let j : Fin 3909 := ⟨i.val,by rw [← InnerJoin.count]; exact i.isLt⟩
    have here : decoder j = d := eq
    refine .inr ⟨j,here ▸ ?_,?_⟩
    · exact eq_of_beq both.1
    · intro it
      simpa only [it,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff] using both.2

theorem covered (thumb : Bool) (rs : List Row) (ps : List (Nat × Nat))
    (ok : verify thumb rs ps = true) : Covers thumb rs := by
  induction rs generalizing ps with
  | nil => intro r h; contradiction
  | cons r rs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp ok
      intro x mem
      rcases List.mem_cons.mp mem with h|h
      · exact h.symm ▸ sound thumb r p hd
      · exact ih ps tl _ h

/-- The prefix is exactly the list rejected before the successful clause.
A hit advances signed SEE, clears the post-match checks, supplies the
positional arguments and identifies an actual terminal or inner body. -/
def Selected (thumb : Bool) (w : Nat) (before after : Int) (fn : String) (xs : List Nat) :=
  before < after ∧
  ∃ (rs pre post : List Row) (r : Row), rs = pre ++ r :: post ∧ Covers thumb rs ∧
    (∀ a ∈ pre, eligible false w before a = false) ∧
    eligible false w before r = true ∧ r.invalid.any (bad false w) = false ∧
    after = (r.tag : Int) ∧ fn = r.target ∧ xs = r.fields.map (SailFields.slice w) ∧
    (fn ∈ leaves ∨ ∃ j : Fin 3909, (decoder j).name = fn ∧
      (itNames.contains fn = true → thumb = true ∧ (w < 65536 → w / 2048 < 29)))

theorem traced {thumb : Bool} {rs : List Row} {miss : String} {w : Nat} {before after : Int}
    {fn : String} {xs : List Nat} (ok : Covers thumb rs)
    (hit : Dispatch.dispatch false rs miss w before = (after,.call fn xs)) :
    Selected thumb w before after fn xs := by
  unfold Dispatch.dispatch choose at hit
  cases h : rs.find? (eligible false w before) with
  | none => simp [h] at hit
  | some r =>
    obtain ⟨yes,pre,post,eq,rejected⟩ := List.find?_eq_some_iff_append.mp h
    have link := ok _ (List.mem_of_find?_eq_some h)
    simp only [h,Option.map_some,Option.getD_some,Bool.false_eq_true,if_false] at hit
    split at hit
    · simp at hit
    · rename_i clean
      obtain ⟨rfl,rfl,rfl⟩ := (show (r.tag : Int) = after ∧ r.target = fn ∧
            r.fields.map (SailFields.slice w) = xs by simpa using hit)
      have good := yes
      simp only [eligible,Bool.and_eq_true_iff,decide_eq_true_eq] at good
      refine ⟨good.2,rs,pre,post,r,eq,ok,?_,yes,by simpa using clean,rfl,rfl,rfl,?_⟩
      · intro a mem
        simpa using rejected a mem
      rcases link with leaf | ⟨j,name,it⟩
      · exact .inl leaf
      refine .inr ⟨j,name,fun needed => ⟨(it needed).1,fun small => ?_⟩⟩
      obtain ⟨t,mem,bound⟩ := List.any_eq_true.mp (it needed).2
      exact shortWord _ small t bound (List.all_eq_true.mp good.1.1.1 t mem)

#print axioms shortWord
#print axioms sound
#print axioms covered
#print axioms traced
end
end NiuePay.SemanticsDecode
