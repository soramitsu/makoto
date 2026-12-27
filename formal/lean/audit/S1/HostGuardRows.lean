import HostWindowRows

/-! Checked templates for the false branch of a short-circuit interval
    test, a read within the original array length, and unsigned widening.
    The hypotheses are matched on the actual versioned terms. -/
namespace Makoto.S1.HostLive.StaticFlow.GuardRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Guard where
  value : Term
  below : Term
  short : Term
  above : Term
  long : Term
  merged : Term
  low : Nat
  high : Nat

def premises (x : Guard) : List Term :=
  [x.below.eq (.test false (.bin .lt x.value (.int x.low))),
   (x.below.eq .yes).imp (x.short.eq .yes),
   (x.below.eq .no).imp (x.above.eq (.test false (.bin .gt x.value (.int x.high)))),
   (x.below.eq .no).imp (x.long.eq x.above),
   (x.below.eq .yes).imp (x.merged.eq x.short),
   (x.below.eq .no).imp (x.merged.eq x.long),
   x.merged.eq .no]

private theorem pair {p : Schema.Program} [Meaning] {ρ : Valuation} {h : Term} {hs : List Term}
    (all : ∀ t ∈ h::hs, t.holds p ρ) : h.holds p ρ ∧ ∀ t ∈ hs, t.holds p ρ :=
  ⟨all h (by simp),fun t mem => all t (.tail _ mem)⟩

theorem interval (x : Guard) {p : Schema.Program} [Meaning] {ρ : Valuation}
    (all : ∀ t ∈ premises x, t.holds p ρ) :
    x.low ≤ (x.value.val p ρ).num ∧ (x.value.val p ρ).num ≤ x.high := by
  obtain ⟨lo,t⟩ := pair all
  obtain ⟨yes,t⟩ := pair t
  obtain ⟨hi,t⟩ := pair t
  obtain ⟨copy,t⟩ := pair t
  obtain ⟨left,t⟩ := pair t
  obtain ⟨right,t⟩ := pair t
  have no := (pair t).1
  simp only [Term.eq,Term.imp,Term.holdsImp,Term.holdsEq,Term.valTest,Term.holdsLt,
    Term.holdsGt,Term.valInt,Image.numInt] at lo yes hi copy left right no
  have below : x.below.val p ρ ≠ Term.yes.val p ρ := by
    intro h
    rw [left h,yes h] at no
    simp [Term.yes,Term.no] at no
  have low : ¬ (x.value.val p ρ).num < x.low := by
    intro h
    apply below
    rw [lo]
    simp [judged,h,Term.yes,Image.bool]
  have other : x.below.val p ρ = Term.no.val p ρ := by
    rw [lo]
    simp [judged,low,Term.no,Image.bool]
  rw [right other,copy other,hi other] at no
  have high : ¬ (x.value.val p ρ).num > x.high := by
    intro h
    simp [judged,h,Term.no,Image.bool] at no
  omega

structure Layout where
  test : Guard
  index : Term
  width : Nat
  fill : Term
  initial : Term
  updated : Term
  buffer : Term
  payload : Term

def cast (x : Guard) : Rule := ⟨premises x,x.value.range .Usize⟩

def lower (index : Term) : Rule := ⟨[index.range .Usize],Term.le (.int 0) index⟩

def upper (x : Layout) : Rule :=
  ⟨x.index.eq x.test.value :: x.initial.eq (.fill x.width x.fill) ::
    x.updated.len.eq x.initial.len :: x.buffer.eq x.updated :: premises x.test,
   x.index.le x.buffer.len⟩

def widen (value : Term) : Rule := ⟨[value.range .U16],value.range .U64⟩

theorem castValid (x : Guard) (fit : (x.high : Int) ≤ Goal.high .Usize) : Valid (cast x) := by
  intro p m ρ all
  have h := interval x all
  simp only [cast,Term.range,Term.and,Term.le,Term.holdsAnd,Term.holdsLe,
    Term.valInt,Image.numInt]
  change 0 ≤ _ ∧ _
  omega

theorem lowerValid (index : Term) : Valid (lower index) := by
  intro p m ρ all
  have h := (pair all).1
  exact (Term.holdsAnd.mp h).1

theorem upperValid (x : Layout) (size : x.test.high ≤ x.width) : Valid (upper x) := by
  intro p m ρ all
  obtain ⟨index,t⟩ := pair all
  obtain ⟨init,t⟩ := pair t
  obtain ⟨same,t⟩ := pair t
  obtain ⟨buffer,t⟩ := pair t
  have bounded := (interval x.test t).2
  simp only [upper,Term.eq,Term.le,Term.holdsEq,Term.holdsLe] at index init same buffer ⊢
  rw [Term.valLen,buffer,← Term.valLen,same,index,Term.valLen,init,Term.valFill]
  simp only [Image.childrenNode,List.length_replicate,Image.numInt]
  omega

theorem widenValid (value : Term) : Valid (widen value) := by
  intro p m ρ all
  have h := (pair all).1
  simp only [widen,Term.range,Term.and,Term.le,Term.holdsAnd,Term.holdsLe,
    Term.valInt,Image.numInt] at h ⊢
  exact ⟨h.1,Int.le_trans h.2 (by decide)⟩

def rules (x : Layout) : List Rule := [cast x.test,lower x.index,upper x,widen x.payload]

def accepts (x : Layout) (g : Obligation) : Bool :=
  decide (x.test.high ≤ x.width ∧ (x.test.high : Int) ≤ Goal.high .Usize) &&
    (rules x).any (applies g)

theorem valid {x : Layout} {g : Obligation} {p : Schema.Program} [Meaning]
    (ok : accepts x g = true) : g.Valid p := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨⟨size,fit⟩,r,member,yes⟩ := ok
  have proven : Valid r := by
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact castValid _ fit
    · exact lowerValid _
    · exact upperValid _ size
    · exact widenValid _
  simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
  intro ρ _ hyps
  rw [← yes.1]
  exact proven p ρ fun t mem => hyps _ (yes.2 t mem)

/-- The two Echo callers use the same versions for the guard and the range. -/
def echo : Layout :=
  let flag := fun n => Term.var (.free n .Bool)
  let buf := fun n => Term.var (.free n (.Array (.Int .U8) 8))
  ⟨⟨signed 6,flag 7,flag 8,flag 9,flag 10,flag 11,1,5⟩,
   .var (.free 12 (.Int .Usize)),8,.int 0,buf 0,bytes 2,buf 4,.var (.free 17 (.Int .U16))⟩

def verify (p : Schema.Program) (i : Nat) (x : Layout) :=
  (p.fns[i]?.bind (HostQuestions.goals p)).any fun rows => rows.all (accepts x)

theorem verified {p : Schema.Program} {i : Nat} {x : Layout} (ok : verify p i x = true) :
    ∃ f rows, p.fns[i]? = some f ∧ HostQuestions.goals p f = some rows ∧
      ∀ [m : Meaning], @Wrapper.AllGoals m p rows := by
  obtain ⟨rows,found,all⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨f,idx,made⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨f,rows,idx,made,fun {_} g mem => valid (List.all_eq_true.mp all g mem)⟩

def verifyBytes (bs : List UInt8) (i : Nat) (x : Layout) :=
  (WindowRows.decode bs).any fun p => verify p i x

theorem checked {bs : List UInt8} {i : Nat} {x : Layout} (ok : verifyBytes bs i x = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f rows, p.fns[i]? = some f ∧ HostQuestions.goals p f = some rows ∧
        ∀ [m : Meaning], @Wrapper.AllGoals m p rows := by
  obtain ⟨p,read,verifiedRows⟩ := (Option.any_eq_true ..).mp ok
  have dec : WindowRows.decode bs = Raw.decodeAll bs := by
    simp only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at read
  exact ⟨p,uniqueAt read,verified verifiedRows⟩

#print axioms interval
#print axioms valid
#print axioms checked

end Makoto.S1.HostLive.StaticFlow.GuardRows
