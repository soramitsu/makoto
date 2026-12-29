import DataErasedVarintKey

/-! Short-circuit branch facts for the varint scan loop. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Scan
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192
attribute [local instance] wire

def sub := Term.bin .sub
def test (x a : Term) := x.eq (.test false a)
def yes (x : Term) := x.eq .yes
def no (x : Term) := x.eq .no

def guard (v : Nat → Term) :=
  let t := yes (v 5)
  let f := no (v 5)
  [test (v 5) ((v 4).lt (v 1)),t.imp ((v 6).eq (sub (v 4) (v 2))),
    t.imp (test (v 7) ((v 6).lt (.int 10))),t.imp ((v 8).eq (v 7)),
    f.imp (no (v 9)),t.imp ((v 10).eq (v 8)),f.imp ((v 10).eq (v 9))]

def current (v : Nat → Term) :=
  let t := yes (v 10)
  let f := no (v 10)
  [t.imp ((v 11).eq (v 4)),t.imp ((v 12).eq (Little.get (v 0) (v 11))),
    t.imp (test (v 13) (.bin .ge (v 12) (.int 128))),t.imp ((v 14).eq (v 13)),
    f.imp (no (v 15)),t.imp ((v 16).eq (v 14)),f.imp ((v 16).eq (v 15))]

theorem decision {c : Prop} : judged c = Image.bool true ↔ c := judgedYes
theorem reject {c : Prop} : judged c = Image.bool false ↔ ¬c := by
  classical
  simp [judged,Image.bool]

variable {v : Nat → Term} {p : Program} {ρ : Valuation}

theorem initial (facts : ∀ t ∈ guard v, t.holds p ρ) :
    let z := fun i => (v i).val p ρ
    let small := (z 4).num < (z 1).num ∧ (z 4).num-(z 2).num < 10
    ((z 10) = .bool true ↔ small) ∧ ((z 10) = .bool false ↔ ¬small) := by
  simp only [guard,List.forall_mem_cons,test,yes,no,Term.imp,Term.holdsImp,
    Term.holdsEq,Term.valTest,Term.holdsLt,sub,Term.valBin,Term.valInt,Image.numInt,numeric] at facts
  obtain ⟨a,b,c,d,e,f,g,_⟩ := facts
  dsimp only
  by_cases h : ((v 4).val p ρ).num < ((v 1).val p ρ).num
  · have t := a.trans (decision.mpr h)
    rw [f t,d t,c t,b t,Image.numInt]
    simp only [h,true_and,decision,reject]
  · have t := a.trans (reject.mpr h)
    rw [g t,e t]
    simp [h]

def step (v : Nat → Term) := guard v ++ current v

theorem tested (facts : ∀ t ∈ step v, t.holds p ρ) :
    let z := fun i => (v i).val p ρ
    let keep := ((z 4).num < (z 1).num ∧ (z 4).num-(z 2).num < 10) ∧
      128 ≤ (cell (z 0).children (z 4).num).num
    ((z 16) = .bool true ↔ keep) ∧ ((z 16) = .bool false ↔ ¬keep) := by
  obtain ⟨parts,facts⟩ := List.forall_mem_append.mp facts
  have h := initial parts
  simp only [current,List.forall_mem_cons,test,yes,no,Term.imp,Term.holdsImp,
    Term.holdsEq,Term.valTest,Term.holdsGe,atIndex,Term.valInt,Image.numInt] at facts
  obtain ⟨a,b,c,d,e,f,g,_⟩ := facts
  dsimp only
  by_cases small : ((v 4).val p ρ).num < ((v 1).val p ρ).num ∧
      ((v 4).val p ρ).num - ((v 2).val p ρ).num < 10
  · have t := h.1.mpr small
    rw [f t,d t,c t,b t,a t]
    simp only [small,true_and,decision,reject]
  · have t := h.2.mpr small
    rw [g t,e t]
    simp [small]

def invariant (s i e : Term) :=
  ((s.le i).and (i.le e)).and ((sub i s).le (.int 10))

def bounded (v : Nat → Term) :=
  ((v 4).lt (v 1)).and ((sub (v 4) (v 2)).lt (.int 10))

def testFacts (v : Nat → Term) := yes (v 16) :: step v
def exitFacts (v : Nat → Term) := no (v 16) :: step v

theorem taking (facts : ∀ t ∈ testFacts v, t.holds p ρ) :
    let z := fun i => (v i).val p ρ
    ((z 4).num < (z 1).num ∧ (z 4).num-(z 2).num < 10) ∧
      128 ≤ (cell (z 0).children (z 4).num).num := by
  obtain ⟨h,r⟩ := List.forall_mem_cons.mp facts
  exact (tested r).1.mp h

theorem exiting (facts : ∀ t ∈ exitFacts v, t.holds p ρ) (ok : (bounded v).holds p ρ) :
    (cell ((v 0).val p ρ).children ((v 4).val p ρ).num).num < 128 := by
  obtain ⟨h,r⟩ := List.forall_mem_cons.mp facts
  exact Int.lt_of_not_ge (fun q => (tested r).2.mp h ⟨ok,q⟩)

#print axioms initial
#print axioms tested
#print axioms taking
#print axioms exiting
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Scan
