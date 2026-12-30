import HostTypedMeaningModel

/-! A fixed interpretation for each accepted table, with a simultaneous
    proof of value and proposition agreement for every unrestricted Core
    interpretation, on the released domains. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Program} {t : Table} [m : Meaning]

theorem portValue (ok : echo p = true) (law : Follows p m)
    (xs : List Int) (valid : BytesOK xs) :
    Meaning.value 1 [row xs] = judged (MakotoPkg.m_echo.sf_valid_port xs) := by
  obtain ⟨defs,form⟩ := Bool.and_eq_true_iff.mp ok
  simp only [EchoModel.check,Bool.and_eq_true] at defs
  have result := EchoPort.truth law defs.1.2 defs.2 xs valid
  obtain ⟨g,idx,top⟩ := (Option.any_eq_true ..).mp form
  have formula : ∃ q, Meaning.value 1 [row xs] = judged q := by
    rw [(law 1 g _ idx).1]
    generalize g.body = e at top ⊢
    cases e with
    | mk k ty span =>
      dsimp only at top
      split at top <;> try contradiction
      simp only [mean,meanBinary]
      exact ⟨_,rfl⟩
  obtain ⟨q,found⟩ := formula
  have same := (law 1 g [row xs] idx).2
  rw [← (law 1 g _ idx).1,found,judgedYes] at same
  rw [found,propext (same.symm.trans result)]

theorem valueAgrees (ok : accepts p t = true) (law : Follows p m)
    (i : Nat) (vs : List Image) (idx : i < p.specFns.length) (domain : Domain t i vs) :
    Meaning.value i vs = value p t i vs := by
  cases t with
  | acyclic =>
    have h : grounded p id = true := (Bool.and_eq_true_iff.mp ok).1
    rw [value]
    exact congrFun (meaningUnique h law (meaningFollows h) (i+1) i (Nat.lt_succ_self _) idx).1 vs
  | sum =>
    cases i with
    | succ => contradiction
    | zero =>
      obtain ⟨xs,valid,rfl⟩ := domain
      rw [value,elementsRow]
      exact sumValue ok law xs valid
  | total =>
    match i with
    | 0 =>
      obtain ⟨a,b,rfl⟩ := domain
      exact (WorkspaceModel.Body.equations (Bool.and_eq_true_iff.mp ok).1 law).add a b
    | 1 =>
      obtain ⟨xs,j,valid,rfl⟩ := domain
      rw [value,elementsRow,Image.numInt]
      exact totalValue ok law xs j valid
    | _+2 => contradiction
  | service =>
    match i with
    | 0 =>
      obtain ⟨xs,j,valid,rfl⟩ := domain
      simp only [accepts,echo,EchoModel.check,Bool.and_eq_true] at ok
      rw [value,elementsRow,Image.numInt]
      exact EchoDecimal.value law ok.1.1.2 xs valid j
    | 1 =>
      obtain ⟨xs,valid,rfl⟩ := domain
      rw [value,elementsRow]
      exact portValue ok law xs valid
    | _+2 => contradiction

theorem agrees (ok : accepts p t = true) (law : Follows p m)
    (i : Nat) (vs : List Image) (idx : i < p.specFns.length) (domain : Domain t i vs) :
    Meaning.value i vs = @Meaning.value (interpretation p t) i vs ∧
    (Meaning.truth i vs ↔ @Meaning.truth (interpretation p t) i vs) := by
  have found := valueAgrees ok law i vs idx domain
  obtain ⟨val,truth⟩ := law i _ vs (List.getElem?_eq_getElem idx)
  rw [← val,found] at truth
  exact ⟨found,truth⟩

#print axioms portValue
#print axioms valueAgrees
#print axioms agrees
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
