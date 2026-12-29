import HostFiniteDivRules

/-! The generated short-circuit joins guard the signed overflow and
    zero tests. Derive both possible exception flags before using them. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {n d : Int}

def Facts (p : Schema.Program) (ρ : Valuation) (hs : List Term) : Prop :=
  ∀ h ∈ hs, h.holds p ρ

theorem splitFacts {h hs} : Facts p ρ (h::hs) ↔ h.holds p ρ ∧ Facts p ρ hs := by
  simp [Facts]

theorem appendFacts {xs ys} :
    Facts p ρ (xs ++ ys) ↔ Facts p ρ xs ∧ Facts p ρ ys := by
  simp [Facts,or_imp,forall_and]

theorem guardedFacts {test : Term} {hs : List Term}
    (ok : Facts p ρ (hs.map test.imp)) (yes : test.holds p ρ) : Facts p ρ hs := by
  intro g mem
  exact Term.holdsImp.mp (ok _ (List.mem_map_of_mem mem)) yes

def zeroTest := (b 2).eq (.test false ((i 1).eq (.int 0)))
def on (k : Nat) := (b k).eq .yes
def off (k : Nat) := (b k).eq .no
def overflow := ((i 0).eq (.int (-2147483648))).and ((i 1).eq (.int (-1)))
def domainTest := ((i 1).ne (.int 0)).and (.not overflow)

def tests : List Term :=
  [(b 4).eq (.test false ((i 0).eq (.int (-2147483648)))),
   (on 4).imp ((b 5).eq (.test false ((i 1).eq (.int (-1))))),
   (on 4).imp ((b 6).eq (b 5)),(off 4).imp (off 7),
   (on 4).imp ((b 8).eq (b 6)),(off 4).imp ((b 8).eq (b 7))]

def quotientGuard := [zeroTest,off 2] ++ tests
def remGuard := [zeroTest,(on 2).imp (on 3)] ++ tests.map (off 2).imp ++
  [(off 2).imp ((b 9).eq (b 8)),(on 2).imp ((b 10).eq (b 3)),(off 2).imp ((b 10).eq (b 9))]

abbrev flag (ρ : Valuation) (j : Nat) := ρ (.free j .Bool)

omit [Meaning] in
theorem onEq {P : Prop} : judged P = .bool true ↔ P := judgedYes

omit [Meaning] in
theorem offEq {P : Prop} : judged P = .bool false ↔ ¬P := by simp [judged,Image.bool]

theorem zeroValue (read : ρ (.free 1 intTy) = .int d) (ok : zeroTest.holds p ρ) :
    flag ρ 2 = judged (d = 0) := by
  simpa [zeroTest,i,b,read,Image.int,flag] using ok

theorem testValue (left : ρ (.free 0 intTy) = .int n) (right : ρ (.free 1 intTy) = .int d)
    (ok : Facts p ρ tests) : flag ρ 8 = judged (n = -2147483648 ∧ d = -1) := by
  simp only [tests,splitFacts,on,off,b,i,Term.holdsEq,Term.holdsImp,Term.valVar,
    Term.valTest,Term.valInt,Term.valNode,Term.valNil,Image.childrenNode,left,right] at ok
  obtain ⟨first,second,copy,no,yes,alt,_⟩ := ok
  have first' : flag ρ 4 = judged (n = -2147483648) := by
    simpa [Image.int,flag] using first
  by_cases low : n = -2147483648
  · have set : flag ρ 4 = .bool true := first'.trans (onEq.mpr low)
    change ρ (.free 8 .Bool) = _
    rw [yes set,copy set,second set]
    simp [Image.int,low]
  · have clear : flag ρ 4 = .bool false := first'.trans (offEq.mpr low)
    exact (alt clear).trans ((no clear).trans (offEq.mpr (fun h => low h.1)).symm)

theorem quotientValue (left : ρ (.free 0 intTy) = .int n) (right : ρ (.free 1 intTy) = .int d)
    (ok : Facts p ρ quotientGuard) : d ≠ 0 ∧ flag ρ 8 = judged (n = -2147483648 ∧ d = -1) := by
  obtain ⟨hd,tail⟩ := appendFacts.mp ok
  obtain ⟨eq,clear,_⟩ := splitFacts.mp hd |>.imp_right splitFacts.mp
  exact ⟨offEq.mp ((zeroValue right eq).symm.trans clear),testValue left right tail⟩

theorem remValue (left : ρ (.free 0 intTy) = .int n) (right : ρ (.free 1 intTy) = .int d)
    (ok : Facts p ρ remGuard) : flag ρ 10 = judged (¬legal n d) := by
  simp only [remGuard,appendFacts,splitFacts,Term.holdsImp] at ok
  obtain ⟨⟨⟨test,entered,_⟩,middle⟩,endTest,yes,no,_⟩ := ok
  by_cases zero : d = 0
  · have set : (on 2).holds p ρ := (zeroValue right test).trans (onEq.mpr zero)
    exact (yes set).trans ((entered set).trans (onEq.mpr (fun h => h.1 zero)).symm)
  · have clear : (off 2).holds p ρ := (zeroValue right test).trans (offEq.mpr zero)
    have last := testValue left right (guardedFacts middle clear)
    have same : (¬legal n d) = (n = -2147483648 ∧ d = -1) := by simp [legal,zero]
    rw [same]
    exact (no clear).trans ((endTest clear).trans last)

#print axioms quotientValue
#print axioms remValue
end Makoto.S1.HostReserve.VC.Package.DivRem
