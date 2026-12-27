import EchoShiftChecked

/-! Interpret the postcondition of a shift at any permitted byte index.
    The returned view is copied to the next array. Link two such steps
    to prove the assertions in the six-byte example. -/
namespace Makoto.S1.Raw.Full.Goal.EchoPair
open Schema EchoRows
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def byte : Ty := .Int .U8
def buf (n : Nat) : Term := .var (.free n (.Array byte 6))
def view (n : Nat) : Term := .var (.free (n+1) (.Slice byte))
def initial : Term := .bin .eq (buf 0) (.node (.Array byte 6) .list
  (.cons (.int 97) (.cons (.int 10) (.cons (.int 98)
    (.cons (.int 99) (.cons (.int 10) (.cons (.int 100) .nil)))))))
def size (n : Nat) : Term := .bin .eq (.len (view n)) (.len (buf n))
def copy (n : Nat) : Term := .bin .eq (buf (n+2)) (view n)
def moves (n : Nat) (used drop : Int) : Term :=
  let i := Term.var (.bound 1)
  .all 1 .MathInt (.bin .imp
    (.bin .and (.bin .le (.int 0) i) (.bin .lt i (.bin .sub (.int used) (.int drop))))
    (.bin .eq (.get byte (view n) i) (.get byte (buf n) (.bin .add i (.int drop)))))
def expect (n : Nat) (i v : Int) : Term := .bin .eq (.get byte (buf n) (.int i)) (.int v)
def before (n : Nat) (drop used : Int) : Term :=
  .bin .and (.bin .le (.int drop) (.int used)) (.bin .le (.int used) (.len (buf n)))
def safe (n : Nat) (i : Int) : Term :=
  .bin .and (.bin .le (.int 0) (.int i)) (.bin .lt (.int i) (.len (buf n)))
def line : Term := .bin .and (.bin .and (.bin .and (expect 2 0 98)
  (expect 2 1 99)) (expect 2 2 10)) (expect 2 3 100)

variable {p : Program} [Meaning] {ρ : Valuation}

theorem transfer {n : Nat} {used drop : Int}
    (m : (moves n used drop).holds p ρ) (eq : (copy n).holds p ρ)
    (i : Int) (ok : 0 ≤ i ∧ i < used - drop) :
    (Term.get byte (buf (n+2)) (.int i)).val p ρ =
    (Term.get byte (buf n) (.int (i+drop))).val p ρ := by
  rw [moves,Term.holdsAll] at m
  have atIndex := m (.int i) .math
  simp [buf,view,copy,Valuation.with,numeric] at eq atIndex ⊢
  rw [eq]
  exact atIndex ok.1 ok.2

theorem lengthAfter {n : Nat} (len : (size n).holds p ρ) (eq : (copy n).holds p ρ) :
    ((buf (n+2)).val p ρ).children.length = ((buf n).val p ρ).children.length := by
  simp only [copy,size,Term.holdsEq,Term.valLen] at eq len
  rw [eq]
  exact Int.ofNat_inj.mp (EchoRows.intEq.mp len)

theorem afterFirst (init : initial.holds p ρ)
    (move : (moves 0 6 2).holds p ρ) (eq : (copy 0).holds p ρ) : line.holds p ρ := by
  rw [initial,Term.holdsEq] at init
  simp only [line,expect,Term.holdsAnd,Term.holdsEq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  all_goals
    rw [transfer move eq _ (by decide),Term.valGet,init]
    rfl

theorem afterSecond (first : line.holds p ρ)
    (move : (moves 2 4 3).holds p ρ) (eq : (copy 2).holds p ρ) :
    (expect 4 0 100).holds p ρ := by
  rw [line,Term.holdsAnd] at first
  rw [expect,Term.holdsEq,transfer move eq _ (by decide)]
  exact first.2

def firstBounds : List Term := [initial,size 0,copy 0]
def candidates : List (List Term × Term) :=
  [([initial],before 0 2 6),
   (firstBounds,safe 2 0),(firstBounds,safe 2 1),
   (firstBounds,safe 2 2),(firstBounds,safe 2 3),
   ([initial,moves 0 6 2,copy 0],line),
   (firstBounds,before 2 3 4),
   ([initial,size 0,copy 0,size 2,copy 2],safe 4 0),
   ([line,moves 2 4 3,copy 2],expect 4 0 100)]

def Sound (p : Program) [Meaning] (ρ : Valuation) (r : List Term × Term) : Prop :=
  EchoRows.chain (fun h => h.holds p ρ) (r.2.holds p ρ) r.1

theorem startLength (init : initial.holds p ρ) :
    ((buf 0).val p ρ).children.length = 6 := by
  rw [initial,Term.holdsEq] at init
  rw [init]
  rfl

theorem justified (r : List Term × Term) (mem : r ∈ candidates) : Sound p ρ r := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Sound,firstBounds,EchoRows.chain]
  · intro init
    simp only [before,Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt,Term.valLen,
      startLength init]
    decide
  all_goals try (intro init len eq; solve | simp [safe,(lengthAfter len eq).trans (startLength init)])
  · exact afterFirst
  · intro init len eq
    simp [before,(lengthAfter len eq).trans (startLength init)]
  · intro init len eq len' eq'
    simp [safe,(lengthAfter len' eq').trans ((lengthAfter len eq).trans (startLength init))]
  · exact afterSecond

def matchesRule (g : Obligation) (r : List Term × Term) : Bool :=
  decide (g.claim = r.2) && r.1.all fun h => decide (h ∈ g.hyps)

def accepts (g : Obligation) := candidates.any (matchesRule g)

theorem valid {g : Obligation} (ok : accepts g = true) : g.Valid p := by
  obtain ⟨r,mem,matched⟩ := List.any_eq_true.mp ok
  simp only [matchesRule,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at matched
  intro ρ _ hyps
  rw [matched.1]
  exact unchain (justified (p := p) (ρ := ρ) _ mem) fun t h => hyps t (matched.2 t h)

#print axioms transfer
#print axioms afterFirst
#print axioms afterSecond
#print axioms valid
end Makoto.S1.Raw.Full.Goal.EchoPair
