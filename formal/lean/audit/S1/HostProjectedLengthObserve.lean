import HostProjectedRangeAdmit

/-! The certificate links an index slot to a row slot. It never
    uses an allocation capacity. Evidence about the two slots can
    travel through different operands of a move or a function call. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

abbrev Links := Nat → Nat → Bool
abbrev Origin := Nat → Option Nat
inductive Observation where
  | word (x : Int)
  | size (n : Nat)

def shows (v : Full.Value) : Observation → Prop
  | .word x => v = number x .Usize
  | .size n => v.kind.row = true ∧ v.children.length = n

def At (vs : List Full.Value) (i : Nat) (obs : Observation) : Prop :=
  ∃ v, vs[i]? = some v ∧ shows v obs

def Valid (s : Store) (rel : Links) : Prop :=
  ∀ i j x n, rel i j = true → At s.locals i (.word x) → At s.locals j (.size n) →
    0 ≤ x ∧ x < (n : Int)

def pull (rel : Links) (src : Origin) : Links := fun i j =>
  (src i).any fun l => (src j).any fun r => rel l r

def Back (s t : Store) (src : Origin) : Prop :=
  ∀ i j key, src i = some j → At t.locals i key → At s.locals j key

variable {rel : Links} {key : Observation} {v w : Full.Value}

theorem transfer {src : Origin} (h : Valid s rel) (back : Back s t src) :
    Valid t (pull rel src) := by
  intro i j x n fact a b
  simp only [pull,Option.any_eq_true] at fact
  obtain ⟨l,left,r,right,pair⟩ := fact
  exact h l r x n pair (back i l _ left a) (back j r _ right b)

theorem shape (same : v.kind = w.kind) (len : v.children.length = w.children.length)
    (new : shows w key) : shows v key := by
  cases key with
  | word x =>
    change w = number x .Usize at new
    subst w
    obtain ⟨k,xs⟩ := v
    change k = .number x .Usize at same
    change xs.length = 0 at len
    cases same
    cases List.length_eq_zero_iff.mp len
    rfl
  | size n =>
    simp only [shows,same,len] at *
    exact new

theorem unchanged (h : Calls.Stays i s t) (new : At t.locals i key) :
    At s.locals i key := by
  obtain ⟨w,hit,seen⟩ := new
  rcases h w hit with hole | ⟨v,old,same,len⟩
  · cases key with
    | word x =>
      change w = number x .Usize at seen
      subst w
      contradiction
    | size n =>
      simp only [shows,hole] at seen
      exact nomatch seen.1
  exact ⟨v,old,shape same len seen⟩

#print axioms transfer
#print axioms shape
#print axioms unchanged
end Makoto.S1.HostReserve.Projected.Lengths
