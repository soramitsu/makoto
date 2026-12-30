import DataFuelBounds

/-! The amount consumed includes each comma or closing delimiter.
    At a recursive call the next value is strictly shorter than the
    whole accepted input, even when its start tape is unchanged. -/
namespace Makoto.S1.Raw.Fuel
open NativeProof.CoreJson
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open NativeProof.CoreJson (read)
variable {k : Nat}

def Reads (k : Nat) : Prop :=
  ∀ {cs v rest}, NativeProof.CoreJson.read k cs = some (v,rest) →
    rest.length < cs.length ∧ ∀ n, k ≤ n ∨ cs.length ≤ rest.length+n →
      NativeProof.CoreJson.read n cs = some (v,rest) ∧ Stable n v

abbrev Segment (α : Type) := Nat → Tape → List α → Option (J × Tape)

def Series {α : Type} (parse : Segment α) (value : α → J) (k : Nat) : Prop :=
  ∀ {cs acc v rest}, parse k cs acc = some (v,rest) →
    rest.length < cs.length ∧ ∀ n, k ≤ n ∨ cs.length ≤ rest.length+n →
      parse n cs acc = some (v,rest) ∧
      ((∀ x ∈ acc, Stable n (value x)) → Stable (n+1) v)

abbrev Arrays := Series elements id
abbrev Objects := Series fields Prod.snd

variable {α : Type} {parse : Segment α} {value : α → J}
    {cs tail rest : Tape} {acc : List α} {delim close : Char} {head : α} {v : J}

def suffix (parse : Segment α) (build : List α → J)
    (close delim : Char) (tail : Tape) (acc : List α) (n : Nat) :=
  if delim == close then some (build acc.reverse,tail)
  else if delim == ',' then parse n tail acc else none

theorem seriesStep {build : List α → J}
    (more : Series parse value k)
    (assembled : ∀ {acc n}, (∀ x ∈ acc, Stable n (value x)) → Stable (n+1) (build acc))
    (short : tail.length + 1 < cs.length)
    (first : ∀ n, k ≤ n ∨ cs.length ≤ tail.length+1+n →
      parse (n+1) cs acc = suffix parse build close delim tail (head::acc) n ∧
      Stable n (value head))
    (ok : parse (k+1) cs acc = some (v,rest)) :
    rest.length < cs.length ∧ ∀ n, k+1 ≤ n ∨ cs.length ≤ rest.length+n →
      parse n cs acc = some (v,rest) ∧
      ((∀ x ∈ acc, Stable n (value x)) → Stable (n+1) v) := by
  rw [(first k (.inl (Nat.le_refl _))).1,suffix] at ok
  by_cases last : (delim == close) = true
  · rw [if_pos last] at ok
    cases Option.some.inj ok
    refine ⟨by omega,?_⟩
    rintro (_|n) enough
    · omega
    obtain ⟨step,_⟩ := first n (by omega)
    refine ⟨by rw [step,suffix,if_pos last],?_⟩
    intro prev
    apply assembled
    intro x hx
    rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl|h
    · exact (first (n+1) (by omega)).2
    exact prev x h
  rw [if_neg last] at ok
  split at ok <;> try contradiction
  rename_i comma
  obtain ⟨small,again⟩ := more ok
  refine ⟨by omega,?_⟩
  rintro (_|n) enough
  · omega
  obtain ⟨step,_⟩ := first n (by omega)
  refine ⟨by rw [step,suffix,if_neg last,if_pos comma]; exact (again n (by omega)).1,?_⟩
  intro prev
  apply (again (n+1) (by omega)).2
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact (first (n+1) (by omega)).2
  exact prev x h

theorem arrays (readers : Reads k) (more : Arrays k) : Arrays (k+1) := by
  intro cs acc v rest ok
  have parsed := ok
  rw [elements] at parsed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at parsed
  obtain ⟨x,left,one,last⟩ := parsed
  cases left with
  | nil => contradiction
  | cons delim tail =>
    obtain ⟨short,again⟩ := readers one
    rw [List.length_cons] at short
    refine seriesStep (head := x) (close := ']') (delim := delim) more array short ?_ ok
    intro n enough
    obtain ⟨hit,stable⟩ := again n (by simpa using enough)
    refine ⟨?_,stable⟩
    rw [elements,hit]
    by_cases stop : delim = ']'
    · simp [suffix,stop]
    by_cases comma : delim = ',' <;> simp [suffix,guard,stop,comma]

theorem objects (readers : Reads k) (more : Objects k) : Objects (k+1) := by
  intro cs acc v rest ok
  have parsed := ok
  rw [fieldNext] at parsed
  simp only [named,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at parsed
  obtain ⟨key,quote,name,after,text,stored⟩ := parsed
  cases after with
  | nil => contradiction
  | cons colon body =>
    simp only [Option.bind_eq_some_iff,Prod.exists] at stored
    obtain ⟨_,allowed,x,left,one,last⟩ := stored
    cases left with
    | nil => contradiction
    | cons delim tail =>
      obtain ⟨short,again⟩ := readers one
      have shorter := quoted text
      have first := spelled quote
      rw [List.length_cons] at short shorter
      refine seriesStep (head := (name,x)) (close := '}') (delim := delim) (tail := tail)
        more object (by omega) ?_ ok
      intro n enough
      obtain ⟨hit,stable⟩ := again n (by rw [List.length_cons]; omega)
      refine ⟨?_,stable⟩
      rw [fieldNext]
      simp only [named,quote,text,Option.bind_eq_bind,Option.bind_some,allowed,hit]
      by_cases stop : delim = '}'
      · simp [suffix,stop]
      by_cases comma : delim = ',' <;> simp [suffix,guard,stop,comma]

#print axioms objects
#print axioms seriesStep
#print axioms arrays
end Makoto.S1.Raw.Fuel
