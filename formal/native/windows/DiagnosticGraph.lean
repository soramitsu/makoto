/- The message is a single stderr write. Each frame keeps the bytes
   already emitted and the remaining suffix. Only the call index is reset. -/
import WriteIndexed

namespace Windows

def diagnosticEdge (p : Image) (s : State) (row : List Nat) (rest : List (List Nat))
    (w : Write) : Option WriteFrame :=
  match external {p with scenario := writeCfg w} s .writeFile with
  | some (.inr t) =>
    if t.out = [] ∧ t.err = s.err ++ row.take w.count ∧ t.writeCalls = 1 then
      some ⟨{t with writeCalls := 0}, remainingWrites row rest w⟩
    else none
  | _ => none

def diagnosticNext (p : Image) (live : List Nat) (f : WriteFrame) : Option (List WriteFrame) :=
  match seekWrite p f.state 4096, f.pending with
  | some (.inl o), [] => if o = ⟨[], 1, f.state.err, live⟩ then some [] else none
  | some (.inr t), row :: rest =>
    if t.pc = .api .writeFile ∧ t.out = [] ∧ t.err = f.state.err ∧ t.writeCalls = 0 ∧
        writeSize p t = some row.length ∧ 0 < row.length ∧ row.length ≤ 4096 then
      (writeResponses row.length).mapM (diagnosticEdge p t row rest)
    else none
  | _, _ => none

-- Keep successor indices as witnesses. The bounded lookup makes each
-- recursive call refer to another row of this same table.
def diagnosticCheck (file : Option Image) (live : List Nat) (get : Nat → WriteFrame)
    (size start : Nat) : List (List Nat) → Bool
  | [] => true
  | cs :: rest =>
    cs.all (fun i => decide (i < size)) &&
    decide ((file.bind fun p => diagnosticNext p live (get start)) = some (cs.map get)) &&
    diagnosticCheck file live get size (start+1) rest

def Covered (file : Option Image) (live : List Nat) (get : Nat → WriteFrame)
    (size start len : Nat) : Prop :=
  ∀ i, start ≤ i → i < start + len → ∃ cs : List Nat,
    (∀ j ∈ cs, j < size) ∧ (file.bind fun p => diagnosticNext p live (get i)) = some (cs.map get)

theorem diagnosticRange {file : Option Image} {live : List Nat} {get : Nat → WriteFrame}
    {size start : Nat} {rows : List (List Nat)}
    (ok : diagnosticCheck file live get size start rows = true) :
    Covered file live get size start rows.length := by
  induction rows generalizing start with
  | nil => intro i lo hi; simp at hi; omega
  | cons cs rest ih =>
    rw [diagnosticCheck, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨bounds, next⟩, tail⟩ := ok
    intro i lo hi
    by_cases h : start = i
    · subst i
      exact ⟨cs, fun j mem => of_decide_eq_true (List.all_eq_true.mp bounds j mem),
        of_decide_eq_true next⟩
    · simp only [List.length_cons] at hi
      exact ih tail i (by omega) (by omega)

theorem joinDiagnostics {file : Option Image} {live : List Nat} {get : Nat → WriteFrame}
    {size start n m : Nat} (h : Covered file live get size start n)
    (k : Covered file live get size (start+n) m) : Covered file live get size start (n+m) := by
  intro i lo hi
  by_cases b : i < start+n
  · exact h i lo b
  · exact k i (by omega) (by omega)

end Windows
