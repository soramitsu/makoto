import OpenCoreLedger

/-! A jump can end in a multi-way join. The producer may cut a
branch just before the next split. Candidate cut lengths come from
the witness. Every emitted branch must still be refuted using the
regenerated rows and checked weights. -/
namespace Makoto.S1.CoreVC.Native.OpenLoans
open Bridge NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxHeartbeats 4000000

def hints (r : Receipt) (s : Input) : Input :=
  let lens := (original r.bytes).toList.flatMap fun c => c.weights.map List.length
  {s with hints := {s.hints with difference := fun _ ms => lens.contains ms.length}}

def one (k : OpenCore.Model) (base : Bytes) (g : Goal) (r : Receipt) (p : Verify.Plan) :=
  ((Verify.compile p g).bind fun s => replay k base g r (hints r s)).isSome

def series (k : OpenCore.Model) (base : Bytes) : List Goal → List Receipt → List Verify.Plan → Bool
  | [],[],[] => true
  | g::gs,r::rs,p::ps => one k base g r p && series k base gs rs ps
  | _,_,_ => false

variable {k : OpenCore.Model} {base : Bytes} {g : Goal} {r : Receipt} {p : Verify.Plan}
    {gs : List Goal} {rs : List Receipt} {ps : List Verify.Plan}

theorem certified (yes : one k base g r p = true) : Certified k base g r := by
  simp only [one,Option.isSome_iff_exists,Option.bind_eq_some_iff] at yes
  obtain ⟨_,s,compiled,done⟩ := yes
  obtain ⟨bs,_,claim,hyps⟩ := Verify.generated compiled
  exact ⟨hints r s,bs,claim,hyps,done⟩

theorem replayed (ok : series k base gs rs ps = true) : Each (Certified k base) gs rs := by
  induction gs generalizing rs ps with
  | nil => cases rs <;> cases ps <;> first | contradiction | exact .nil
  | cons g gs ih =>
    cases rs <;> cases ps <;> try contradiction
    rw [series,Bool.and_eq_true] at ok
    exact .cons (certified ok.1) (ih ok.2)

theorem refuses (bad : ¬ Valid gs) : series k base gs rs ps ≠ true :=
  fun ok => bad (all_valid (replayed ok))

#print axioms certified
#print axioms replayed
#print axioms refuses
end Makoto.S1.CoreVC.Native.OpenLoans
