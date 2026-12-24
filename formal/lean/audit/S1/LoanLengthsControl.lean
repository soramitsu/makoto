import LoanLengthsCalls

namespace Makoto.S1.Loans.Nested.Borrow.Lengths
open NativeProof CoreJson EvidenceReplay Sequence.Certificates
set_option autoImplicit false

/-- Even if a valid direct matrix proves the very same source integer
inequality, that is a different native evidence route. -/
theorem refuseDirect {t : Ticket} {id binder : String} {l : Layout} {w : Cap} {c : Cert}
    (seen : EvidenceRead.read t.file = some c) (mode : c.translation = .direct) :
    t.check id binder l w = none := by
  cases ok : t.check id binder l w with
  | none => rfl
  | some token =>
    cases token
    obtain ⟨c',decoded,_,_,route,_⟩ := contents ok
    rw [seen] at decoded
    cases decoded
    rw [mode] at route
    cases h : t.raw.via.isEmpty <;> simp [h,collapsed] at route

namespace Controls
def val : J := .arr [.str "var",.nat 0]
def proj (x : J) := J.arr [.str "app",.str "Makoto.Seq.len",
  .arr [.arr [.str "proj",x,.str "f_bytes"]]]
def old : J := .arr [.str "var",.nat 1]
def width : J := .arr [.str "eq",proj old,.arr [.str "int",.str "3"]]
def alias : J := .arr [.str "eq",val,old]
def claim : J := .arr [.str "lt",.arr [.str "int",.str "2"],proj val]
def raw : Source := ⟨["x2_row","x1_row"],[alias,width],claim,0,[1]⟩
def col : Layout := ⟨["f_bytes"],3⟩
def upper : Cap := ⟨2,true⟩

theorem usable : raw.valid "x2_row" col upper = true := by decide +kernel

theorem malformed :
    raw.valid "x1_row" col upper = false ∧
    raw.valid "x2_row" ⟨["f_other"],3⟩ upper = false ∧
    raw.valid "x2_row" ⟨["f_bytes"],4⟩ upper = false ∧
    raw.valid "x2_row" col ⟨1,true⟩ = false ∧
    raw.valid "x2_row" col ⟨2,false⟩ = false ∧
    ({raw with binders := ["x2_row","x2_row"]}).valid "x2_row" col upper = false ∧
    ({raw with via := []}).valid "x2_row" col upper = false ∧
    ({raw with hyps := [width]}).valid "x2_row" col upper = false ∧
    ({raw with hyps := [alias,.arr [.str "or",width,alias]]}).valid "x2_row" col upper = false ∧
    ({raw with hyps := [alias,.arr [.str "imp",alias,width]]}).valid "x2_row" col upper = false ∧
    ({raw with claim := .arr [.str "lt",.arr [.str "int",.str "3"],proj val]}).valid
      "x2_row" col ⟨3,true⟩ = false ∧
    literal (.arr [.str "int",.str "02"]) = none ∧
    literal (.arr [.str "int",.str "-1"]) = none := by decide +kernel
end Controls
end Makoto.S1.Loans.Nested.Borrow.Lengths
