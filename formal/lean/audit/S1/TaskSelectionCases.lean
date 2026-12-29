import TaskSelectionVerdict
import TaskSelectionExample

/-! The example has one host reply and two possible callback results.
    Neither an absent reply nor an omitted failure is a certificate. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search.Demo
open Example
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def responses : Answers Cursor Nat Nat where
  compare := some inferInstance
  host
    | .ask => some [.fork 17]
    | _ => none
  lock q old := match q with
    | .lock => some [.ok (old+1,old),.error (old+2)]
    | _ => none

theorem faithful : Exact model responses := by
  constructor
  · intro q accepts k xs dispatch supplied
    cases q <;> simp [model,responses] at dispatch supplied
    obtain ⟨rfl,rfl⟩ := dispatch
    subst xs
    simp [eq_comm]
  · intro q j t call old xs dispatch supplied
    cases q <;> simp [model,responses] at dispatch supplied
    obtain ⟨rfl,rfl,rfl⟩ := dispatch
    subst xs
    intro y
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨fun _ => true,rfl⟩
      · exact ⟨fun _ => false,rfl⟩
    · rintro ⟨o,rfl⟩
      cases h : o 0 <;> simp

def good (v : Nat) := v == 0 || v == 17

theorem host : Bound.finishes model (fun v => good v = true) 5 (boot .ask) :=
  (correct (t := 0) (q := Cursor.ask) (n := 5) (test := good)
    (answer := true) faithful (by decide)).mp rfl

theorem short : ¬ Bound.finishes model (fun v => good v = true) 4 (boot .ask) := by
  intro done
  have h := (correct (t := 0) (q := Cursor.ask) (n := 4) (test := good)
    (answer := false) faithful (by decide)).mpr done
  contradiction

theorem callbackFailure :
    ¬ Bound.finishes model (fun _ => true = true) 3 (boot .mutex) := by
  intro done
  have h := (correct (t := 0) (q := Cursor.mutex) (n := 3) (test := fun _ => true)
    (answer := false) faithful (by decide)).mpr done
  contradiction

theorem noResponse : judge model closed good 5 (boot .ask) = none := by decide

#print axioms faithful
#print axioms host
#print axioms short
#print axioms callbackFailure
#print axioms noResponse
end Makoto.S1.Tasks.Selection.Terminal.Search.Demo
