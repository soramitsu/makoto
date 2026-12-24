import LoanForwardSample

/-! All initial pairs of eleven bytes are admitted to the batch procedure.
Every untouched byte in both records survives all eight stores. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
open NativeProof CoreJson Forward
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 131072

abbrev Row := Fin 11 → UInt8

def strip (v : Row) : Value := .record 0 [.array [
  octet (v 0),octet (v 1),octet (v 2),octet (v 3),octet (v 4),octet (v 5),
  octet (v 6),octet (v 7),octet (v 8),octet (v 9),octet (v 10)]]
def device (l r : Row) : Value := .record 1 [strip l,strip r]
def input (l r : Row) : Frame := fun i => if i = 0 then some (device l r) else none
def writtenLeft (l : Row) : Row := fun i => if i = 10 then 101 else if i = 2 then 79 else l i
def writtenRight (r : Row) : Row := fun i => if i = 4 then 197 else r i

def stripDef : Schema.StructDef :=
  ⟨⟨"main","Strip"⟩,[⟨"data",.Array (.Int .U8) 11⟩],false,false,none,⟨0,0,36⟩⟩
def deviceDef : Schema.StructDef :=
  ⟨⟨"main","Device"⟩,[⟨"left",.Struct 0⟩,⟨"right",.Struct 0⟩],false,false,none,⟨0,38,90⟩⟩

theorem stripTyped (v : Row) : Typed g.types (.Struct 0) (strip v) := by
  refine .record (d := stripDef) (by core_refl) rfl ?_
  intro i f field z got
  cases i with
  | succ => simp [stripDef] at field
  | zero =>
    cases field
    cases got
    refine .array rfl ?_
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Typed.int (t := .U8) (fitsByte _)

theorem deviceTyped (l r : Row) : Typed g.types (.Struct 1) (device l r) := by
  refine .record (d := deviceDef) (by core_refl) rfl ?_
  intro i f field z got
  match i with
  | 0 => cases field; cases got; exact stripTyped l
  | 1 => cases field; cases got; exact stripTyped r
  | _+2 => simp [deviceDef] at field

theorem admitted (l r : Row) : Starts (g.env id).toWorld (sig 9) (input l r) := by
  have params : (sig 9).parameters = [0] := by core_refl
  have pos : (sig 9).positive = [] := by core_refl
  have decl : localTy (sig 9).slots 0 = some (.Struct 1) := by core_refl
  constructor
  · intro i ty x found seen
    cases i with
    | zero =>
      cases decl.symm.trans found
      cases seen
      exact deviceTyped l r
    | succ => simp [input] at seen
  · intro i mem
    simp [params] at mem
    subst i
    exact ⟨_,rfl⟩
  · intro i absent
    simp [params] at absent
    simp [input,absent]
  · simp [pos]

theorem writes (l r : Row) : effect (scripts 9) ((input l r) 0) =
    some (device (writtenLeft l) (writtenRight r)) := by rfl

theorem batch (l r : Row) : ∃ t,
    Summary.Result (post (g.env id) scripts) (g.env id) 9 (sig 9) (input l r) t ∧
    t 0 = some (device (writtenLeft l) (writtenRight r)) := by
  have lookup : (g.env id).lookup 9 = some (sig 9) := by core_refl
  obtain ⟨t,result⟩ := (receivedGuarantee p projected).2.2.returns _ _ lookup _ (admitted l r)
  exact ⟨t,result,result.summary.2.2.trans (writes l r)⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
