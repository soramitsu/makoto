import DataCallLocalPreBytes

/-! Give each supported caller slot its own valuation at the reached
    call. Empty slots and holes are legitimate elements of the static
    model, so supply a default of the right carrier for each such hole.
    This does not license reading them. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def supported (p : Program) : Ty → Bool
  | .Unit | .Bool | .Int _ => true
  | .Box t | .Array t _ | .Option t => supported p t
  | .Slice t => wide p && supported p t
  | _ => false

def blank : Ty → Image
  | .Bool => .bool false
  | .Int _ => .int 0
  | .Box t => blank t
  | .Array t n => .node .list (List.replicate n (blank t))
  | .Slice _ => .node .list []
  | .Option _ => .node .none []
  | _ => .unit

def read : Ty → Value → Image
  | .Bool,.node (.bit b) _ => .bool b
  | .Int _,.node (.number n _) _ => .int n
  | .Box t,.node (.box _) [v] => read t v
  | .Array t _,.node .array xs | .Slice t,.node .array xs => .node .list (xs.map (read t))
  | .Option t,.node .some [v] => .node .some [read t v]
  | ty,_ => blank ty

variable {p : Program} {ty : Ty} {v : Value} {xs : List Value}

theorem blankFits (known : supported p ty = true) : Fit p true ty (blank ty) := by
  induction ty <;> try contradiction
  case Unit => exact .unit
  case Bool => exact .bool
  case Int t => exact .int (fun _ => by cases t <;> decide)
  case Box t ih => exact .box (ih known)
  case Array t n ih =>
    refine .list (by simp) ?_
    intro x mem
    rw [List.eq_of_mem_replicate mem]
    exact ih known
  case Slice => exact .slice (by simp) (by simp)
  case Option => exact .none

private theorem elems (h : ∀ x ∈ xs, Fit p true ty (read ty x) ∧ Goal.Sees (read ty x) x) :
    (∀ d ∈ xs.map (read ty), Fit p true ty d) ∧
      Goal.Sees (.node .list (xs.map (read ty))) (.node .array xs) := by
  constructor
  · intro d mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    exact (h x hit).1
  · refine .node rfl (List.length_map _) ?_
    intro i d x atD atX
    rw [List.getElem?_map,atX] at atD
    cases atD
    exact (h x (List.mem_of_getElem? atX)).2

theorem faithful (known : supported p ty = true) (held : Static.Has p true ty v) :
    Fit p true ty (read ty v) ∧ Goal.Sees (read ty v) v := by
  induction held with
  | @gap ty =>
    have eq : read ty empty = blank ty := by cases ty <;> rfl
    rw [eq]
    exact ⟨blankFits known,.gap⟩
  | unit => exact ⟨.unit,.node rfl rfl (by simp)⟩
  | bit => exact ⟨.bool,.node rfl rfl (by simp)⟩
  | number good => exact ⟨.int (fun _ => good),.node rfl rfl (by simp)⟩
  | box _ ih => exact ⟨.box (ih known).1,.box (ih known).2⟩
  | array _ ih =>
    obtain ⟨fit,seen⟩ := elems (fun x mem => ih x mem known)
    exact ⟨.list (by simp) fit,seen⟩
  | slice size _ ih =>
    obtain ⟨wide,inner⟩ := Bool.and_eq_true_iff.mp known
    obtain ⟨fit,seen⟩ := elems (fun x mem => ih x mem inner)
    exact ⟨.slice (fun _ => by simp [most,wide]; omega) fit,seen⟩
  | none => exact ⟨.none,.node rfl rfl (by simp)⟩
  | some _ ih =>
    refine ⟨.some (ih known).1,.node rfl rfl ?_⟩
    rintro (_|i) d x here there
    · cases here; cases there; exact (ih known).2
    · simp at here
  | vec | record | variant | refined => contradiction

#print axioms blankFits
#print axioms faithful
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
