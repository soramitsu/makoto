import HostHeapExportResume
import HostFlowDynamicHeapSource

/-! Generate goals over real input variables. A returned Shared cell
    contributes its payload image to a specification. Its identity and
    live ownership remain in Export.Result and never become data binders. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def visible : Option Cell → Full.Value
  | none => .node .none []
  | some cell => .node .some [cell.value]

def observation (args : List Full.Value) (v : Full.Value) : Goal.View :=
  ⟨Goal.inputs args,Goal.inputs args,image v,fun _ => .unit⟩

def valuation (f : Func) (args : List Full.Value) :=
  HeapAudit.values f args Full.unit

variable [Meaning] {p : Schema.Program} {f : Func} {args : List Full.Value}
  {ws hs : List Term} {x : Term} {i : Nat}

theorem inputs (v : Full.Value) :
    Shows p (valuation f args) (HeapAudit.before f) (observation args v) :=
  ⟨fun _ _ => HeapAudit.oldValue _ _ _,fun _ _ => HeapAudit.oldValue _ _ _,
    by simp [HeapAudit.before],by simp [HeapAudit.before]⟩

theorem typedInputs (typed : Static.Admissible p f args) (req : Requires p f args)
    (ok : shapes p (HeapAudit.initial f) = some ws)
    (assumed : HeapAudit.formulas p (HeapAudit.before f) f.requires = some hs) :
    (∀ x ∈ HeapAudit.initial f, Fit p false x.ty (valuation f args x.name)) ∧
    (∀ w ∈ ws ++ hs, w.holds p (valuation f args)) := by
  have all : ∀ x ∈ HeapAudit.initial f, Fit p true x.ty (valuation f args x.name) := by
    intro x mem
    obtain ⟨_,shape⟩ := shapesAll ok x mem
    exact HeapAudit.arguments typed req.1 mem shape
  refine ⟨fun x mem => (all x mem).loose,?_⟩
  intro w inside
  rcases List.mem_append.mp inside with earlier|later
  · obtain ⟨x,mem,_,shape,atW⟩ := shapesAt ok w earlier
    exact wfHolds (ρ := valuation f args) shape rfl (all x mem) w atW
  obtain ⟨c,member,printed⟩ := (HeapAudit.eachFormula assumed).2 w later
  have same := renders c.prop (inputs (p := p) (f := f) (args := args) Full.unit) printed
  simp only [Right,ite_true] at same
  apply same.mpr
  simpa [observation,Full.unit,image,Goal.label] using req.2 c member

theorem payload {v : Full.Value} (atTerm : (HeapAudit.entryTerms f)[i]? = some (some x))
    (atValue : args[i]? = some v) : x.val p (valuation f args) = image v := by
  rw [valuation,HeapAudit.oldValue _ _ _ atTerm]
  simp [Goal.inputs,atValue]

#print axioms typedInputs
#print axioms payload
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
