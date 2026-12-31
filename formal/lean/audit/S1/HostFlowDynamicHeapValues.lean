import HostFlowDynamicAutomatic
import HostHeapAcrossPackage

/-! An independent audit for allocation bodies. Contract questions range
    over the real arguments and an arbitrary result of the declared type.
    The new result binder cannot shadow a parameter. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.StaticBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def initial (f : Func) := Goal.params (f.locals.take f.params.length) 0
def resultVar (f : Func) : Var := ⟨f.params.length,f.ret,.result⟩
def context (f : Func) := initial f ++ [resultVar f]
def entryTerms (f : Func) := (initial f).map fun x => some (Term.var x.name)
def resultSupported (f : Func) : Bool := match f.ret with
  | .Slice _ => false
  | _ => true

def values (f : Func) (args : List Full.Value) (v : Full.Value) : Valuation
  | .free i _ => if i = f.params.length then image v else Goal.inputs args i
  | .bound _ => .unit

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {v : Full.Value}
    {l : Nat} {x : Var} {ws : List Term}

theorem position [Meaning] (atSlot : (initial f)[l]? = some x) :
    ∃ d, f.locals[l]? = some d ∧ l < f.params.length ∧ x = ⟨l,d.ty,.version l 0⟩ := by
  rw [initial,paramsAt,List.getElem?_take] at atSlot
  split at atSlot <;> try contradiction
  rename_i inside
  obtain ⟨d,atLocal,rfl⟩ := Option.map_eq_some_iff.mp atSlot
  exact ⟨d,atLocal,inside,by simp⟩

theorem arguments [Meaning] (typed : Static.Admissible p f args) (within : Within p f args)
    (slot : x ∈ initial f) (shape : wf p x.ty (.var x.name) = some ws) :
    Fit p true x.ty (values f args v x.name) := by
  obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp slot
  obtain ⟨d,localAt,lt,rfl⟩ := position atSlot
  have room : i < args.length := by rw [typed.count]; exact lt
  have found := List.getElem?_eq_getElem room
  have valid := Static.fitsHas (typed.typed _ _ _ found localAt)
  simp only [values,if_neg (Nat.ne_of_lt lt),Goal.inputs,found,
    Option.map_some,Option.getD_some]
  exact fitting shape (Static.widen valid) (typed.live _ (List.getElem_mem room))
    (imageSees valid) fun t same => within i _ d t found localAt same

theorem aligned [Meaning] (typed : Static.Admissible p f args) (within : Within p f args)
    (ret : resultSupported f = true) (out : Static.Has p false f.ret v)
    (ok : shapes p (context f) = some ws) :
    (∀ x ∈ context f, Fit p false x.ty (values f args v x.name)) ∧
    (∀ w ∈ ws, w.holds p (values f args v)) := by
  have all : ∀ x ∈ context f, Fit p true x.ty (values f args v x.name) := by
    intro x mem
    obtain ⟨_,shape⟩ := shapesAll ok x mem
    rcases List.mem_append.mp mem with earlier|last
    · exact arguments typed within earlier shape
    cases List.mem_singleton.mp last
    simp only [resultVar,values,ite_true]
    refine fitting shape (Static.widen out) (Static.hasLive out) (imageSees out) ?_
    intro t same
    simp [resultSupported,same] at ret
  refine ⟨fun x mem => (all x mem).loose,?_⟩
  intro w inside
  obtain ⟨x,mem,_,shape,atW⟩ := shapesAt ok w inside
  exact wfHolds (ρ := values f args v) shape rfl (all x mem) w atW

variable [Meaning]

theorem oldValue (f : Func) (args : List Full.Value) (v : Full.Value) {t : Term}
    (entry : (entryTerms f)[l]? = some (some t)) :
    t.val p (values f args v) = Goal.inputs args l := by
  obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp (by simpa only [entryTerms,List.getElem?_map] using entry :
    (initial f)[l]?.map (fun y => some (Term.var y.name)) = some (some t))
  cases Option.some.inj eq
  obtain ⟨d,_,lt,rfl⟩ := position hit
  change (if l = f.params.length then image v else Goal.inputs args l) = _
  exact if_neg (Nat.ne_of_lt lt)

#print axioms position
#print axioms aligned
#print axioms oldValue
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
