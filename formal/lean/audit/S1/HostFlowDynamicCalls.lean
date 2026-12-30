import HostFlowDynamicLoopRows
import HostPairChecks

/-! Close a host caller and an ordinary leaf together. A shared byte
    range uses a uniform bound on the input domain. A pair of values
    uses the cost of the leaf's checked branch tree. Both rules use
    the original questions for the caller and the callee. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.CallsToLeaf
open Schema Raw Full Raw.Full.Goal Machine.VC
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def edge (p : Schema.Program) (j : Nat) (code : Block) (g : Func) (body : Block) : Bool :=
  match g.params with
  | [⟨0,.Ref⟩] =>
    Sequence.chain p (Sequence.borrow j) code && Calls.elems p g 0 &&
    g.requires.isEmpty && g.locals[0]?.any (fun d => decide (d.ty = .Slice (.Int .U8)))
  | [⟨0,.Value⟩,⟨1,.Value⟩] =>
    Sequence.chain p (Sequence.pairValues j) code && Sequence.valueTree body
  | _ => false

def inspect (p : Schema.Program) (i j : Nat) : Bool :=
  p.fns[i]?.any fun f => f.body.any fun code =>
  p.fns[j]?.any fun g => g.body.any fun body =>
    edge p j code g body && selection p [i,j] && Ceiling.scan p 96 1 code &&
    EchoReserve.contracts f && HostQuestions.Fixed.closedTable p &&
    (Goal.goals p f).isNone && (HostQuestions.walk p f none).isSome &&
    g.intrinsic.isNone && !g.mayDiverge && (Goal.goals p g).isSome &&
    match Static.block p g body (Static.begin g) with
    | some ⟨none,[]⟩ => true
    | _ => false

def found (p : Schema.Program) (i : Nat) : Bool :=
  (List.range p.fns.length).any (inspect p i)

variable {p : Schema.Program} {i j : Nat} {t : Packet}
  {f g : Func} {code body : Block} {rows goals : List Obligation}

structure Link (p : Schema.Program) (i j : Nat) (f g : Func) (code body : Block)
    (rows goals : List Obligation) : Prop where
  caller : p.fns[i]? = some f
  input : f.body = some code
  leaf : p.fns[j]? = some g
  output : g.body = some body
  shape : edge p j code g body = true
  selected : selection p [i,j] = true
  scan : Ceiling.scan p 96 1 code = true
  independent : EchoReserve.contracts f = true
  closed : HostQuestions.Fixed.closedTable p = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  decl : Calls.declared p g = true
  ordinary : g.intrinsic = none
  finite : g.mayDiverge = false
  generated : Goal.goals p g = some goals
  checked : Static.block p g body (Static.begin g) = some ⟨none,[]⟩

theorem checked (ok : inspect p i j = true) :
    ∃ f g code body rows goals, Link p i j f g code body rows goals := by
  simp only [inspect,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Option.isSome_iff_exists,Bool.not_eq_true'] at ok
  obtain ⟨f,idx,code,start,g,fn,body,last,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨e,sel⟩,scan⟩,plain⟩,closed⟩,absent⟩,rows,walk⟩,ordinary⟩,finite⟩,
    goals,gen⟩,stat⟩ := ok
  obtain ⟨other,hit,pass⟩ := StaticFlow.member (i := j) sel (by simp)
  rw [fn] at hit
  cases hit
  refine ⟨f,g,code,body,rows,goals,idx,start,fn,last,e,sel,scan,plain,closed,absent,walk,
    (Bool.and_eq_true_iff.mp pass).1,ordinary,finite,gen,?_⟩
  split at stat <;> first | assumption | contradiction

theorem original [Meaning] (link : Link p i j f g code body rows goals)
    (ordered : Ordered p t) :
    (i,rows.mergeSort Obligation.before) ∈ t.functions ∧ (j,goals) ∈ t.functions ∧
    Wrapper.AllGoals p rows ∧ Wrapper.AllGoals p goals := by
  obtain ⟨_,here,picked,yes⟩ := ordered.atBody link.caller (by simp [link.input])
  simp only [EchoProgram.picked,HostQuestions.goals,link.absent,link.walk] at picked
  cases picked
  obtain ⟨_,there,also,proof⟩ := ordered.atBody link.leaf (by simp [link.output])
  simp only [EchoProgram.picked,HostQuestions.retains p g link.generated] at also
  cases also
  exact ⟨here,there,fun _ mem => yes _ ((List.mergeSort_perm _ _).mem_iff.mpr mem),proof⟩

/-- The same budget works for all observations, worlds, arguments and
    admissible interpretations of the original equations. -/
def Budgeted (p : Schema.Program) (i j : Nat) (f : Func) (code : Block) (cost : Nat) :=
  ∀ [m : Meaning], Raw.Full.Goal.Follows p m → ∀ obs, HostQuestions.Fixed.Agrees p obs →
    ∀ args, Static.Admissible p f args → Requires p f args →
    ∀ input w b limit, ∃ time, time ≤ cost ∧
      Checks [i,j] p i f code args input obs w b limit time (Sequence.promises args)

theorem bounded [base : Meaning] (law : Raw.Full.Goal.Follows p base)
    (link : Link p i j f g code body rows goals)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t) :
    ∃ cost, Budgeted p i j f code cost := by
  have shape := link.shape
  unfold edge at shape
  split at shape
  · rename_i params
    simp only [Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,decide_eq_true_eq] at shape
    obtain ⟨⟨⟨chain,slice⟩,empty⟩,d,idx,ty⟩ := shape
    obtain ⟨cap,all⟩ := Sequence.uniformBytes link.decl params ⟨d,idx,ty⟩ link.finite
      link.output link.checked link.generated (original link (ordered base law)).2.2.2
    refine ⟨Sequence.allowance cap code,?_⟩
    intro m eqs obs agree args good req input w b limit
    letI := m
    obtain ⟨_,_,caller,leaf⟩ := original link (ordered m eqs)
    have start := fun s (prep : Calls.prepare p f args = some s) =>
      Wrapper.initialPending link.walk link.input caller good req prep
    cases limit
    · exact ⟨_,Nat.le_refl _,Sequence.timedChecks link.selected link.caller agree chain start
        link.leaf link.decl link.ordinary params slice link.finite link.output link.checked
        link.generated leaf (N := cap) (fun v suits pre => all v suits ⟨pre.1,by simp [empty]⟩)⟩
    exact ⟨0,Nat.zero_le _,Sequence.borrowChecks link.selected link.caller agree chain start
      link.leaf link.decl link.ordinary params slice link.finite link.output link.checked
      link.generated leaf⟩
  · rename_i params
    obtain ⟨chain,tree⟩ := Bool.and_eq_true_iff.mp shape
    refine ⟨Sequence.allowance (Sequence.valueCost body) code,?_⟩
    intro m eqs obs agree args good req input w b limit
    letI := m
    obtain ⟨_,_,caller,leaf⟩ := original link (ordered m eqs)
    exact ⟨_,Nat.le_refl _,Sequence.pairChecks link.selected link.caller agree chain
      (fun _ prep => Wrapper.initialPending link.walk link.input caller good req prep)
      link.leaf link.decl link.ordinary params link.finite link.output link.checked
      link.generated leaf tree⟩
  contradiction

/-- Pick the bound before the observation. The model used to justify
    both sets of questions is then extended to agree with that observation. -/
theorem uniform [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (link : Link p i j f g code body rows goals)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t) :
    EchoReserve.Uniform p i := by
  obtain ⟨cost,proof⟩ := bounded law link ordered
  intro other idx args good req
  rw [link.caller] at idx
  cases idx
  refine ⟨2,cost,fun input obs w b depth limit fuel enough => ?_⟩
  have eqs := HostQuestions.Fixed.extendFollows obs link.closed law
  have agree := HostQuestions.Fixed.extendAgrees p obs m
  obtain ⟨time,le,checks⟩ :=
    @proof (HostQuestions.Fixed.extend p obs m) eqs obs agree args good
      (EchoReserve.pre link.independent req) input w b limit
  have run := functionIff.mp (StaticFlow.condition link.selected (by simp) link.caller link.input
    good depth checks (n := fuel) (by
      intro must
      obtain ⟨room,steps,ticks⟩ := enough must
      exact ⟨⟨96,larger (by omega) link.scan⟩,by omega,by omega⟩))
  exact Wrapper.consequence link.caller run (fun _ _ _ _ h => EchoReserve.post link.independent h)

theorem allocation [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : found p i = true) (cursor : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p cursor i := by
  obtain ⟨_,_,pass⟩ := List.any_eq_true.mp ok
  obtain ⟨_,_,_,_,_,_,link⟩ := checked pass
  exact HostReserve.VC.Package.slotIff.mp
    (EchoReserve.reserve decl (uniform law link ordered) cursor)

#print axioms checked
#print axioms original
#print axioms bounded
#print axioms uniform
#print axioms allocation
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.CallsToLeaf
