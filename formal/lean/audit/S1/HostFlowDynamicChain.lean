import HostFlowDynamicPairRows
import HostNestedBorrow
import HostNestedWork
import HostValueChecks
import HostLentChecks

/-! Check each edge in a finite chain of local calls. Each intermediate
    function can issue host requests and call the next one more than
    once. At the bottom, check a scalar leaf or a host wrapper with
    shared inputs and an exclusive output slice. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

private def equalRow (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

/-- A successful ordinary generation takes precedence, including the
    case of an empty list. Compare with the walk used by execution. -/
def issued (p : Schema.Program) (f : Func) : Bool :=
  letI : DecidableEq Obligation := equalRow
  (HostQuestions.walk p f none).any fun rows =>
    (HostQuestions.goals p f).any fun gs => decide (gs = rows.mergeSort Obligation.before)

def scalar (p : Schema.Program) (i : Nat) : Bool :=
  p.fns[i]?.any fun f =>
    (match f.params with | [⟨0,.Value⟩] => true | _ => false) &&
    Calls.declared p f && f.intrinsic.isNone && !f.mayDiverge &&
    (Goal.goals p f).isSome && f.body.any fun code =>
      valueLine code && match Static.block p f code (Static.begin f) with
      | some ⟨none,[]⟩ => true
      | _ => false

def wrapper (p : Schema.Program) (i : Nat) : Bool :=
  p.fns[i]?.any fun f =>
    (match f.params with | [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] => true | _ => false) &&
    ((List.range 4).all fun j => f.locals[j]?.any fun d => decide (d.ty = .Slice (.Int .U8))) &&
    f.intrinsic.isNone && issued p f &&
    f.body.any fun code => (Wrapper.recognize p code).any fun h => decide (4 ≤ h.dst)

def child (p : Schema.Program) (i : Nat) (test : Block → Bool) : Bool :=
  p.fns[i]?.any fun f =>
    f.params.isEmpty && f.intrinsic.isNone && issued p f && f.body.any test

def last (p : Schema.Program) (test : Sequence.Policy → Bool) (j : Nat) : Bool :=
  (test (byValue j) && scalar p j) || (test (byMutable j) && wrapper p j)

def path (p : Schema.Program) (i : Nat) : List Nat → Bool
  | [] => false
  | [j] => child p i fun code => last p (fun policy => Nested.plan p policy code) j
  | j::k::rest =>
    child p i (Nested.plan p (byNullary j)) && path p j (k::rest)

def route (p : Schema.Program) (code : Block) : List Nat → Bool
  | [] => false
  | [j] => last p (fun policy => chain p policy code) j
  | j::k::rest => chain p (byNullary j) code && path p j (k::rest)

def inspect (p : Schema.Program) (i : Nat) (steps : List Nat) : Bool :=
  selection p (i::steps) && HostQuestions.Fixed.closedTable p &&
    p.fns[i]?.any fun f => EchoReserve.contracts f && issued p f &&
    f.body.any fun code => Ceiling.scan p 96 steps.length code && route p code steps

variable {p : Schema.Program} {i j N : Nat} {slots rest : List Nat} {t : Packet}
  {f g : Func} {code body : Block} {rows : List Obligation}

theorem original [Meaning] (ordered : Ordered p t) (idx : p.fns[i]? = some f)
    (block : f.body = some code) (ok : issued p f = true) :
    ∃ rows, HostQuestions.walk p f none = some rows ∧
      (i,rows.mergeSort Obligation.before) ∈ t.functions ∧ Wrapper.AllGoals p rows := by
  simp only [issued,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨qs,gen,_,made,rfl⟩ := ok
  obtain ⟨_,mem,picked,proof⟩ := ordered.atBody idx (by simp [block])
  simp only [EchoProgram.picked,made] at picked
  cases picked
  exact ⟨qs,gen,mem,fun _ inside => proof _ ((List.mergeSort_perm _ _).mem_iff.mpr inside)⟩

theorem line (ok : scalar p j = true) :
    ∃ f code rows, p.fns[j]? = some f ∧ Calls.declared p f = true ∧ f.intrinsic = none ∧
      f.params = [⟨0,.Value⟩] ∧ f.mayDiverge = false ∧ f.body = some code ∧
      Static.block p f code (Static.begin f) = some ⟨none,[]⟩ ∧
      Goal.goals p f = some rows ∧ valueLine code = true := by
  simp only [scalar,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Option.isSome_iff_exists,Bool.not_eq_true'] at ok
  obtain ⟨f,idx,⟨⟨⟨⟨mode,decl⟩,plain⟩,finite⟩,rows,made⟩,code,block,straight,stat⟩ := ok
  refine ⟨f,code,rows,idx,decl,plain,?_,finite,block,?_,made,straight⟩
  · split at mode <;> first | assumption | contradiction
  split at stat <;> first | assumption | contradiction

theorem wrapped (ok : wrapper p j = true) :
    ∃ g h, p.fns[j]? = some g ∧ g.intrinsic = none ∧
      g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] ∧
      (∀ i, i < 4 → ∃ d, g.locals[i]? = some d ∧ d.ty = .Slice (.Int .U8)) ∧
      g.body = some (Wrapper.Head.body h) ∧ Wrapper.recognize p h.body = some h ∧
      4 ≤ h.dst ∧ issued p g = true := by
  simp only [wrapper,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,List.mem_range,
    Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  obtain ⟨g,fn,⟨⟨⟨mode,slices⟩,ordinary⟩,yes⟩,code,block,h,shape,away⟩ := ok
  obtain ⟨rfl,_,_⟩ := Wrapper.parts shape
  refine ⟨g,h,fn,ordinary,?_,slices,block,shape,away,yes⟩
  split at mode <;> first | assumption | contradiction

private theorem prepare [Meaning] {b : Raw.Budget}
    (selected : selection p slots = true) (mem : i ∈ slots)
    (idx : p.fns[i]? = some f) (params : f.params = []) (block : f.body = some code)
    (test : issued p f = true) (ordered : Ordered p t) (depth : 0 < b.depth) :
    Requires p f [] → Wrapper.Pending p f [] code (Goal.loaded f []) (fun _ => False) := by
  obtain ⟨g,look,accepted⟩ := StaticFlow.member selected mem
  rw [idx] at look
  cases look
  have init := (Sequence.nullaryBoot accepted idx params block depth Calls.noInput).1
  have good : Static.Admissible p f [] := ⟨by simp [params],by simp,by simp,by simp⟩
  obtain ⟨_,made,_,valid⟩ := original ordered idx block test
  exact fun pre => Wrapper.initialPending made block valid good pre init

/-- Extend a suspended caller across an ordinary single-value call. -/
theorem byScalar [Meaning] {obs : Machine.Obs} {b : Raw.Budget}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (params : f.params = []) (agree : HostQuestions.Fixed.Agrees p obs)
    (ready : Nested.plan p (byValue j) code = true)
    (start : Requires p f [] → Wrapper.Pending p f [] code (Goal.loaded f []) (fun _ => False))
    (helper : Nested.Helper p j N) :
    Nested.Callee p slots i f code b obs (allowance N code) := by
  apply Nested.build selected idx params agree ready start
  intro root entry H Q I
  refine ⟨Nested.layers p f i (byValue j) N H I,?_,?_⟩
  · refine ⟨fun _ _ _ h => .inl h,?_,?_⟩
    · rintro _ _ _ (before | active)
      · exact .inl before
      · exact .inr active.time
    rintro _ _ _ inv (before | active) fresh rs
    · exact .inl before
    exact .inr (timedChildStep selected inv active fresh rs)
  intro t x n spine s h dst k xs site span tail w inv rest extra deadline returnTo allowed
    length test stacked left fresh rs
  exact Nested.value selected idx helper inv rest extra deadline returnTo allowed
    length test stacked left fresh rs

def Runs (p : Schema.Program) (slots : List Nat) (i : Nat) (f : Func)
    (code : Block) (cost : Nat) :=
  ∀ [m : Meaning], Raw.Full.Goal.Follows p m → ∀ obs, HostQuestions.Fixed.Agrees p obs →
    ∀ b : Raw.Budget, 0 < b.depth → Nested.Callee p slots i f code b obs cost

theorem nested (selected : selection p slots = true)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (inside : ∀ j ∈ i::rest, j ∈ slots) (ok : path p i rest = true) :
    ∃ f code cost, p.fns[i]? = some f ∧ f.intrinsic = none ∧ f.params = [] ∧
      f.body = some code ∧ Runs p slots i f code cost := by
  induction rest generalizing i with
  | nil => simp [path] at ok
  | cons j rest ih =>
    have here := inside i (by simp)
    cases rest with
    | nil =>
      simp only [path,child,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
        List.isEmpty_iff,last,Bool.or_eq_true] at ok
      obtain ⟨f,idx,⟨⟨params,plain⟩,test⟩,code,block,lastStep⟩ := ok
      rcases lastStep with ⟨ready,helper⟩ | ⟨ready,leaf⟩
      · obtain ⟨g,body,gs,fn,decl,ordinary,mode,finite,body',stat,gen,straight⟩ := line helper
        refine ⟨f,code,allowance body.length code,idx,plain,params,block,?_⟩
        intro m eqs obs agree b depth
        letI := m
        have full := ordered m eqs
        have valid := Split.original full (fun _ => true) j rfl g gs fn (by simp [body']) gen
        apply byScalar selected idx params agree ready (prepare selected here idx params block test full depth)
        exact ⟨g,body,gs,fn,decl,ordinary,mode,finite,body',stat,gen,valid,
          fun _ _ _ => valueBound p g _ straight⟩
      obtain ⟨g,h,fn,ordinary,mode,slices,body',shape,away,valid⟩ := wrapped leaf
      refine ⟨f,code,allowance 2 code,idx,plain,params,block,?_⟩
      intro m eqs obs agree b depth
      letI := m
      have full := ordered m eqs
      obtain ⟨_,walk,_,accepted⟩ := original full fn body' valid
      exact Nested.borrowed selected idx params agree ready
        (prepare selected here idx params block test full depth) fn ordinary mode slices body'
        shape away walk accepted
    | cons k more =>
      rw [path,Bool.and_eq_true] at ok
      obtain ⟨g,body,cost,fn,ordinary,mode,body',run⟩ :=
        ih (i := j) (fun _ mem => inside _ (List.mem_cons_of_mem _ mem)) ok.2
      simp only [child,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
        List.isEmpty_iff] at ok
      obtain ⟨⟨f,idx,⟨⟨params,plain⟩,test⟩,code,block,ready⟩,_⟩ := ok
      refine ⟨f,code,allowance cost code,idx,plain,params,block,?_⟩
      intro m eqs obs agree b depth
      letI := m
      exact Nested.ordinary selected idx params agree ready
        (prepare selected here idx params block test (ordered m eqs) depth)
        fn ordinary mode body' (run eqs obs agree b depth)

#print axioms original
#print axioms byScalar
#print axioms nested
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain
