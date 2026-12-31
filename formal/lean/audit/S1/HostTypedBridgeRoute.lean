import HostTypedBridgeChecks
import HostFlowDynamicChainRun

/-! A finite family of ordinary by-value callees. Recover the original
    ordered obligations independently for the caller and every leaf.
    Each selected leaf may have its own arity and branch cost. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def leaf (p : Schema.Program) (j : Nat) : Bool :=
  p.fns[j]?.any fun g =>
    Calls.declared p g && g.intrinsic.isNone && !g.mayDiverge &&
    g.params.all (fun q => decide (q.mode = .Value)) &&
    (Goal.goals p g).isSome && g.body.any fun code =>
      valueTree code && match Static.block p g code (Static.begin g) with
      | some ⟨none,[]⟩ => true
      | _ => false

def permitted (p : Schema.Program) (children : List Nat) : Sequence.Policy :=
  fun j xs => children.contains j && p.fns[j]?.any fun g =>
    (Calls.operandsOf xs).any fun os => decide (g.params.length = os.length)

def price (p : Schema.Program) (j : Nat) : Nat :=
  (((p.fns[j]?).bind Func.body).map valueCost).getD 0

def longest (p : Schema.Program) (children : List Nat) :=
  (children.map (price p)).foldr max 0

def accepts (p : Schema.Program) (i : Nat) (children : List Nat) (fuel : Nat) : Bool :=
  selection p (i::children) && HostQuestions.Fixed.closedTable p && children.all (leaf p) &&
    p.fns[i]?.any fun f => EchoReserve.contracts f && Chain.issued p f &&
      f.body.any fun code => Ceiling.scan p fuel 1 code && chain p (permitted p children) code

variable {p : Schema.Program} {i j fuel : Nat} {children : List Nat} {xs : List Arg}
    {f : Func} {code : Block} {t : Packet}

theorem covers (mem : j ∈ children) : price p j ≤ longest p children := by
  induction children with
  | nil => contradiction
  | cons k ks ih =>
    rw [longest,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | more
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih more) (Nat.le_max_right _ _)

theorem eligible [Meaning] (ordered : Ordered p t) (all : children.all (leaf p) = true)
    (edge : permitted p children j xs = true) : Branches.Eligible p j xs (longest p children) := by
  obtain ⟨mem,kind⟩ := Bool.and_eq_true_iff.mp edge
  have inside := List.contains_iff_mem.mp mem
  have ok := List.all_eq_true.mp all j inside
  simp only [leaf,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
  obtain ⟨g,fn,⟨⟨⟨⟨decl,plain⟩,finite⟩,modes⟩,rows,gen⟩,body,block,tree,stat⟩ := ok
  simp only [fn,Option.any_some,Option.any_eq_true,decide_eq_true_eq] at kind
  obtain ⟨os,read,count⟩ := kind
  have verified := Split.original ordered (fun _ => true) j rfl g rows fn (by simp [block]) gen
  refine ⟨g,os,body,rows,valueCost body,fn,decl,plain,modes,read,count,finite,block,?_,
    gen,verified,?_,fun _ _ _ => treeBound p g _ tree⟩
  · split at stat <;> first | assumption | contradiction
  simpa [price,fn,block] using covers (p := p) inside

theorem caller (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (selected : selection p (i::children) = true) (all : children.all (leaf p) = true)
    (idx : p.fns[i]? = some f) (block : f.body = some code) (test : Chain.issued p f = true)
    (path : chain p (permitted p children) code = true) :
    Chain.Checked p (i::children) i f code (allowance (longest p children) code) := by
  intro m eqs obs agree args good pre input w b depth limit
  letI := m
  obtain ⟨_,walk,_,valid⟩ := Chain.original (ordered m eqs) idx block test
  exact Branches.checks selected idx agree path
    (fun _ prep => Wrapper.initialPending walk block valid good pre prep)
    (fun _ _ permitted => eligible (ordered m eqs) all permitted)

#print axioms covers
#print axioms eligible
#print axioms caller
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
