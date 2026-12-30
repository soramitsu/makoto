import HostFlowDynamicChain

/-! The root can have its own input list. Determine one cost before
    observing any host replies and transfer the final promises back
    to the original interpretation. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i : Nat} {rest : List Nat} {t : Packet}
  {f : Func} {code : Block}

def Checked (p : Schema.Program) (slots : List Nat) (i : Nat) (f : Func)
    (code : Block) (cost : Nat) :=
  ∀ [m : Meaning], Raw.Full.Goal.Follows p m → ∀ obs, HostQuestions.Fixed.Agrees p obs →
    ∀ args, Static.Admissible p f args → Requires p f args →
    ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ limit,
      Checks slots p i f code args input obs w b limit cost (Sequence.promises args)

theorem root (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (selected : selection p (i::rest) = true) (idx : p.fns[i]? = some f)
    (block : f.body = some code) (test : issued p f = true) (ok : route p code rest = true) :
    ∃ cost, Checked p (i::rest) i f code cost := by
  match rest with
  | [] => simp [route] at ok
  | [j] =>
    simp only [route,last,Bool.and_eq_true,Bool.or_eq_true] at ok
    rcases ok with ⟨ready,helper⟩ | ⟨ready,leaf⟩
    · obtain ⟨g,body,gs,fn,decl,ordinary,mode,finite,body',stat,gen,straight⟩ := line helper
      refine ⟨allowance body.length code,?_⟩
      intro m eqs obs agree args good pre input w b depth limit
      letI := m
      have full := ordered m eqs
      obtain ⟨_,made,_,caller⟩ := original full idx block test
      exact valueChecks selected idx agree ready
        (fun _ prep => Wrapper.initialPending made block caller good pre prep)
        fn decl ordinary mode finite body' stat gen
        (Split.original full (fun _ => true) j rfl g gs fn (by simp [body']) gen) straight
    obtain ⟨g,h,fn,ordinary,mode,slices,body',shape,away,valid⟩ := wrapped leaf
    refine ⟨allowance 2 code,?_⟩
    intro m eqs obs agree args good pre input w b depth limit
    letI := m
    have full := ordered m eqs
    obtain ⟨_,made,_,caller⟩ := original full idx block test
    obtain ⟨_,walk,_,accepted⟩ := original full fn body' valid
    exact mutableChecks selected idx agree ready
      (fun _ prep => Wrapper.initialPending made block caller good pre prep)
      fn ordinary mode slices body' (Wrapper.parts shape).2.1 away walk accepted
  | j::k::more =>
    rw [route,Bool.and_eq_true] at ok
    obtain ⟨g,body,cost,fn,plain,params,body',child⟩ :=
      nested selected ordered (fun _ h => List.mem_cons_of_mem _ h) ok.2
    refine ⟨allowance cost code,?_⟩
    intro m eqs obs agree args good pre input w b depth limit
    letI := m
    obtain ⟨_,made,_,caller⟩ := original (ordered m eqs) idx block test
    exact Nested.rootChecks selected idx agree ok.1
      (fun _ prep => Wrapper.initialPending made block caller good pre prep)
      fn plain params body' (child eqs obs agree b depth)

theorem checkedUniform [m : Meaning] {depth cost : Nat}
    (law : Raw.Full.Goal.Follows p m) (selected : selection p (i::rest) = true)
    (closed : HostQuestions.Fixed.closedTable p = true) (idx : p.fns[i]? = some f)
    (independent : EchoReserve.contracts f = true) (block : f.body = some code)
    (scan : Ceiling.scan p 96 depth code = true) (proof : Checked p (i::rest) i f code cost) :
    EchoReserve.Uniform p i := by
  intro other fn args good req
  rw [idx] at fn
  cases fn
  refine ⟨depth+1,cost,fun input obs w b depth limit fuel enough => ?_⟩
  have eqs := HostQuestions.Fixed.extendFollows obs closed law
  have agree := HostQuestions.Fixed.extendAgrees p obs m
  have checks := @proof (HostQuestions.Fixed.extend p obs m) eqs obs agree args good
    (EchoReserve.pre independent req) input w b depth limit
  have run := functionIff.mp (StaticFlow.condition selected (by simp) idx block
    good depth checks (n := fuel) (by
      intro must
      obtain ⟨room,steps,ticks⟩ := enough must
      exact ⟨⟨96,larger (by omega) scan⟩,steps,ticks⟩))
  exact Wrapper.consequence idx run (fun _ _ _ _ h => EchoReserve.post independent h)

theorem uniform [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : inspect p i rest = true) : EchoReserve.Uniform p i := by
  simp only [inspect,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨selected,closed⟩,f,idx,⟨independent,test⟩,code,block,scan,routed⟩ := ok
  obtain ⟨cost,proof⟩ := root ordered selected idx block test routed
  exact checkedUniform law selected closed idx independent block scan proof

theorem allocation [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : inspect p i rest = true) (cursor : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p cursor i :=
  HostReserve.VC.Package.slotIff.mp
    (EchoReserve.reserve decl (uniform law ordered ok) cursor)

#print axioms root
#print axioms uniform
#print axioms allocation
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain
