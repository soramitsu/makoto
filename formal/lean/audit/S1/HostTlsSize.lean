import HostTlsCover
import HostTlsRun

/-! A scalar helper can also be entered directly. For local statements,
    returns and conditional branches, both generators compute the same
    walk. Reuse the obligations from the paired caller check. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsSize
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def simple : Block → Bool
  | [] => true
  | ⟨.If _ yes no,_,_⟩::tail => simple yes && simple no && simple tail
  | ⟨.Return _,_,_⟩::tail => simple tail
  | ⟨k,_,_⟩::tail => Sequence.plain k && simple tail

private theorem step {k : StmtKind} (ok : Sequence.plain k = true)
    (p : Schema.Program) (f : Func) (entry : List (Option Term)) (site : Nat) (sp : Schema.Span)
    (n : Nat) (vers : List Nat) (σ : Sym) :
    HostQuestions.stmt p f entry none ⟨k,site,sp⟩ n vers σ =
      Goal.stmt p f entry ⟨k,site,sp⟩ n vers σ := by
  rw [HostQuestions.stmt,Goal.stmt]
  cases k <;> first | contradiction | simp only [HostQuestions.action]

private theorem block (ok : simple code = true) (p : Schema.Program) (f : Func)
    (entry : List (Option Term)) (n : Nat) (vers : List Nat) (σ : Sym) :
    HostQuestions.block p f entry none code n vers σ = Goal.block p f entry code n vers σ := by
  induction code using simple.induct generalizing n vers σ with
  | case1 => rw [HostQuestions.block,Goal.block]
  | case2 _ _ _ _ _ _ yes no tail =>
    simp only [simple,Bool.and_eq_true] at ok
    rw [HostQuestions.block,Goal.block,HostQuestions.stmt,Goal.stmt]
    simp only [HostQuestions.action,Goal.action,yes ok.1.1,no ok.1.2,tail ok.2]
    rfl
  | case3 _ _ _ _ tail =>
    rw [simple] at ok
    rw [HostQuestions.block,Goal.block,HostQuestions.stmt,Goal.stmt]
    simp only [HostQuestions.action,tail ok]
    rfl
  | case4 _ _ _ _ _ _ tail =>
    rw [simple] at ok <;> try assumption
    obtain ⟨kind,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [HostQuestions.block,Goal.block,step kind]
    simp only [tail more]
    rfl

theorem sameWalk (body : f.body = some code) (ok : simple code = true) (p : Schema.Program) :
    HostQuestions.walk p f none = Goal.walk p f := by
  simp only [HostQuestions.walk,Goal.walk,body,Option.bind_eq_bind,Option.bind_some,block ok]

theorem initial [Meaning] (leaf : TlsRows.Leaf p f code rows) (ok : simple code = true)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (prep : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) := by
  have made := leaf.generated
  rw [Goal.goals,← sameWalk leaf.body ok] at made
  cases walk : HostQuestions.walk p f none with
  | none => rw [walk] at made; contradiction
  | some gs =>
    rw [walk,Option.map_some,Option.some.injEq] at made
    refine Wrapper.initialPending walk leaf.body (fun g mem => leaf.valid g ?_) good pre prep
    rw [← made]
    exact (List.mergeSort_perm _ _).mem_iff.mpr mem

def verify (p : Schema.Program) : Bool :=
  p.fns[5]?.any fun f => f.body.any fun code =>
    simple code && Sequence.chain p Sequence.closed code && Ceiling.scan p 96 0 code &&
      Sequence.ticks max code == 9

theorem runs [base : Meaning] (ok : verify p = true) (cover : TlsCover.Cover p)
    (bundle : TlsRows.Bundle p) : TlsCover.Result p 5 := by
  intro f code idx body args good pre
  obtain ⟨g,x,rows,leaf⟩ := bundle.leaf
  have found := leaf.fn
  rw [idx] at found
  cases found
  have got := leaf.body
  rw [body] at got
  cases got
  obtain ⟨_,_,_,caller⟩ := bundle.caller
  have direct := cover.direct idx body
  simp only [verify,idx,body,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨usual,chain⟩,scan⟩,time⟩ := ok
  refine ⟨1,9,94,by decide,?_⟩
  intro input obs w b positive limit n enough
  letI := HostQuestions.Fixed.extend p obs base
  have sat : satisfies p 5 args input obs w b n limit
      (Sequence.source args (Sequence.ticks min code) (Sequence.ticks max code)) := by
    have start := fun s (prep : Calls.prepare p f args = some s) =>
      initial leaf usual good (SignRows.requires direct pre) prep
    apply functionIff.mp
    apply condition caller.selected (by simp) idx body good positive
      (Sequence.checks caller.selected idx (HostQuestions.Fixed.extendAgrees p obs base) chain start limit)
    intro total
    obtain ⟨_,steps,fuel⟩ := enough total
    rw [time]
    exact ⟨⟨96,larger (Nat.zero_le _) scan⟩,steps,fuel⟩
  apply Wrapper.consequence idx sat
  exact fun _ _ _ _ post => SignRows.post direct post.2.2

#print axioms sameWalk
#print axioms runs
end Makoto.S1.HostLive.StaticFlow.TlsSize
