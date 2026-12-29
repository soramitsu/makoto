import HostSubsetReserve
import EchoProgramRelease

/-! Bring the sender and both environment readers back to their source
    contracts. Choose the parser bound before any host observation, so one
    threshold works for all reply streams and allocation cursors. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoReserve
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def direct : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩ | ⟨.Bool _,_,_⟩ => true
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Field a _,_,_⟩ => direct a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ => direct a && direct b
  | _ => false

def contracts (f : Func) : Bool :=
  f.requires.all (fun c => direct c.prop) && f.ensures.all (fun c => direct c.prop)

variable {p : Schema.Program} {f : Func} {rows : List Obligation} {code : Block}
  {args : List Full.Value} {M N : Meaning} {i n : Nat}

private theorem independent (e : Spec) (z : Goal.View) (ok : direct e = true) :
    @Goal.mean M p z e = @Goal.mean N p z e := by
  induction e using direct.induct generalizing z <;> simp only [direct,Bool.and_eq_true] at ok
  all_goals first
    | contradiction
    | rfl
    | rename_i ih; simp only [Goal.mean,ih _ ok]
    | rename_i ih₁ ih₂; simp only [Goal.mean,ih₁ _ ok.1,ih₂ _ ok.2]

theorem pre (plain : contracts f = true)
    (req : @Goal.Requires M p f args) : @Goal.Requires N p f args := by
  refine ⟨req.1,?_⟩
  intro c mem
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 c mem
  rw [independent (M := N) (N := M) c.prop _ ok]
  exact req.2 c mem

theorem post {s : Store} {v : Full.Value} (plain : contracts f = true)
    (done : @Goal.Promises M p f args s v) : @Goal.Promises N p f args s v := by
  intro c mem
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).2 c mem
  rw [independent (M := N) (N := M) c.prop _ ok]
  exact done c mem

def Uniform [Meaning] (p : Schema.Program) (i : Nat) :=
  ∀ f, p.fns[i]? = some f → ∀ args, Static.Admissible p f args → Goal.Requires p f args →
    ∃ d steps : Nat, ∀ input obs w (b : Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
      (limit = false → d ≤ b.depth ∧ steps ≤ b.steps ∧ 10 * steps + 4 ≤ fuel) →
      satisfies p i args input obs w b fuel limit (Sequence.promises args)

theorem sender [m : Meaning] (work : EchoProgram.Evidence p)
    (plain : p.fns[5]?.any contracts = true) : Uniform p 5 := by
  intro f fn args good req
  obtain ⟨g,body,qs,ok,_,done⟩ := work.send
  have shape : contracts f = true := by simpa only [fn,Option.any_some] using plain
  refine ⟨1,Repeat.duration body + 1,fun input obs w b depth limit fuel enough => ?_⟩
  have run := done m obs f fn args good (pre shape req) input w b depth limit fuel
    (fun total => (enough total).2)
  apply Wrapper.consequence fn run
  exact fun _ _ _ _ h => post shape h

theorem reader [m : Meaning] (bundle : PortRows.Bundle p) (law : Follows p m)
    (caller : ∃ f code rows, PortRows.Caller p i n f code rows)
    (plain : p.fns[i]?.any contracts = true)
    (parser : p.fns[17]?.any (fun g => g.requires.isEmpty) = true) : Uniform p i := by
  obtain ⟨f,code,qs,proof⟩ := caller
  obtain ⟨g,body,questions,_,parse⟩ := bundle.parse
  have leaf := parse (bundle.exactModel m law)
  have empty : g.requires = [] := by simpa [leaf.fn] using parser
  obtain ⟨cap,uniform⟩ := Sequence.uniformBytes leaf.decl leaf.params leaf.bytes leaf.finite
    leaf.body leaf.checked leaf.generated leaf.valid
  intro other fn args good req
  rw [proof.fn] at fn
  cases fn
  have shape : contracts f = true := by simpa only [proof.fn,Option.any_some] using plain
  refine ⟨2,Sequence.allowance cap code,fun input obs w b depth limit fuel time => ?_⟩
  have run : satisfies p i args input obs w b fuel limit
      (@Sequence.promises (HostQuestions.Fixed.extend p obs m) args) := by
    letI := HostQuestions.Fixed.extend p obs m
    have agree := HostQuestions.Fixed.extendAgrees p obs m
    have exactModel := PortRows.fixed bundle m law obs
    cases limit
    case true => exact PortRows.executes bundle proof exactModel obs agree args good (pre shape req) input w b depth fuel
    have parse' := parse exactModel
    apply functionIff.mp
    apply condition proof.selected (by simp) proof.fn proof.body good depth
    · apply Sequence.timedChecks proof.selected proof.fn agree proof.chain _ parse'.fn parse'.decl
        parse'.ordinary parse'.params parse'.slice parse'.finite parse'.body parse'.checked
        parse'.generated parse'.valid (N := cap)
        (fun v suits needed => uniform v suits ⟨needed.1,by simp [empty]⟩)
      exact fun _ prep => Wrapper.initialPending proof.walk proof.body proof.valid good (pre shape req) prep
    · intro total
      obtain ⟨room,steps,enough⟩ := time total
      exact ⟨⟨96,larger (by omega) proof.scan⟩,steps,enough⟩
  apply Wrapper.consequence proof.fn run
  exact fun _ _ _ _ h => post shape h

theorem reserve [Meaning] (decl : HostReserve.Bridge.declarations p = true)
    (runs : Uniform p i) (next : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Package.goals p next i := by
  intro f code fn _ args good req input
  obtain ⟨d,t,run⟩ := runs f fn args good req
  constructor
  · intro b depth obs w
    apply SourceReserve.transfer decl
    exact run input obs w b depth true _ (by simp)
  · intro _
    refine ⟨d,t,fun b depth room steps obs w => ?_⟩
    apply SourceReserve.transfer decl
    apply run input obs w b depth false
    intro _
    exact ⟨room,steps,by change _ ≤ 10*b.steps+4; omega⟩

end Makoto.S1.HostLive.StaticFlow.EchoReserve
