import HostCellDecisionParent

/-! Every finite maximal schedule from the checked statistics constructor
    reaches an allocation denial, the actual parent step limit, or a
    successful first service action. No minimum run length, successful
    allocation, service response or scheduling policy is assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Choices
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Checked (p : Schema.Program) (s : Chain) (launch z child : Start)
    (decl : Func) (deny accept : Post.Config) : Prop where
  inspect : ∃ header, Accept.inspect p = some (s,header,launch,z,child)
  launchFn : ∃ f out, EchoParent.Launch.inspect p = some (f,out)
  refused : ∃ finalN, Post.validate p z (Post.selected false) = some (deny,finalN)
  granted : ∃ finalY, Post.validate p z (Post.selected true) = some (accept,finalY)
  handoff : EchoHandoff.verify p = true
  close : ∃ loc code sites, EchoClose.Bundle p decl loc code sites
  accepted : EchoClose.accepts p = true

def Outcome (p : Schema.Program) (s : Chain) (launch z child : Start)
    (decl : Func) (deny accept : Post.Config) (o : Heap.Oracle)
    (path : Nat → State) (ids : Nat → Nat) (n : Nat) :=
  if o 0 && o 1 then
    path 7 = .running (incoming s o launch) ∧
    ∃ b w i a k, Child.Dispatch p decl b z root.budget cells 1 0 child w ∧
      (∃ sp, Goal.EchoStart.Worker p decl b sp) ∧ 9 ≤ i ∧ i < 11 ∧ i < n ∧ path i = .running a ∧
      Stage (incoming s o launch) z child w deny accept a k ∧
      Earlier path ids child w i ∧ a.cells = (s.finished o).cells ∧
      ((ids i = 1 ∧ n = i+1 ∧ path n = .fault .limit ∧
        Chosen (host p o) a 1 (.fault .limit) ∧ LimitAt p a z deny accept) ∨
       (ids i = 2 ∧ a.tasks.read 2 = some (.live 14 w) ∧ i+1 < n ∧
        ∃ u, path (i+1) = .running u ∧ Chosen (host p o) a 2 (.running u) ∧
          Response p b w a u ∧ ∃ out, Chosen (host p o) u 1 out))
  else n = (if o 0 then 6 else 3) ∧ path n = .exit (number 2 .U8)

variable {p : Schema.Program} {s : Chain} {launch z child : Start}
    {decl : Func} {deny accept : Post.Config} {o : Heap.Oracle}
    {path : Nat → State} {ids : Nat → Nat} {n : Nat} {x : State}

theorem maximal [Meaning] (checked : Checked p s launch z child decl deny accept)
    (beg : path 0 = .running s.firstPool) (run : Run (host p o) path ids n)
    (last : Stopped (host p o) (path n)) :
    Outcome p s launch z child decl deny accept o path ids n := by
  obtain ⟨header,input⟩ := checked.inspect
  have before := prelude input o (WorkerTurn.handle p)
  unfold Outcome
  split
  · rename_i ok
    rw [if_pos ok] at before
    obtain ⟨le,eq⟩ := follows before run beg last
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,out,launchFn⟩ := checked.launchFn
    obtain ⟨finalN,no⟩ := checked.refused
    obtain ⟨finalY,yes⟩ := checked.granted
    obtain ⟨loc,code,sites,close⟩ := checked.close
    have h := Accept.scheduled input launchFn one two
    obtain ⟨_,g,b,sp,w,worker,d,rows⟩ :=
      exhaustive input launchFn one two no yes (WorkerTurn.handle p)
    obtain ⟨i,a,k,lo,hi,lt,pool,stage,past,action⟩ := boundary rows run last le eq rfl
    have same : a.cells = (s.finished o).cells := (Choices.reachable rows stage).2
    have fresh : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
      rw [same,WorkerTurn.resident]
    obtain ⟨matchFn,u,result,exactResult⟩ := firstAction worker d checked.handoff close checked.accepted fresh o
    subst g
    refine ⟨eq,b,w,i,a,k,d,⟨sp,worker⟩,lo,hi,lt,pool,stage,past,same,?_⟩
    rcases action with ⟨id,done,stop,chosen⟩|⟨id,live,fire⟩
    · exact .inl ⟨id,done,stop,chosen,parentLimit h no yes rows stage chosen⟩
    · have after := (exactResult _).mp fire
      have chosen := (run i lt).task pool
      rw [id,after] at chosen
      obtain ⟨t,parent⟩ := result.enabled d h yes stage live
      have next : At (host p o) (.running u) 1 t := ⟨_,rfl,parent⟩
      exact .inr ⟨id,live,last.before lt after ⟨t,next.move⟩,u,after,chosen,result,t,parent⟩
  · rename_i denied
    rw [if_neg denied] at before
    exact exit run beg last before

theorem terminal [Meaning] (checked : Checked p s launch z child decl deny accept)
    (reach : Tasks.Reachable (host p o) (.running s.firstPool) x)
    (stop : Stopped (host p o) x) :
    ∃ n path ids, path 0 = .running s.firstPool ∧ Run (host p o) path ids n ∧
      path n = x ∧ Outcome p s launch z child decl deny accept o path ids n := by
  obtain ⟨k,trace,selected,beg,run,endEq⟩ := scheduled reach
  exact ⟨k,trace,selected,beg,run,endEq,maximal checked beg run (endEq.symm ▸ stop)⟩

theorem Run.after {m : Mutex.Machine} (run : Run m path ids n) {k : Nat} (le : k ≤ n) :
    Tasks.Reachable m (path k) (path n) := by
  induction n with
  | zero =>
    have eq : k = 0 := by omega
    rw [eq]
    exact .refl
  | succ n ih =>
    by_cases lt : k ≤ n
    · exact .step (ih (fun i hi => run i (by omega)) lt) (run n (by omega)).move
    · have eq : k = n+1 := by omega
      rw [eq]
      exact .refl

/-- A different fault, including an invalid access, must be downstream
    of an actual successful service turn. The remaining suffix is left
    explicit and requires its own safety proof. -/
theorem otherFault [Meaning] {why : Raw.Full.Fault}
    (checked : Checked p s launch z child decl deny accept)
    (reach : Tasks.Reachable (host p o) (.running s.firstPool) (.fault why))
    (ne : why ≠ .limit) :
    o 0 = true ∧ o 1 = true ∧ ∃ b w a u,
      Child.Dispatch p decl b z root.budget cells 1 0 child w ∧
      Tasks.Reachable (host p o) (.running s.firstPool) (.running a) ∧
      a.cells = (s.finished o).cells ∧ a.tasks.read 2 = some (.live 14 w) ∧
      Chosen (host p o) a 2 (.running u) ∧ Response p b w a u ∧
      Tasks.Reachable (host p o) (.running u) (.fault why) := by
  obtain ⟨n,trace,selected,beg,run,last,outcome⟩ := terminal checked reach (by intro _ step; cases step)
  unfold Outcome at outcome
  split at outcome
  · rename_i ok
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,b,w,i,a,_,d,_,_,_,lt,pool,_,_,same,stop⟩ := outcome
    rcases stop with ⟨_,_,limit,_⟩|⟨_,live,_,u,after,chosen,result,_⟩
    · rw [last] at limit
      cases limit
      contradiction
    · have before := run.reachable (Nat.le_of_lt lt)
      rw [beg,pool] at before
      have suffix := run.after lt
      rw [after,last] at suffix
      exact ⟨one,two,b,w,a,u,d,before,same,live,chosen,result,suffix⟩
  · obtain ⟨_,returned⟩ := outcome
    rw [last] at returned
    contradiction

#print axioms Run.after
#print axioms otherFault
#print axioms maximal
#print axioms terminal
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
