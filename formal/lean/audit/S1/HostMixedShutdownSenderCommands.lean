import HostMixedShutdownSenderLatest

/-! Track the sender's instruction stack without data assumptions
    on the standalone call. Returning ends that call, so the
    unchecked tail after a return is never a running suffix. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Continuous.Duration.SharedEntry.Walk.Rounds (Charged)
variable {msg : HostLive.Machine.Change emptyObs}


def InSender (c : Config Block) : Prop := c.saved = [] ∧ ∃ x, Stack x c.live.stack

theorem commandAt {stmt : Stmt} (atOp : c.live.stack = .block (stmt::xs)::tail)
    (free : locking stmt = false) (go : (Raw.step source p b a c).status = .running) :
    (act source b (line c xs tail) (plan p a stmt)).status = .running ∧
    (Raw.step source p b a c).state = (act source b (line c xs tail) (plan p a stmt)).state := by
  simp only [Raw.step,dispatch,atOp,source,uncons,fetch,free,Bool.false_and,
    Bool.false_eq_true,ite_false] at go ⊢
  split at go
  · contradiction
  · rename_i enough
    rw [if_neg enough]
    exact ⟨go,rfl⟩

theorem commandStack (mark : marked p = true)
    (hit : effectAt source Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (atOp : c.live.stack = .block xs::tail) (code : Flow x xs y) (rest : Stack y tail)
    (bottom : c.saved = []) (go : (Raw.step source p b a c).status = .running) :
    InSender (Raw.step source p b a c).state := by
  cases code with
  | nil =>
    rw [Raw.step,atOp]
    exact ⟨bottom,_,rest⟩
  | @next _ _ _ kind i sp xs flat _ next =>
    have ok := plain (p := p) (a := a) (i := i) (sp := sp) (b := b) (c := line c xs tail) flat
    obtain ⟨going,step⟩ := commandAt atOp ok.2.1 go
    rw [step,ok.2.2 going]
    exact ⟨bottom,_,.next next rest⟩
  | @host _ i sp args xs keep next =>
    obtain ⟨_,step⟩ := commandAt atOp rfl go
    rw [atOp] at hit
    have free (j : Nat) : Schema.Arg.Mut ⟨j,[]⟩ ∉ args := by
      intro member
      have bad := List.all_eq_true.mp keep _ member
      contradiction
    have performed : HostLive.Machine.perform p m (.Call (some 7) (.Fn 30) args []) =
        .ok ⟨u,a,none⟩ := hit
    have same := (sent (sp := sp) (site := i) rfl free mark performed).2.2.2
    rw [step,same]
    exact ⟨bottom,_,.next next rest⟩
  | branch left right next =>
    obtain ⟨going,step⟩ := commandAt atOp rfl go
    rw [step]
    simp only [plan] at going ⊢
    split at going
    · contradiction
    · rename_i good
      rw [if_neg good]
      split
      · exact ⟨bottom,_,.next left (.next next rest)⟩
      exact ⟨bottom,_,.next right (.next next rest)⟩
  | @loop _ sp head body xs inv dec unroll test iter next =>
    obtain ⟨_,step⟩ := commandAt atOp rfl go
    rw [step]
    let l : Loop := ⟨1,head,.Copy 5,inv,dec,body⟩
    have ok : LoopOK l := ⟨rfl,rfl,test,iter⟩
    exact ⟨bottom,_,.top (first := true) ok (.next next rest)⟩
  | ret =>
    have going := (commandAt atOp rfl go).1
    simp only [plan] at going
    split at going
    · contradiction
    simp [act,line,bottom] at going

#print axioms commandAt
#print axioms commandStack
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
