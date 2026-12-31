import HostMixedShutdownSenderCommands

/-! Follow every successful prefix of the standalone sender.
    The instruction stack and network preimage advance together. -/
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


theorem advanceStack (mark : marked p = true) (active : InSender c)
    (hit : effectAt source Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step source p b a c).status = .running) :
    InSender (Raw.step source p b a c).state := by
  obtain ⟨bottom,x,shape⟩ := active
  generalize eq : c.live.stack = stack at shape
  cases shape with
  | done => rw [eq] at hit;contradiction
  | next code rest => exact commandStack mark hit eq code rest bottom go
  | top ok rest =>
    simp only [Raw.step,eq,dispatch,phaseStep] at go ⊢
    split at go
    · contradiction
    rename_i paid
    rw [if_neg paid]
    exact ⟨bottom,_,.next ok.test (.head ok rest)⟩
  | head ok rest =>
    simp only [Raw.step,eq,dispatch,phaseStep] at go ⊢
    split at go
    · contradiction
    rename_i pass
    rw [if_neg pass]
    split
    · exact ⟨bottom,_,.next ok.iter (.body ok rest)⟩
    exact ⟨bottom,_,rest⟩
  | body ok rest =>
    rw [Raw.step,eq]
    exact ⟨bottom,_,.top (first := false) ok rest⟩

variable {out : Answer Block Mem Raw.Full.Value}

theorem networkDrive (net : network p = true) (mark : marked p = true)
    (active : InSender c) (old : recent m)
    (ran : drive source Continuous.eng p g b n c m = .success out) :
    recent out.memory := by
  induction n generalizing c m out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i d did
    obtain ⟨x,shape⟩ := active.2
    have now := updated net old did shape
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    · rename_i go empty
      have step := advanceStack mark active (show effectAt source Continuous.eng p g m c.live.stack =
        .ok ⟨d.data,d.advice,none⟩ by rw [did,← empty]) go
      cases rest : drive source Continuous.eng p g b n (Raw.step source p b d.advice c).state d.data with
      | rejected => rw [rest] at ran;contradiction
      | success u =>
        rw [rest] at ran
        cases ran
        exact ih (out := u) step now rest
    · split at ran <;> try contradiction
      cases ran
      exact now

#print axioms advanceStack
#print axioms networkDrive
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
