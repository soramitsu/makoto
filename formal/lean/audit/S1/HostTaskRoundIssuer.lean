import HostTaskRoundCarry

/-! Every successful launch comes from the real parent. Every
    running worker selection is a WorkerMove, even in the middle
    of a conversion. A worker cannot join or issue another task. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {child : Mutex.Start} {k : Option Nat → Mutex.Start} {bs : List UInt8}

theorem Carrying.issuer (h : Carrying r) (live : r.tasks.read i = some (.live tag q))
    (offer : (fullDriver p a).dispatch q = .spawn j child k) : i = 1 ∧ tag = 10 := by
  by_cases main : i = 1
  · exact ⟨main,(h.active live).2.2.1 main⟩
  have held := h.worker (p := p) (a := a) live main
  rw [offer] at held
  contradiction

theorem Carrying.selection (h : Carrying r) (live : r.tasks.read i = some (.live tag q))
    (fire : Tasks.Fire (fullDriver p a) r i tag ((fullDriver p a).dispatch q) (.running t)) :
    (i = 1 ∧ tag = 10) ∨
    (2 ≤ i ∧ tag = 14 ∧ WorkerMove (fullDriver p a) r t i ∧ Carrying t) := by
  obtain ⟨pos,_,parent,worker⟩ := h.active live
  by_cases main : i = 1
  · exact .inl ⟨main,parent main⟩
  exact .inr ⟨by omega,worker main,workerMove main live (h.worker live main).localAction fire,
    h.step live fire⟩

theorem Issuance.parent (born : Issuance p (fullDriver p a) r t j) (start : Carrying r) :
    ∃ b u q c k, Tasks.Reachable (fullDriver p a) (.running r) (.running b) ∧
      b.tasks.next = j ∧ b.tasks.read j = none ∧ b.tasks.read 1 = some (.live 10 q) ∧
      (fullDriver p a).dispatch q = .spawn 14 c k ∧ Born p q c ∧
      Tasks.Fire (fullDriver p a) b 1 10 ((fullDriver p a).dispatch q) (.running u) ∧
      u.tasks.next = j + 1 ∧ u.tasks.read j = some (.live 14 c) ∧
      Tasks.Reachable (fullDriver p a) (.running u) (.running t) := by
  obtain ⟨b,u,i,tag,q,c,k,path,atJ,empty,active,offer,init,hit,inc,row,tail⟩ := born.path
  obtain ⟨rfl,rfl⟩ := (start.later path).issuer active offer
  exact ⟨b,u,q,c,k,path,atJ,empty,active,offer,init,hit,inc,row,tail⟩

theorem parentFromBytes (ok : release bs a [] = some (p,r))
    (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t)) :
    Carrying t ∧
    (∀ j, 2 ≤ j → j < t.tasks.next →
      ∃ b u q c k, Tasks.Reachable (fullDriver p a) (.running r) (.running b) ∧
        b.tasks.next = j ∧ b.tasks.read j = none ∧ b.tasks.read 1 = some (.live 10 q) ∧
        (fullDriver p a).dispatch q = .spawn 14 c k ∧ Born p q c ∧
        Tasks.Fire (fullDriver p a) b 1 10 ((fullDriver p a).dispatch q) (.running u) ∧
        u.tasks.next = j + 1 ∧ u.tasks.read j = some (.live 14 c) ∧
        Tasks.Reachable (fullDriver p a) (.running u) (.running t)) ∧
    (∀ i tag q u, i ≠ 1 → t.tasks.read i = some (.live tag q) →
      Tasks.Fire (fullDriver p a) t i tag ((fullDriver p a).dispatch q) (.running u) →
      WorkerMove (fullDriver p a) t u i ∧ Carrying u) := by
  have first := Carrying.initial ok
  have last := first.later path
  obtain ⟨_,_,issued,_⟩ := suffixFromBytes ok path
  refine ⟨last,fun j low high => (issued j low high).parent first,?_⟩
  intro i tag q u other live fire
  exact ((last.selection live fire).resolve_left (fun main => other main.1)).2.2

#print axioms Carrying.issuer
#print axioms Carrying.selection
#print axioms Issuance.parent
#print axioms parentFromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
