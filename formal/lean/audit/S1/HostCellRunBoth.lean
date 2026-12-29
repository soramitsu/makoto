import HostCellRunStage

/-! From the checked first grant, cover all parent and worker
    selections through both outcomes of the second spawn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 5900000

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}
    {next last worker : Start} {bytes : List UInt8} {r : Table} {n : Nat}

def Bounded (m : Mutex.Machine) (r : Table) (fuel : Nat) : Prop :=
  (∀ path ids count, path 0 = .running r → Decision.Run m path ids count → count ≤ fuel) ∧
  ∀ out, Tasks.Reachable m (.running r) out →
    Tasks.Reachable m out (.fault .limit) ∧ (Decision.Stopped m out ↔ out = .fault .limit)

theorem Stage.bounded (h : Stage p o last worker r n) : Bounded (host p o) r (n+1) := by
  refine ⟨fun _ _ _ beg run => ?_,?_⟩
  · simpa using h.bound run beg
  intro out reach
  rcases h.classify reach with rfl|⟨_,_,rfl,now⟩
  · exact ⟨.refl,fun _ => rfl,fun _ _ more => by cases more⟩
  obtain ⟨_,_,_,read,fire⟩ := now.parent
  exact ⟨now.canStop,fun stop => False.elim (stop _ (.schedule read fire)),fun e => by contradiction⟩

theorem betweenFromBytes (ok : check bytes = some (p,s,next,last,worker))
    (one : o 0 = true) (two : o 1 = true) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ header launch z child,
      Scheduled p o s header launch z child ∧
      let r := resultPool (incoming s o launch) z child true
      Tasks.Reachable (host p o) (.running s.firstPool) (.running r) ∧
      Between p o last worker r true 0 ∧ Bounded (host p o) r 9 := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨now,limit,prior⟩ := jobs ok one two
  obtain ⟨unique,both,born,_⟩ := secondFork ok one two
  obtain ⟨header,launch,z,child,stop,final,f,h,fn,⟨_,_,entry⟩,ran,post,second,_⟩ := both
  let t := Post.suspended z (some 2) stop
  let r := resultPool (incoming s o launch) z child true
  have advance : (Choices.legacy p o).dispatch (back z (some 2)) = .next t :=
    Post.FromSpawn.dispatch (yes := true) post h.callerId h.memory
  have start : (host p o).dispatch (back z (some 2)) = .next t := by
    simp [host,Decision.host,Choices.machine,advance,Choices.route,extend]
  have pending : Between p o last worker r true 0 := by
    refine ⟨now,limit,second.frame,⟨_,post.active,?_⟩,?_,WorkerTurn.resident s o,
      ((incomingOnly (s := s) (o := o) (a := launch)).fork rfl z child).vacant,rfl⟩
    · simp only [if_true]
      exact ⟨t,start,issued h entry fn post ran second born⟩
    · exact (prior h).starts
  exact ⟨unique,header,launch,z,child,h,liftRun (Choices.prefixRun post.reached),pending,
    (Stage.pending pending).bounded⟩

#print axioms Stage.bounded
#print axioms betweenFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
