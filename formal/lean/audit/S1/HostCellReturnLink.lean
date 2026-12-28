import HostCellReturn

/-! Reinsert the unchanged scalar slots read by the qualified launch.
    Both projections of the frame give exactly the same spawn answer,
    worker grant and final caller as the decoded scheduler request. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child : Start}
  {stop final : Config}

def restore (q : Start) (j : Task) : Option HostSpawn.Snapshot := do
  let view ← parentSlots q
  return {view with grants := SharedCells.resume view.grants 14 j}

private theorem issued (q : Start) (j : Task) (aux : q.aux = (issuedTo j).slots)
    (socket : (store q).locals[27]? = some (number 1 .I64))
    (tag : (store q).locals[21]? = some (number 0 .U64)) :
    restore q j = some (HostSpawn.reply (cells.parent 1 0) request54 j) := by
  have same : (attach q 1 0).slots = (HostSpawn.reply (cells.parent 1 0) request54 j).slots := by
    funext i
    by_cases eq : i = 35
    · subst i; simp [attach,aux,issuedTo,HostSpawn.reply,EchoSpawn.request,setSlot,request54]
    · simp only [attach,aux,issuedTo,HostSpawn.reply,EchoSpawn.request,setSlot,if_neg eq,request54,
        EchoParent.Cells.parent,source,fixed] <;> rfl
  simp only [restore,parentSlots,socket,tag,Option.bind_eq_bind,Option.pure_def]
  exact congrArg (fun slots => some (HostSpawn.Snapshot.mk slots
    (SharedCells.resume source.grants 14 j))) same

private theorem afterReturn (q : Start) (j : Task) (aux : q.aux = (released j).slots)
    (socket : (store q).locals[27]? = some (number 1 .I64))
    (tag : (store q).locals[21]? = some (number 0 .U64)) :
    parentSlots q = some (if j.isSome then cells.parent 1 0 else EchoDetach.failure (cells.parent 1 0)) := by
  simp only [parentSlots,socket,tag]
  cases j with
  | some i =>
    simp only [attach,aux,released,Option.isSome_some,if_true]
    rfl
  | none =>
    have same : (attach q 1 0).slots = (EchoDetach.failure (cells.parent 1 0)).slots := by
      funext i
      by_cases eq : i = 38
      · subst i; simp [attach,aux,released,EchoDetach.failure,setSlot]
      · simp only [attach,aux,released,Option.isSome_none,Bool.false_eq_true,if_false,
          EchoDetach.failure,setSlot,if_neg eq,EchoParent.Cells.parent,source,fixed] <;> rfl
    exact congrArg (fun slots => some (HostSpawn.Snapshot.mk slots source.grants)) same

theorem matched (h : Scheduled p o s header launch z child) (yes : Bool)
    (ok : validate p z (selected yes) = some (stop,final)) :
    let j := selected yes
    let answer := HostSpawn.reply (cells.parent 1 0) request54 j
    restore (back z j) j = some answer ∧
    ∃ result, EchoDetach.run p answer = some (j,result) ∧
      parentSlots (continued z j final) = some result ∧
      result.grants = (cells.parent 1 0).grants := by
  intro j answer
  obtain ⟨branch,_⟩ := fromSpawn h yes ok
  obtain ⟨_,_,_,_,_,_,mem,_⟩ := h.selected yes
  change (back z j).data = launch.data at mem
  have socket : (store (back z j)).locals[27]? = some (number 1 .I64) := by
    rw [store,mem]; exact h.approach.socket
  have tag : (store (back z j)).locals[21]? = some (number 0 .U64) := by
    rw [store,mem]; exact h.approach.poll.parent
  have aux : (back z j).aux = (issuedTo j).slots := congrArg HostSpawn.Snapshot.slots branch.reply
  have checked : EchoDetach.check p = true := by
    simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true] at ok
    exact ok.choose_spec.1.1
  have free : EchoDetach.Free (cells.parent 1 0) := ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  have run := EchoDetach.routed checked free (cells.args 1 0) j (fun i _ => EchoParent.fresh cells 1 0 i)
  exact ⟨issued _ _ aux socket tag,_,run,afterReturn _ _ rfl socket tag,by cases j <;> rfl⟩

#print axioms matched
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
