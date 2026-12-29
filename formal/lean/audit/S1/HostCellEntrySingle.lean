import HostCellEntryConditions

/-! A local obligation is exact for one ordinary transition or for
    dispatch. Separating the head choice leaves both suffixes free. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

namespace Rules

open HostReserve.VC (snapshot attach fill strip operation nextAt agree select)

variable {st : State} {rs tail : Machine.Tape obs} {act : X Change}
  {Q : Goal} {J : Continue} {allow : Bool}

theorem single (room : spent Raw.machine b c = false)
    (ran : operation Raw.machine p f st c.live.stack o rs = fill tail act) :
    fixed p f b allow Q J (n+1) o rs c st ↔
      next p obs b allow Q J (fixed p f b allow Q J n o tail) c st act := by
  unfold operation at ran
  rw [fixed,eval]
  simp only [room,Bool.false_eq_true,ite_false,ran]
  cases act with
  | error why => cases why <;> first | rfl | exact invalid
  | ok change =>
    have typed : (engine obs o).shape p f (attach change.data tail) =
        Calls.shape p change.data.calls := rfl
    cases shape : Calls.shape p change.data.calls with
    | false =>
      simp only [fill,typed,shape,Bool.false_eq_true,ite_false,next,HostReserve.VC.follow,false_and]
      simp [accept,HostReserve.VC.accept]
    | true =>
      simp only [fill,typed,shape,ite_true,next,HostReserve.VC.follow,true_and]
      cases event : (Raw.step Raw.machine p b change.advice c).status <;>
        cases ret : change.result <;>
        simp [engine,HostReserve.engine,HostBox.engine,Machine.engine,accept,HostReserve.VC.accept,
          fixed,attach,snapshot]
      all_goals try exact priorOk _
      rename_i val
      cases final : Calls.finish p change.data.calls val <;> simp

theorem combine {prev : Heap.Oracle} :
    (∀ u, agree prev u (nextAt st act) → ∀ t : Machine.Tape obs,
        next p obs b allow Q J (fixed p f b allow Q J n u t) c st act) ↔
      next p obs b allow Q J (all p f obs b allow Q J n prev) c st act := by
  obtain ⟨t⟩ := Machine.possible obs
  cases act with
  | error why =>
    cases why <;> exact ⟨fun h => h prev (fun _ _ => rfl) t,fun h _ _ _ => h⟩
  | ok change =>
    simp only [next,HostReserve.VC.follow,nextAt]
    have same : agree prev prev change.data.next := fun _ _ => rfl
    cases (Raw.step Raw.machine p b change.advice c).status <;> cases change.result <;>
      first | exact ⟨fun h => h prev same t,fun h _ _ _ => h⟩
            | exact ⟨fun h => ⟨(h prev same t).1,fun u eq t => (h u eq t).2⟩,
                fun h u eq t => ⟨h.1,h.2 u eq t⟩⟩

#print axioms single
#print axioms combine

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
