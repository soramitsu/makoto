import HostCellEntrySystem
import HostHeapCutoff

/-! The ordinary allocation engine keeps a stock of unused identities.
    Adding names at the end cannot affect the constructor read or
    change a completed search. If a longer search differs, the shorter
    run exhausted its evaluator fuel. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open HostReserve.VC.Bound (grow extend effectMore threshold)
variable {extra : List Nat} {m : Nat}

def supply (extra : List Nat) (q : Node obs) : Node obs :=
  {q with data := grow q.data extra}

theorem reads :
    boundary p b c (grow s extra) = (boundary p b c s).map (supply extra) := by
  let q : Node obs := ⟨c,s,fun _ => none⟩
  have same : make p b (supply extra q) = make p b q := rfl
  change (make p b (supply extra q)).bind (fun _ => some (supply extra q)) =
    ((make p b q).bind (fun _ => some q)).map _
  rw [same]
  cases make p b q <;> rfl

theorem search (enough : n ≤ s.stock.length) (more : n ≤ m) :
    seek p f b o m c (grow s extra) = (seek p f b o n c s).map (supply extra) ∨
      (n < m ∧ n ≤ Raw.rank b c ∧ seek p f b o n c s = none ∧ ∃ site ticks,
        drive Raw.machine (engine obs o) p f b n c s = .rejected .limit site ticks) := by
  induction n generalizing m c s with
  | zero =>
    cases m with
    | zero => exact .inl rfl
    | succ => exact .inr ⟨Nat.zero_lt_succ _,Nat.zero_le _,rfl,_,_,rfl⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases time : c.ticks < b.steps
      · rw [seek,seek]
        unfold engine
        rw [effectMore (by omega)]
        have room : spent Raw.machine b c = false := by unfold spent; split <;> simp [time]
        cases act : effectAt Raw.machine (HostReserve.engine obs o) p f s c.live.stack with
        | error why =>
          left
          cases why <;> simp [guard,time,extend,reads]
        | ok d =>
          let e := Raw.step Raw.machine p b d.advice c
          have shape : (HostReserve.engine obs o).shape p f (grow d.data extra) =
              (HostReserve.engine obs o).shape p f d.data := rfl
          by_cases go : Go Raw.machine (HostReserve.engine obs o) p f b c s d
          · have typed := go.2.1
            have status := go.2.2.1
            have empty := go.2.2.2
            have cost := HostReserve.budget (Live.more go (.here _ _))
            have rank := Raw.decreases Raw.machine p b d.advice c (by rw [status]; rfl)
            simp only [extend,shape,typed,status,empty,guard,time,decide_true,ite_true,
              Option.isNone_none,Bool.and_self,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
            rcases ih (m := m) (c := e.state) (s := d.data) (by omega) (by omega) with same|bad
            · exact .inl same
            · obtain ⟨less,low,miss,i,ticks,cut⟩ := bad
              unfold e at low cut
              refine .inr ⟨by omega,by omega,miss,i,ticks,?_⟩
              simp only [drive,room,Bool.false_eq_true,ite_false,act,typed,ite_true,status,empty,cut]
              rfl
          · simp [Go,act] at go
            left
            simp [extend,guard,time,shape]
            split <;> first | rfl | grind
      · left
        simp [seek,time,guard]
        rfl

#print axioms reads
#print axioms search

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
