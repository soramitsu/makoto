import HostCellEntrySingle

/-! The generated conditions quantify over one allocation bit and one
    host choice at a time. Conversely, any failed local condition
    corresponds to failure on a reachable choice of the two streams. -/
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

open HostReserve.VC (splitResult)

theorem equivalent (prev : Heap.Oracle) :
    generate p f obs b allow Q J n c st ↔ all p f obs b allow Q J n prev c st := by
  induction n generalizing c st prev with
  | zero =>
    obtain ⟨tape⟩ := Machine.possible obs
    exact ⟨fun h _ _ _ => ⟨rfl,h⟩,fun h => (h prev (fun _ _ => rfl) tape).2⟩
  | succ n ih =>
    rw [generate]
    dsimp only
    cases spentAt : spent Raw.machine b c with
    | true =>
      obtain ⟨tape⟩ := Machine.possible obs
      have stopped (o : Heap.Oracle) (t : Machine.Tape obs) :
          fixed p f b allow Q J (n+1) o t c st ↔ allow = true := by
        simp [fixed,eval,spentAt,accept,HostReserve.VC.accept]
      exact ⟨fun h o _ rs => (stopped o rs).mpr h,
        fun h => (stopped prev tape).mp (h prev (fun _ _ => rfl) tape)⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      let step := operation (obs := obs) Raw.machine p f st c.live.stack
      have head : HostReserve.VC.Local st step := HostReserve.VC.localStep st c.live.stack
      have rest (o : Heap.Oracle) : generate p f obs b allow Q J n = all p f obs b allow Q J n o :=
        funext fun z => funext fun v => propext (ih (c := z) (st := v) o)
      constructor
      · intro valid o _ rs
        obtain ⟨suffix,ran⟩ := splitResult step o rs
        apply (single spentAt ran).mpr
        specialize valid (o st.next) (rs 0)
        rw [(head o rs).1,rest o] at valid
        exact combine.mpr valid o (fun _ _ => rfl) suffix
      · intro valid bit x
        let fresh : Heap.Oracle := fun i => if i = st.next then bit else prev i
        rw [rest fresh]
        apply combine.mp
        intro o keep t
        have forward : st.next ≤ nextAt st (select step bit x) :=
          HostReserve.VC.advances (o := fun _ => bit) (rs := fun _ => x)
        have earlier : agree prev o st.next := by
          intro i lt
          exact (keep i (Nat.lt_of_lt_of_le lt forward)).trans (if_neg (Nat.ne_of_lt lt))
        obtain ⟨rs,ran⟩ := (head (fun _ => bit) (fun _ => x)).2 o t
          (fun lt => (keep st.next lt).trans (if_pos rfl))
        exact (single spentAt ran).mp (valid o earlier rs)

theorem every :
    generate p f obs b allow Q J n c st ↔
      ∀ o, ∀ rs : Machine.Tape obs, fixed p f b allow Q J n o rs c st :=
  ⟨fun h o => (equivalent o).mp h o (fun _ _ => rfl),
    fun h => (equivalent (fun _ => false)).mpr fun o _ => h o⟩

#print axioms equivalent
#print axioms every

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
