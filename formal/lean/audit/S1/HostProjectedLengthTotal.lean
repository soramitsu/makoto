import HostProjectedLengthTracker

/-! A decreasing control price and successful local checks suffice
    for every actual allocation decision. This induction is independent
    of the particular range facts used to discharge each subscript. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

namespace Tracker
variable {α : Type} (T : Tracker α) {facts : α}

theorem totalRun {fuel : Nat} (table : CallsFlow.Family p ids)
    (ready : CallsFlow.Ready p ids root a c m)
    (stock : fuel ≤ m.stock.length)
    (ok : price p n c hint = some r) (checked : T.scan p n c hint facts = true)
    (valid : T.valid m.host.calls.live.store facts)
    (space : Room a.budget fuel c r) (held : Holds m.host.calls.live.store hint) :
    ∃ ans, drive machine (engine obs a.oracle) p root a.budget fuel c m = .success ans ∧
      ans.history.length ≤ r ∧ Static.Has p false root.ret ans.value := by
  induction n generalizing c m r hint facts fuel with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨pos,possible⟩ := positive ok
    have paid := space.paid pos
    have work := space.work
    have height := space.stack
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases CallsFlow.progress table ready paid (by omega) with
      | depth limit _ _ => omega
      | fault bad _ =>
        simp only [scan,Bool.and_eq_true] at checked
        exact False.elim (T.safe ready valid checked.1.1 bad)
      | @go d step nextReady =>
        have used := budget (Live.more step (.here _ _))
        obtain ⟨after,k,less,child,room⟩ := down ok space held step
        obtain ⟨_,b,selected,matchStep⟩ := events held step.1 possible
        have align : Raw.step machine p a.budget d.advice c = next p c b :=
          (Controls.fits (by have := space.time; omega) (by omega)).trans matchStep
        have run : (next p c b).status = .running := by rw [← align]; exact step.2.2.1
        have pass := T.successor checked selected run
        rw [← align] at pass
        obtain ⟨ans,tail,bound,typed⟩ := ih (fuel := fuel) nextReady (by omega) child pass
          (T.keep (oracle := a.oracle) valid step.1) room after
        refine ⟨{ans with choices := d.advice :: ans.choices,history := d.data :: ans.history},?_,?_,typed⟩
        · rw [drive]
          simp only [paid,Bool.false_eq_true,if_false,step.1,step.2.1,if_true,
            step.2.2.1,step.2.2.2,tail,Full.Outcome.before]
        change ans.history.length+1 ≤ r
        omega
      | @done z v event shape returned final typed =>
        have well : (engine obs a.oracle).shape p root z = true := shape
        have good : (engine obs a.oracle).finish p root z v = true := final
        refine ⟨⟨(Raw.step machine p a.budget {} c).state,z,v,[{}],[z]⟩,?_,pos,typed⟩
        rw [drive]
        simp only [paid,Bool.false_eq_true,if_false,event,well,if_true,returned,good]

#print axioms totalRun
end Tracker
end Makoto.S1.HostReserve.Projected.Lengths
