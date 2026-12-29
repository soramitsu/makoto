import HostTaskEchoSpent

/-! Replay only successful ordinary worker instructions. A clock
    cut requires a checked host frame and a spent live cursor. The
    scanner's own fuel cannot create a resource diagnosis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}
open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept.Continuous (eng aligned)
open Mutex.Accept.WorkerTurn (Mem)
variable {mem out : Mem} {fuel site tick : Nat}

open Mutex.Accept.Continuous (run traced)

def scanLimit (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Nat → Raw.Config Window → Mem → Option (Raw.Config Window × Mem)
  | 0,_,_ => none
  | fuel+1,c,m =>
    if spent Raw.machine b c then Mutex.Accept.Continuous.run p f b 0 c m
    else do
      let (t,u) ← Mutex.Accept.Continuous.run p f b 1 c m
      scanLimit p f b fuel t u

inductive ToLimit (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Raw.Config Window → Mem → Nat → Raw.Config Window → Mem → Prop where
  | here {s : Raw.Config Window} {u : Mem} (spentHere : spent Raw.machine b s = true)
      (frame : Mutex.Accept.Continuous.run p f b 0 s u = some (s,u)) : ToLimit p f b s u 0 s u
  | more {s c z : Raw.Config Window} {u v t : Mem} {n : Nat} (move : Mutex.Accept.Continuous.run p f b 1 s u = some (c,v))
      (tail : ToLimit p f b c v n z t) : ToLimit p f b s u (n+1) z t

theorem ToLimit.live (path : ToLimit p f b s mem n z out) :
    Live Raw.machine eng p f b n s mem z out ∧ spent Raw.machine b z = true := by
  induction path with
  | here hit _ => exact ⟨.here ..,hit⟩
  | more move _ ih =>
    cases (Mutex.Accept.Continuous.traced move).live with
    | more go rest =>
      cases rest
      exact ⟨.more go ih.1,ih.2⟩

theorem ToLimit.detect (ok : scanLimit p f b fuel s mem = some (z,out)) :
    ∃ n, ToLimit p f b s mem n z out := by
  induction fuel generalizing s mem with
  | zero => contradiction
  | succ fuel ih =>
    rw [scanLimit] at ok
    split at ok
    next hit =>
      have same := ok
      rw [Mutex.Accept.Continuous.run] at same
      split at same <;> try contradiction
      cases same
      exact ⟨0,.here hit ok⟩
    next no =>
      obtain ⟨⟨c,v⟩,move,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n,tail⟩ := ih rest
      exact ⟨n+1,.more move tail⟩

theorem ToLimit.recheck (path : ToLimit p f b s mem n z out) (room : Raw.rank b s < fuel) :
    scanLimit p f b fuel s mem = some (z,out) := by
  induction path generalizing fuel with
  | here hit valid =>
    cases fuel with
    | zero => omega
    | succ => rw [scanLimit,if_pos hit];exact valid
  | more move _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases (Mutex.Accept.Continuous.traced move).live with
      | more go rest =>
        cases rest
        have within := Raw.Full.unspent (.inl go.2.2.1)
        have lower := Raw.decreases Raw.machine p b _ _ (by rw [go.2.2.1];rfl)
        rw [scanLimit,if_neg (Bool.eq_false_iff.mp within)]
        simp only [move,Option.bind_eq_bind,Option.bind_some]
        exact ih (by omega)

theorem ToLimit.reject (path : ToLimit p f b s mem n z out) (room : n < fuel) :
    drive Raw.machine eng p f b fuel s mem =
      .rejected .limit (place Raw.machine z.live.stack) (z.ticks+1) := by
  induction path generalizing fuel with
  | here hit valid =>
    cases fuel with
    | zero => omega
    | succ => rw [drive,if_pos hit];rfl
  | more move _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases (Mutex.Accept.Continuous.traced move).live with
      | more go rest =>
        cases rest
        have within := Raw.Full.unspent (.inl go.2.2.1)
        rw [drive,if_neg (Bool.eq_false_iff.mp within),go.1]
        simp only [go.2.1,go.2.2.1,go.2.2.2,ite_true,ih (fuel := fuel) (by omega)]
        rfl

#print axioms ToLimit.live
#print axioms ToLimit.detect
#print axioms ToLimit.recheck
#print axioms ToLimit.reject
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
