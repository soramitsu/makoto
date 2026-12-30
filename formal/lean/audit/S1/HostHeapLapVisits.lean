import HostHeapLapTurn

/-! Iterate only through actual true guard outcomes. The last frame
    either resumed the outer continuation on a false guard, or still
    has a checked top after the full number of visits. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u : Static.St} {k m v : Spine Window}
    {s t r : Memory obs} {tick at' done n d : Nat} {l : Raw.Loop} {a : Plan}

theorem visits (ok : Checked j.p j.f l a) (closed : Static.Sub j.p j.f a.back a.start)
    (ready : Ready j a.start s) (time : tick + (n+1) * a.ticks ≤ j.b.steps)
    (depth : j.saved.length + 1 + a.depth ≤ j.b.depth)
    (room : (n+1) * a.draws ≤ s.stock.length) (first : Bool) (k : Spine Window) :
    ∃ (t : Memory obs) (ticks moves : Nat) (again : Bool),
      (again = true → n+1 ≤ ticks) ∧ ticks ≤ (n+1) * a.ticks ∧
      moves ≤ (n+1) * a.moves ∧ t.next ≤ s.next + (n+1) * a.draws ∧
      s.stock.length ≤ t.stock.length + (n+1) * a.draws ∧
      Ready j (status a again) t ∧
      j.path moves tick (.loop l .top first::k) s (tick+ticks) (resume l k again) t := by
  induction n generalizing tick s first with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at time room ⊢
    obtain ⟨last,c,m,q,pos,tc,_,fm,cur,used,frame,ran⟩ := turn ok closed ready time depth room first k
    exact ⟨last,c,m,q,fun _ => pos,tc,fm,cur,used,frame,ran⟩
  | succ n ih =>
    rw [Nat.succ_mul] at time room
    obtain ⟨mid,c,m,q,pos,tc,_,fm,cur,used,frame,ran⟩ := turn ok closed ready
      (tick := tick) (by omega) depth (by omega) first k
    cases q with
    | false =>
      refine ⟨mid,c,m,false,by simp,?_,?_,?_,?_,frame,ran⟩ <;> rw [Nat.succ_mul] <;> omega
    | true =>
      obtain ⟨last,d,r,next,h,td,fr,cur',used',final,trail⟩ :=
        ih (s := mid) (tick := tick+c) frame (by omega) (by omega) false
      refine ⟨last,c+d,m+r,next,fun again => by have := h again; omega,?_,?_,?_,?_,final,?_⟩
      · rw [Nat.succ_mul];omega
      · rw [Nat.succ_mul];omega
      · rw [Nat.succ_mul];omega
      · rw [Nat.succ_mul];omega
      rw [← Nat.add_assoc]
      exact join ran trail

theorem owners (run : j.path n tick k s at' m t) (ok : Ready j st s)
    (unique : (Calls.engine.books s.host.calls ++ s.stock).Nodup) :
    s.next ≤ t.next ∧ (Calls.engine.books t.host.calls).Nodup ∧
    ∃ issued, s.stock = issued ++ t.stock ∧
      BoxOracle.grants j.oracle t.next = BoxOracle.grants j.oracle s.next + issued.length ∧
      (Calls.engine.books t.host.calls).Perm (Calls.engine.books s.host.calls ++ issued) :=
  Across.owners run ok.frame.shape unique

#print axioms visits
#print axioms owners
end Makoto.S1.HostReserve.StaticBox.Lap
