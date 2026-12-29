import HostHeapAcrossCheck

/-! An arm consumes one step for the test, and no step when leaving the
    completed block. The driver needs fuel for both. Bound the number of
    transitions independently and carry the actual allocation cursor. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {root : Func} {b : Raw.Budget} {o : Oracle}
  {s t u : Memory obs} {c d e : Config Window} {n m : Nat}

theorem join (r : path p root b o n c s d t) (tail : path p root b o m d t e u) :
    path p root b o (n+m) c s e u := by
  induction r with
  | here => rw [Nat.zero_add]; exact tail
  | more go _ ih => rw [Nat.succ_add]; exact .more go (ih tail)

theorem finish {ans : Answer Window (Memory obs) Full.Value}
    (r : path p root b o n c s d t)
    (tail : drive machine (HostReserve.engine obs o) p root b m d t = .success ans) :
    ∃ hist choices, hist.length = n ∧
      drive machine (HostReserve.engine obs o) p root b (n+m) c s =
        .success {ans with history := hist ++ ans.history,choices := choices ++ ans.choices} := by
  induction r with
  | here => exact ⟨[],[],rfl,by rw [Nat.zero_add,tail];rfl⟩
  | @more n c z s t reply go _ ih =>
    obtain ⟨hist,choices,len,after⟩ := ih tail
    obtain ⟨effect,valid,running,none⟩ := go
    obtain ⟨data,advice,result⟩ := reply
    change result = _ at none
    subst result
    refine ⟨data::hist,advice::choices,by simp [len],?_⟩
    rw [Nat.succ_add,drive]
    simp only [unspent (.inl running),effect,valid,if_true,running,Bool.false_eq_true,if_false]
    rw [after]
    rfl

def Runs (p : Schema.Program) (f : Func) (st : Static.St) (code : Block) (u : Static.St) (a : Cost) :=
  ∀ {obs : Obs} {s : Memory obs} {b : Raw.Budget} {fid : Nat} {x : Window} {k : Spine Window}
    {saved : List (Raw.Frame Window)} {tick : Nat} {rest : Block},
    Calls.declared p f = true → Calls.Stands p f s.host.calls.live →
    StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls →
    Calls.Synced b (point fid x k saved tick) s.host.calls →
    machine.rest x = code ++ rest →
    tick + a.ticks ≤ b.steps → saved.length+1+a.extra ≤ b.depth →
    a.draws ≤ s.stock.length → ∀ (o : Oracle) (root : Func),
    ∃ y stock out ticks draws moves, machine.rest y = rest ∧
      ticks ≤ a.ticks ∧ draws ≤ a.draws ∧ moves ≤ 2*ticks ∧
      s.stock.length ≤ stock.length + draws ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) ∧
      path p root b o moves (point fid x k saved tick) s
        (point fid y k saved (tick+ticks)) (put s draws stock out)

variable {f : Func} {st mid z : Static.St} {xs ys : Block} {a h : Cost}

theorem straight (run : Across.Runs p f st xs mid a) : Runs p f st xs mid a := by
  intro obs s b fid x k saved tick rest decl standing live sync pos time depth stock o root
  obtain ⟨y,ids,t,place,used,fixed,typed,one⟩ :=
    run decl standing live sync pos time depth stock o root
  exact ⟨y,ids,t,a.ticks,a.draws,a.ticks,place,by omega,by omega,by omega,
    used,fixed,typed,one.live⟩

theorem thenDo (first : Runs p f st xs mid a) (second : Runs p f mid ys z h) :
    Runs p f st (xs ++ ys) z (a.thenDo h) := by
  intro obs s budget fid x k saved tick rest decl standing live sync pos time depth stock o root
  simp only [Cost.thenDo] at time depth stock ⊢
  rw [List.append_assoc] at pos
  obtain ⟨y,ids,t,c,d,n,place,tc,dc,mc,used,fixed,typed,one⟩ :=
    first decl standing live sync pos (by omega) (by omega) (by omega) o root
  let state := put s d ids t
  have active : Calls.Stands p f state.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  have aligned : Calls.Synced budget (point fid y k saved (tick+c)) state.host.calls :=
    ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
  obtain ⟨endPc,names,out,r,v,m,last,tr,dr,mr,enough,more,frame,two⟩ :=
    second decl active typed aligned place (by omega) (by omega)
      (by change h.draws ≤ ids.length; omega) o root
  change ids.length ≤ names.length + v at enough
  refine ⟨endPc,names,out,c+r,d+v,n+m,last,by omega,by omega,by omega,by omega,fun j q atJ slice =>
    (fixed j q atJ slice).trans (more j q atJ slice),frame,?_⟩
  simpa only [state,put,commit,Machine.put,Nat.add_assoc] using join one two

#print axioms join
#print axioms finish
#print axioms straight
#print axioms thenDo

end Makoto.S1.HostReserve.StaticBox.Fork
