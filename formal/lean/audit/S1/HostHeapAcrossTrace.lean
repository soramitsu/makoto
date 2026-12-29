import HostHeapSeriesRun

/-! Allocation at every cut of a mixed run. Distinguish the fresh supply
    from the names held by the active and suspended activations. -/
namespace Makoto.S1.HostReserve.StaticBox.Across
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {root : Func} {b : Raw.Budget} {o : Oracle}
  {s t u : Memory obs} {c d e : Config Window} {n m : Nat}

abbrev path (p : Schema.Program) (root : Func) (b : Raw.Budget) (o : Oracle)
    (n : Nat) (c : Config Window) (s : Memory obs) (d : Config Window) (t : Memory obs) :=
  Live machine (HostReserve.engine obs o) p root b n c s d t

theorem flow (ran : path p root b o n c s d t) : BoxOracle.Flow o (box s) (box t) := by
  induction ran with
  | here => exact BoxOracle.Flow.refl ..
  | more go _ ih => exact (HostReserve.effectFlow go.1).trans ih

/-- Includes arbitrary active and suspended frames. Applies before an
    eventual fault as well as on paths which return normally. -/
theorem owners (ran : path p root b o n c s d t)
    (shape : Calls.shape p s.host.calls = true)
    (unique : (Calls.engine.books s.host.calls ++ s.stock).Nodup) :
    s.next ≤ t.next ∧ (Calls.engine.books t.host.calls).Nodup ∧
    ∃ issued, s.stock = issued ++ t.stock ∧
      BoxOracle.grants o t.next = BoxOracle.grants o s.next + issued.length ∧
      (Calls.engine.books t.host.calls).Perm (Calls.engine.books s.host.calls ++ issued) := by
  obtain ⟨le,issued,stock,count⟩ := flow ran
  have start : ((HostReserve.engine obs o).books s).Nodup := by rw [HostReserve.books]; exact unique
  obtain ⟨⟨_,perm,distinct,_⟩,_⟩ := preserved (HostReserve.lawful obs o) ran shape start
  change s.stock = issued ++ t.stock at stock
  rw [HostReserve.books,HostReserve.books,stock,← List.append_assoc] at perm
  rw [HostReserve.books] at distinct
  refine ⟨le,(List.nodup_append.mp distinct).1,issued,stock,count,?_⟩
  apply List.perm_iff_count.mpr
  intro i
  have eq := List.perm_iff_count.mp perm i
  rw [List.count_append,List.count_append (l₁ := Calls.engine.books s.host.calls ++ issued)] at eq
  exact Nat.add_right_cancel eq

def Draw (o : Oracle) (c : Config Window) (s t : Memory obs) : Prop :=
  ∃ x k l i arg site loc next,
    c.live.stack = .block x :: k ∧ machine.fetch x = some (⟨call l i arg,site,loc⟩,next) ∧
    t.host.calls.saved = s.host.calls.saved ∧
    BoxOracle.Response o (box s) l arg (box t)

inductive Trace (p : Schema.Program) (root : Func) (b : Raw.Budget) (o : Oracle) :
    Nat → Config Window → Memory obs → Config Window → Memory obs → Prop where
  | done (c s : _) : Trace p root b o 0 c s c s
  | more {c s t n d u : _}
      (go : Go machine (HostReserve.engine obs o) p root b c s {data := t})
      (draw : t.next = s.next ∨ Draw o c s t)
      (later : Trace p root b o n (Raw.step machine p b {} c).state t d u) :
      Trace p root b o (n+1) c s d u

theorem Trace.live (r : Trace p root b o n c s d t) : path p root b o n c s d t := by
  induction r with
  | done => exact .here ..
  | more go _ _ ih => exact .more go ih

theorem Trace.append (r : Trace p root b o n c s d t) (tail : Trace p root b o m d t e u) :
    Trace p root b o (n+m) c s e u := by
  induction r with
  | done => rw [Nat.zero_add]; exact tail
  | more go draw _ ih => rw [Nat.succ_add]; exact .more go draw (ih tail)

theorem single {x next : Window} {k : Spine Window} {stmt : Stmt} {mark : Mark}
    (top : c.live.stack = .block x :: k) (found : machine.fetch x = some (stmt,next))
    (ran : HostReserve.perform o p s stmt.kind = .ok {data := t})
    (valid : Calls.shape p t.host.calls = true)
    (move : Raw.step machine p b {} c = ⟨mark,.running,d⟩)
    (draw : t.next = s.next ∨ Draw o c s t) :
    Trace p root b o 1 c s d t := by
  refine .more ⟨?_,valid,by rw [move],rfl⟩ draw ?_
  · rw [top,effectAt,found]
    exact ran
  · rw [move]; exact .done ..

/-- Every intermediate oracle index comes from a real fetched call
    and has the exact success or retirement response. -/
theorem Trace.atIndex (r : Trace p root b o n c s d t) {idx : Nat}
    (lo : s.next ≤ idx) (hi : idx < t.next) :
    ∃ j e u v, j < n ∧ path p root b o j c s e u ∧ u.next = idx ∧
      Go machine (HostReserve.engine obs o) p root b e u {data := v} ∧ Draw o e u v := by
  induction r with
  | done => omega
  | @more c s m n d t go draw _ ih =>
    by_cases pos : m.next ≤ idx
    · obtain ⟨j,e,u,v,time,before,number,go',checked⟩ := ih pos hi
      exact ⟨j+1,e,u,v,by omega,.more go before,number,go',checked⟩
    · rcases draw with same|hit
      · omega
      have step : m.next = s.next+1 := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,response⟩ := hit
        exact response.1
      exact ⟨0,c,s,m,by omega,.here ..,by omega,go,hit⟩

theorem Trace.extend {ans : Answer Window (Memory obs) Full.Value}
    (r : Trace p root b o n c s d t)
    (tail : drive machine (HostReserve.engine obs o) p root b m d t = .success ans) :
    ∃ hist choices, hist.length = n ∧
      drive machine (HostReserve.engine obs o) p root b (n+m) c s =
        .success {ans with history := hist ++ ans.history,choices := choices ++ ans.choices} := by
  induction r with
  | done => exact ⟨[],[],rfl,by rw [Nat.zero_add,tail];rfl⟩
  | @more c s t n d u go _ _ ih =>
    obtain ⟨hist,choices,len,after⟩ := ih tail
    obtain ⟨effect,valid,running,_⟩ := go
    refine ⟨t::hist,{}::choices,by simp [len],?_⟩
    rw [Nat.succ_add,drive]
    simp only [unspent (.inl running),effect,valid,if_true,running,Bool.false_eq_true,if_false]
    rw [after]
    rfl

private theorem extendPath (before : path p root b o n c s d t)
    (go : Go machine (HostReserve.engine obs o) p root b d t {data := u}) :
    path p root b o (n+1) c s (Raw.step machine p b {} d).state u := by
  induction before with
  | here => exact .more go (.here ..)
  | more start _ ih => exact .more start (ih go)

/-- Refusal consumes one answer, retains the entire fresh stock and the
    waiting stack, and retires precisely the owners of the moved operand.
    All issued names remain accounted for at this cut. -/
theorem Trace.refused (r : Trace p root b o n c s d t)
    (shape : Calls.shape p s.host.calls = true)
    (unique : (Calls.engine.books s.host.calls ++ s.stock).Nodup)
    {idx : Nat} (lo : s.next ≤ idx) (hi : idx < t.next) (denied : o idx = false) :
    ∃ j e u v x k l i arg site loc next value store issued,
      j < n ∧ path p root b o j c s e u ∧ u.next = idx ∧
      e.live.stack = .block x :: k ∧ machine.fetch x = some (⟨call l i arg,site,loc⟩,next) ∧
      readOperand u.host.calls.live.store arg = some (value,store) ∧
      Go machine (HostReserve.engine obs o) p root b e u {data := v} ∧
      v.next = idx+1 ∧ v.stock = u.stock ∧ v.host.calls.saved = u.host.calls.saved ∧
      v.host.calls.live.store.locals[l]? = some (.node .none []) ∧
      v.host.calls.live.store.retired = value.owners ++ u.host.calls.live.store.retired ∧
      (Calls.engine.books v.host.calls).Nodup ∧ s.stock = issued ++ v.stock ∧
      (Calls.engine.books v.host.calls).Perm (Calls.engine.books s.host.calls ++ issued) := by
  obtain ⟨j,e,u,v,time,before,number,go,x,k,l,i,arg,site,loc,next,top,found,saved,
    step,value,store,read,result⟩ := r.atIndex lo hi
  change v.next = u.next+1 at step
  have off : o (box u).next = false := by change o u.next = false; rw [number,denied]
  rw [if_neg (by simp [off])] at result
  obtain ⟨_,distinct,issued,supply,_,account⟩ := owners (extendPath before go) shape unique
  exact ⟨j,e,u,v,x,k,l,i,arg,site,loc,next,value,store,issued,time,before,number,top,found,
    read,go,by omega,result.1,saved,result.2.1,result.2.2,distinct,supply,account⟩

#print axioms Trace.refused
#print axioms owners
#print axioms Trace.atIndex

end Makoto.S1.HostReserve.StaticBox.Across
