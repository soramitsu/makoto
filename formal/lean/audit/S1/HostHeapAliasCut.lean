import HostHeapAliasPackage

/-! Recover each reached cursor and the corresponding data in the
    successful history. This projection follows the evaluator's choice
    and consumes one history element per step. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {b : Budget} {s t : State} {fuel fid tick : Nat} {k : Spine Window}
    {advice : Advice} {mark : Mark} {op : StmtKind} {stmt : Stmt}
    {w y : Window} {d : Config Window} {out : Answer Window State Full.Value}

theorem peel (found : machine.fetch w = some (stmt,y))
    (reply : perform a o p f s stmt.kind = .ok {data := t,advice := advice})
    (jump : tick < b.steps →
      step machine p b advice (point fid w k tick) = ⟨mark,.running,d⟩)
    (ran : drive machine (engine a o) p f b fuel (point fid w k tick) s = .success out) :
    ∃ m later, drive machine (engine a o) p f b m d t = .success later ∧
      out.history = t::later.history := by
  have observed : effectAt machine (engine a o) p f s (point fid w k tick).live.stack =
      .ok {data := t,advice := advice} := by
    change effectAt machine (engine a o) p f s (.block w::_) = _
    rw [effectAt,found]
    exact reply
  cases fuel with
  | zero => contradiction
  | succ m =>
    rw [drive] at ran
    split at ran
    · contradiction
    rename_i free
    have enough : tick < b.steps := by
      simpa [spent,point,found] using free
    simp only [observed,jump enough] at ran
    split at ran
    · cases next : drive machine (engine a o) p f b m d t with
      | rejected why site ticks =>
        rw [next] at ran
        contradiction
      | success later =>
        rw [next] at ran
        cases ran
        exact ⟨m,later,next,rfl⟩
    · contradiction

theorem peelNext (found : machine.fetch w = some (stmt,y))
    (effectOk : effect p f a o s stmt.kind = some t)
    (plain : plan p {} stmt = .next)
    (noBranch : ∀ arms v, stmt.kind ≠ .Switch v arms) (noReturn : ∀ v, stmt.kind ≠ .Return v)
    (ran : drive machine (engine a o) p f b fuel (point fid w k tick) s = .success out) :
    ∃ m later, drive machine (engine a o) p f b m (point fid y k (tick+1)) t = .success later ∧
      out.history = t::later.history := by
  refine peel (mark := .next) (advice := {}) found ?_ ?_ ran
  · obtain ⟨op,site,sp⟩ := stmt
    simp only at effectOk noBranch noReturn ⊢
    cases op <;> first
      | exact (noBranch _ _ rfl).elim
      | exact (noReturn _ rfl).elim
      | simp only [perform,Shared.perform,effectOk]
  · intro time
    rw [Static.fetched' (k := k) (c := point fid w k tick) (b := b) rfl found time rfl,plain]
    rfl

#print axioms peel
#print axioms peelNext
end Makoto.S1.HostReserve.Shared.Alias
