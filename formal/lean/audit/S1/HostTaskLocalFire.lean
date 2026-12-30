import HostTaskLocalTable

/-! Replay an arbitrary other thread's firing. A join cannot reap
    the pending thread. A successful spawn uses a disjoint fresh id.
    All cell operations see exactly the same heap and lock response. -/
namespace Makoto.S1.Tasks.Local
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Q V F : Type} {i t j u : Nat} {v q w : Q} {r : Pool Q V}

variable [DecidableEq V] {m : Machine Q V F} {a : Action Q V F} {z : State Q V F}

theorem other (live : r.tasks.read i = some (.live t v)) (bound : i < r.tasks.next)
    (diff : j ≠ i) (fire : Fire m r j u a z) (q : Q) :
    ∃ y, Fire m (r.resume i t q) j u a y ∧ Lag i t v q z y := by
  cases fire with
  | next => exact ⟨_,.next,kept live bound diff _ _ q⟩
  | host ok => exact ⟨_,.host ok,kept live bound diff _ _ q⟩
  | fault => exact ⟨_,.fault,.same _⟩
  | exit main => exact ⟨_,.exit main,.same _⟩
  | finish worker => exact ⟨_,.finish worker,kept live bound diff _ _ q⟩
  | spawnNo => exact ⟨_,.spawnNo,kept live bound diff _ _ q⟩
  | spawnYes =>
    refine ⟨_,.spawnYes,?_⟩
    simp only [Pool.resume,show (r.tasks.put i (some (.live t q))).next = r.tasks.next from rfl]
    rw [exchange _ diff,push _ (show i < (r.tasks.put j _).next from bound)]
    refine .waiting ?_ (Nat.lt_succ_of_lt bound)
    simp [Table.push,Table.put,Nat.ne_of_lt bound,Ne.symm diff,live]
  | @join k tag back x done =>
    have ne : k ≠ i := by
      rintro rfl
      rw [live] at done
      cases done
    have read : (r.resume i t q).tasks.read k = some (.done tag x) := by
      simp [Pool.resume,Table.put,ne,done]
    refine ⟨_,.join read,?_⟩
    simp only [Pool.resume]
    rw [exchange _ diff,exchange _ ne]
    exact .waiting (by simp [Table.put,Ne.symm ne,Ne.symm diff,live]) bound
  | newCell => exact ⟨_,.newCell,kept live bound diff _ _ q⟩
  | intoInner found => exact ⟨_,.intoInner found,kept live bound diff _ _ q⟩
  | withLock found ran => exact ⟨_,.withLock found ran,kept live bound diff _ _ q⟩
  | lockFault found ran => exact ⟨_,.lockFault found ran,.same _⟩
  | atomic found => exact ⟨_,.atomic found,kept live bound diff _ _ q⟩

#print axioms other
end Makoto.S1.Tasks.Local
