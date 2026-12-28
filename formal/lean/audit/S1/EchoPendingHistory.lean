import EchoPendingStep

/-! Induction on unrestricted running prefixes of the task semantics.
    The proof constructs the event history and pending list. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {Q F : Type} {m : Tasks.Machine Q V F} {r u v : Pool Q V}
  {roles : Role Q} {j cell i tag n : Nat} {q : Q} {f : Site → Stmt}
  {w : Pending} {xs : List Site} {a : Site}

theorem fullVisit {mu : Handle} {k : K Q} (machine : m.wrap cell = AtomicWords.add)
    (pos : 0 < j) (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩)
    (history : Account m r j cell f n w xs u) (valid : Tracked roles u.tasks w)
    (live : u.tasks.read i = some (.live tag q)) (who : actor a i)
    (due : roles.due q = increments a)
    (call : request (refs a mu (counter j cell)) cell (f a) k = some (m.dispatch q))
    (resume : ∀ x, roles.legal i (k (dst a) (word x)) ∧ roles.due (k (dst a) (word x)) = false)
    (step : Fire m u i tag (m.dispatch q) (.running v)) :
    ∃ left, Account m r j cell f n left (a::xs) v ∧ Tracked roles v.tasks left := by
  have found := (measured machine pos read zero (balance history).1).2
  have fired := (issued (k := k) machine found (identified (read a) mu cell pos)).mp
    ⟨_,call,step⟩
  cases fired
  obtain ⟨legal,free⟩ := resume (total xs)
  have owing := (valid.ready live).2.2
  rw [due] at owing
  by_cases poll : a = .poll
  · subst a
    refine ⟨w,.complete _ mu k history live call step ?_,valid.keep live legal (free.trans due.symm)⟩
    simp [actor] at who
    simp [consume,who]
  have inc : increments a = true := by cases a <;> first | rfl | contradiction
  have debt := owing.mpr inc
  refine ⟨w.erase (owner i),.complete _ mu k history live call step ?_,
    valid.resume live legal ?_ (List.Nodup.erase _ valid.unique)
      (fun _ ne => List.mem_erase_of_ne ne)⟩
  · cases a <;> try contradiction
    all_goals simp [actor] at who <;> simp [owner,who] at debt <;> simp [consume,owner,who,debt]
  · simp [free,valid.unique.not_mem_erase]

def History (m : Tasks.Machine Q V F) (roles : Role Q) (r : Pool Q V)
    (j cell : Nat) (f : Site → Stmt) (u : Pool Q V) :=
  j < u.cells.next ∧ ∃ n w xs, Account m r j cell f n w xs u ∧ Tracked roles u.tasks w

theorem advance (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩)
    (rules : Follows m roles j cell f) (prior : History m roles r j cell f u)
    (live : u.tasks.read i = some (.live tag q))
    (step : Fire m u i tag (m.dispatch q) (.running v)) :
    History m roles r j cell f v := by
  obtain ⟨allocated,n,w,xs,run,valid⟩ := prior
  refine ⟨beyond allocated step,?_⟩
  cases rules i q (valid.ready live).2.1 with
  | other ok =>
    obtain ⟨diff,plain⟩ := independent allocated ok
    exact ⟨n,w,xs,.other run live diff plain step,keepRights valid live ok step⟩
  | launch eq issued clear yes no debt =>
    subst i
    refine ⟨n+1,_,xs,.launch run live issued step,?_⟩
    rw [issued] at step
    exact spawnRights valid live clear yes no debt step
  | visit a mu k who due call resume =>
    obtain ⟨left,acc,ok⟩ := fullVisit machine pos read zero run valid live who due call resume step
    exact ⟨n,left,a::xs,acc,ok⟩

theorem reconstruct (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩) (allocated : j < r.cells.next)
    (rules : Follows m roles j cell f) (start : Tracked roles r.tasks [])
    (run : Reachable m (.running r) (.running u)) : History m roles r j cell f u := by
  generalize eq : State.running u = out at run
  induction run generalizing u with
  | refl => cases eq; exact ⟨allocated,0,[],[],.start,start⟩
  | step _ move ih =>
    cases eq
    cases move with
    | schedule live step => exact advance machine pos read zero rules (ih rfl) live step

theorem observed (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩) (allocated : j < r.cells.next)
    (rules : Follows m roles j cell f) (start : Tracked roles r.tasks [])
    (run : Reachable m (.running r) (.running u)) :
    ∃ n w xs, Account m r j cell f n w xs u ∧ Tracked roles u.tasks w ∧
      w.length + count xs = n ∧ u.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ ∧
      (count xs = n ↔ settled roles u.tasks) := by
  obtain ⟨_,n,w,xs,acc,valid⟩ := reconstruct machine pos read zero allocated rules start run
  obtain ⟨trace,eq⟩ := balance acc
  refine ⟨n,w,xs,acc,valid,eq,(measured machine pos read zero trace).2,?_⟩
  rw [← valid.empty,← List.length_eq_zero_iff]
  omega

#print axioms reconstruct
#print axioms observed
end Makoto.S1.EchoCounter
