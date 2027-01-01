import WindowsWorkerNames

/-! Relate a cooperative spawn and its handle to the Windows list.
    The Boolean supplied to spawn records admissibility of the grant.
    A refusal can correspond to failure on either side of ID assignment. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Numbering
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} {s t : Links.State V} {xs : List (Change V)}
    {p : Network.Pool V} {request : Bool}

theorem appendStep {a : Change V} {u : Links.State V} (past : Links.Trace u xs s)
    (act : Links.Step s a t) : Links.Trace u (xs ++ [a]) t := by
  induction past with
  | nil => exact .cons act (.nil _)
  | cons h _ ih => exact .cons h (ih act)

def alloc (m : Names) (p : Network.Pool V) := Change.spawn (V := V) (m.key p.current.id)

/-- The task with the new ID is found even though the cooperative queue
    is sorted, while the Windows list puts the newest element first. -/
theorem lookup (ready : request = true ∧ (Network.liveOthers p).length + 1 < 4096)
    (fresh : ∀ w ∈ p.rest, w.status.id < p.next) :
    (Network.spawn p request).rest.find? (fun t => t.status.id == p.next) =
      some ⟨{id := p.next},()⟩ := by
  let w : Thread Unit V := ⟨{id := p.next},()⟩
  have queue : (Network.spawn p request).rest.Perm (w :: p.rest) := by
    simp only [Network.spawn,ready.1,ready.2,decide_true,Bool.and_self,ite_true]
    exact List.mergeSort_perm _ _
  cases hit : (Network.spawn p request).rest.find? (fun t => t.status.id == p.next) with
  | none =>
    have inside : w ∈ (Network.spawn p request).rest :=
      queue.mem_iff.mpr List.mem_cons_self
    have denied := List.find?_eq_none.mp hit w inside
    simp [w] at denied
  | some t =>
    have key : t.status.id = p.next := by simpa using List.find?_some hit
    have mem := queue.mem_iff.mp (List.mem_of_find?_eq_some hit)
    rcases List.mem_cons.mp mem with eq | older
    · exact congrArg some eq
    exact False.elim (Nat.ne_of_lt (fresh _ older) key)

theorem granted (past : Links.Trace Links.start xs s)
    (next : p.next = (decode xs).next) (room : s.last + 1 < 2^64)
    (ready : request = true ∧ (Network.liveOthers p).length + 1 < 4096) :
    let m := decode xs
    let a := alloc m p
    let t := Links.link s (m.key p.current.id)
    let r := Network.spawn p request
    Links.Trace Links.start (xs ++ [a]) t ∧
    r.next = (decode (xs ++ [a])).next ∧
    r.current.id = p.current.id ∧
    r.log = (p.current.id,.handle (some p.next)) :: p.log ∧
    (decode (xs ++ [a])).key = m.key ∧
    m.key p.next = s.last + 1 ∧
    Links.find (m.key p.next) t.rows = some {owner := some (m.key p.current.id)} := by
  have key : (decode xs).key p.next = s.last + 1 := by
    rw [next,nextId (aligned past)]
  refine ⟨appendStep past (.launch _ room),?_,?_,?_,?_,key,?_⟩
  · rw [(Network.started _ _).mpr ready, next]
    simp [decode,List.foldl_append,alloc,advance]
  · simp [Network.spawn,ready.1,ready.2,Network.answer,Network.save]
  · simp [Network.spawn,ready.1,ready.2,Network.answer,Network.save]
  · simp [decode,List.foldl_append,alloc,advance]
  · simp [Links.link,Links.find,key]

theorem refused (past : Links.Trace Links.start xs s)
    (next : p.next = (decode xs).next)
    (denied : ¬ (request = true ∧ (Network.liveOthers p).length + 1 < 4096)) :
    let r := Network.spawn p request
    r.log = (p.current.id,.handle none) :: p.log ∧ r.rest = p.rest ∧
    r.next = p.next ∧ Links.Trace Links.start (xs ++ [.fail]) s ∧
    decode (xs ++ [.fail]) = decode xs ∧
    (s.last + 1 < 2^64 →
      Links.Trace Links.start (xs ++ [.skip]) (Links.rollback s ((decode xs).key p.current.id)) ∧
      (decode (xs ++ [.skip])).next = r.next ∧
      (decode (xs ++ [.skip])).key r.next = s.last + 2) := by
  have no : Network.spawn p request = Network.answer p (.handle none) := by
    simp [Network.spawn,denied]
  simp only [no]
  refine ⟨rfl,rfl,rfl,appendStep past .fail,?_,fun room =>
    ⟨appendStep past (.rollback _ room),?_,?_⟩⟩
  · simp [decode,List.foldl_append,advance]
  · simpa [decode,List.foldl_append,advance,Network.answer] using next.symm
  · have k := nextId (aligned past)
    simp only [decode] at next k
    simp [Network.answer,decode,List.foldl_append,advance,next,k]

#print axioms appendStep
#print axioms lookup
#print axioms granted
#print axioms refused
end Makoto.S1.Cooperative.Lifecycle.Windows.Numbering
