import WindowsWorkerLaunch
import WindowsWorkerJoin

/-! Match the spawn receipt to the next join request without assuming
    a choice of names or a reserved slot. The worker has not executed
    yet. The announcement and reservation may follow earlier failures. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Numbering
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {V : Type} {s : Links.State V} {xs : List (Change V)}
    {p : Network.Pool V} {request : Bool}

def pair (xs : List (Change V)) (p : Network.Pool V) : List (Change V) :=
  let m := decode xs
  (xs ++ [alloc m p]) ++ [.update (m.key p.next) (.reserve (m.key p.current.id)) .keep]

theorem paired (past : Links.Trace Links.start xs s)
    (next : p.next = (decode xs).next) (owner : p.current.id < p.next)
    (fresh : ∀ w ∈ p.rest, w.status.id < p.next)
    (room : s.last + 1 < 2^64)
    (ready : request = true ∧ (Network.liveOthers p).length + 1 < 4096) :
    let r := Network.spawn p request
    let m := decode (pair xs p)
    r.log = (p.current.id,.handle (some p.next)) :: p.log ∧
    Network.joinOrDetach r p.next true =
      {r with current := {r.current with wait := .join p.next}} ∧
    m.key = (decode xs).key ∧ m.next = r.next ∧ m.key p.next = s.last + 1 ∧
    ∃ t, Links.Trace Links.start (pair xs p) t ∧
      Links.find (m.key p.next) t.rows = held (m.key p.current.id) none := by
  obtain ⟨trace,count,current,reply,names,key,row⟩ := granted past next room ready
  have child : 1 < (decode xs).key p.next := by
    rw [key]
    exact Nat.lt_succ_of_le (Links.reachable past).1.1
  have other := Nat.ne_of_gt ((aligned past).order _ _ owner)
  obtain ⟨blocked,t,reserve,_,slot⟩ := Join.blocked (decode xs).key
    (lookup ready fresh) rfl (Links.reachable trace).1 child
    (by rw [current]; exact other) (by rw [current]; exact row)
  rw [current] at reserve slot
  have same : decode (pair xs p) = decode (xs ++ [alloc (decode xs) p]) := by
    rw [pair,decode,List.foldl_append]
    rfl
  refine ⟨reply,blocked,?_,?_,?_,t,appendStep trace reserve,?_⟩
  · rw [same,names]
  · rw [same,count]
  · rw [same,names,key]
  · rw [same,names]; exact slot

/-- A refusal before assigning an ID and a failed thread creation
    both return an empty handle. Only the latter leaves a hole.
    The next grant maps cooperative worker 2 to Windows worker 3. -/
theorem retry :
    let p : Network.Pool Nat := {}
    let r := Network.spawn (Network.spawn p false) true
    let xs := pair [.skip] (Network.spawn p false)
    r.log = [(1,.handle (some 2)),(1,.handle none)] ∧
    (Network.joinOrDetach r 2 true).current.wait = .join 2 ∧
    (decode xs).key 2 = 3 ∧
    ∃ t, Links.Trace Links.start xs t ∧ Links.find 3 t.rows = held 1 none := by
  have past : Links.Trace (Links.start (V := Nat)) [.skip] (Links.rollback Links.start 1) :=
    .cons (.rollback 1 (by decide)) (.nil _)
  obtain ⟨_,blocked,_,_,_,t,trace,slot⟩ :=
    paired (p := Network.spawn {} false) (request := true) past rfl
      (by decide) (by simp [Network.spawn,Network.answer]) (by decide) (by decide)
  exact ⟨rfl,congrArg (fun r => r.current.wait) blocked,rfl,t,trace,slot⟩

#print axioms paired
#print axioms retry
end Makoto.S1.Cooperative.Lifecycle.Windows.Numbering
