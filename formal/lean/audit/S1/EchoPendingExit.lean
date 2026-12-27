import EchoPendingDecode

/-! Safety for all schedules of the checked projection, including
    switches between load and branch. An exited pool may have workers
    still signaling or retiring. Those workers have already counted. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {u v : ServicePool} {limit n l j cell i tag t c : Nat} {q z : Frame}
  {g : Func} {f : Site → Stmt} {xs : List Site} {w : Pending} {a : Site}

def At (u : ServicePool) (q : Frame) :=
  ∃ tag, u.tasks.read mainId = some (.live tag q)

def Running (g : Func) (limit j cell : Nat) (u : ServicePool) :=
  Reachable (service g limit j cell) (.running (beginPool j cell)) (.running u)

def Complete (g : Func) (limit j cell : Nat) (f : Site → Stmt) (u : ServicePool) :=
  limit ≠ 0 ∧ settled job u.tasks ∧
    u.cells.read j = some ⟨.atomic,cell,word limit⟩ ∧
    ∃ xs, Account (service g limit j cell) (beginPool j cell) j cell f limit [] xs u ∧
      count xs = limit

theorem atLoad (bound : limit ≤ ceiling) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a) (run : Running g limit j cell u)
    (live : u.tasks.read mainId = some (.live tag (.poll l))) :
    limit ≠ 0 ∧ l = limit ∧ ∃ w xs,
    Account (service g limit j cell) (beginPool j cell) j cell f limit w xs u ∧
    w.length + count xs = limit ∧
    u.cells.read j = some ⟨.atomic,cell,word (count xs)⟩ ∧
    (checkLoad g l (word (count xs)) = true ↔ settled job u.tasks) ∧
    ∀ v, Fire (service g limit j cell) u mainId tag (dispatch g limit j cell (.poll l)) v ↔
      v = .running (after u mainId tag j cell .poll (fun _ x => .test l x) (count xs)) := by
  obtain ⟨n,w,xs,acc,_,sum,found,clear⟩ := record g limit cell pos read run
  have ok := (synchronized bound pos read acc).atMain live
  obtain ⟨⟨ne,rfl⟩,rfl⟩ := ok
  have sample := sampleFits bound ⟨ne,rfl⟩ (by omega : count xs ≤ _)
  rw [sample] at found
  refine ⟨ne,rfl,w,xs,acc,sum,found,?_,fun _ => transition rfl found⟩
  rw [tested,decide_eq_true_eq,← clear]
  omega

theorem atStop (bound : limit ≤ ceiling) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a) (run : Running g limit j cell u)
    (stop : At u .stop) : Complete g limit j cell f u := by
  obtain ⟨_,live⟩ := stop
  obtain ⟨n,w,xs,acc,valid,sum,found,clear⟩ := record g limit cell pos read run
  have ok := (synchronized bound pos read acc).atMain live
  obtain ⟨⟨ne,rfl⟩,le⟩ := ok
  have eq : count xs = n := by omega
  have empty := valid.empty.mpr (clear.mp eq)
  subst w
  rw [sampleFits bound ⟨ne,rfl⟩ (Nat.le_of_eq eq),eq] at found
  exact ⟨ne,clear.mp eq,found,xs,acc,eq⟩

theorem exitSource {value : V} (valid : job.legal i q) (live : u.tasks.read i = some (.live tag q))
    (ran : Fire (service g limit j cell) u i tag (dispatch g limit j cell q) (.exit value)) :
    value = number 0 .U8 ∧ At u .stop := by
  cases q with
  | accept => simp only [dispatch] at ran; split at ran <;> cases ran
  | stop =>
    cases ran with
    | exit eq => subst i; exact ⟨rfl,_,live⟩
  | done =>
    cases ran with
    | exit eq => exact False.elim (valid eq)
  | _ => cases ran

theorem exitSafe {value : V} (bound : limit ≤ ceiling) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (run : Reachable (service g limit j cell) (.running (beginPool j cell)) (.exit value)) :
    value = number 0 .U8 ∧ ∃ u, Running g limit j cell u ∧ At u .stop ∧ Complete g limit j cell f u := by
  cases run with
  | step prior move =>
    cases move with
    | schedule live ran =>
      obtain ⟨_,_,_,_,valid,_⟩ := record g limit cell pos read prior
      obtain ⟨result,stop⟩ := exitSource (valid.ready live).2.1 live ran
      exact ⟨result,_,prior,stop,atStop bound pos read prior stop⟩

theorem noFault {err : Unit}
    (run : Reachable (service g limit j cell) (.running (beginPool j cell)) (.fault err)) : False := by
  cases run with
  | step _ move =>
    cases move with
    | @schedule u i tag q _ live ran =>
      change Fire _ _ _ _ (dispatch g limit j cell q) _ at ran
      cases q with
      | accept => simp only [dispatch] at ran; split at ran <;> cases ran
      | _ => cases ran

theorem allSchedules {bs : List UInt8} (ok : review bs = true) :
    ∃ p g f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ executable p = true ∧
      p.fns[10]? = some g ∧ locations p = some f ∧
      ∀ limit j cell, limit ≤ ceiling → 0 < j →
      (∀ u, Running g limit j cell u → At u .stop → Complete g limit j cell f u) ∧
      (∀ value, Reachable (service g limit j cell) (.running (beginPool j cell)) (.exit value) →
        value = number 0 .U8 ∧ ∃ u, Running g limit j cell u ∧ At u .stop ∧ Complete g limit j cell f u) ∧
      (∀ err, ¬Reachable (service g limit j cell) (.running (beginPool j cell)) (.fault err)) := by
  obtain ⟨p,g,f,unique,good,entry,_,sites,read⟩ := reviewed ok
  exact ⟨p,g,f,unique,good,entry,sites,fun _ _ _ bound pos =>
    ⟨fun _ => atStop bound pos read,fun _ => exitSafe bound pos read,fun _ => noFault⟩⟩

#print axioms atLoad
#print axioms allSchedules
end Makoto.S1.EchoCounter
