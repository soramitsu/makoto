import DataErasedSuffix

/-! One external ghost instruction consumes a tick, even with an
    arbitrarily large proof. Both budget exhaustion and termination of
    the unmodified runtime follow from the corresponding suffix. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f : Func} {s : Store} {Q : Store → Value → Prop}
    {w v : Window} {c : Config Window} {k : Spine Window} {tick n : Nat}
    {proofs code : Block} {x : Stmt} {b : Budget}

theorem charge (found : machine.fetch w = some (x,v)) (only : ghost x = true)
    (ty : typed p f s = true) (time : tick < b.steps) :
    rank b (atCode c v k (tick+1)) < rank b (atCode c w k tick) ∧
    drive machine Full.engine p f b (n+1) (atCode c w k tick) s =
      (drive machine Full.engine p f b n (atCode c v k (tick+1)) s).before {data := s} := by
  have e : ∃ g, x.kind = .Ghost g := by
    unfold ghost at only
    split at only <;> first | exact ⟨_,by assumption⟩ | contradiction
  obtain ⟨g,eq⟩ := e
  have event : step machine p b {} (atCode c w k tick) =
      ⟨.next,.running,atCode c v k (tick+1)⟩ := by
    rw [Static.fetched' (k := k) rfl found time rfl]
    obtain ⟨op,site,span⟩ := x
    change op = _ at eq
    subst op
    rfl
  have shorter := decreases machine p b {} (atCode c w k tick) (by rw [event];rfl)
  rw [event] at shorter
  have reply : effectAt machine Full.engine p f s (atCode c w k tick).live.stack =
      .ok {data := s} := by
    change effectAt machine Full.engine p f s (.block w::k) = _
    rw [effectAt,found]
    simp only [Full.engine,eq,Full.perform]
  have shape : Full.engine.shape p f s = true := ty
  have left := room (b := b) (c := atCode c w k tick) time
  exact ⟨shorter,by simp only [drive,left,Bool.false_eq_true,if_false,reply,shape,if_true,event]⟩

theorem safePrefix (pos : machine.rest w = proofs ++ code) (only : proofs.all ghost = true)
    (ty : typed p f s = true)
    (after : ∀ v, machine.rest v = code → ∀ n,
      Clean Q (drive machine Full.engine p f b n (atCode c v k (tick+proofs.length)) s)) :
    Clean Q (drive machine Full.engine p f b n (atCode c w k tick) s) := by
  induction proofs generalizing w tick n with
  | nil => exact after w pos n
  | cons x rest ih =>
    simp only [List.cons_append] at pos
    obtain ⟨v,found,tail⟩ := viewed pos
    simp only [List.all_cons,Bool.and_eq_true] at only
    cases n with
    | zero => rfl
    | succ n =>
      by_cases time : tick < b.steps
      · have next := (charge (c := c) (k := k) (n := n) found only.1 ty time).2
        rw [next]
        have good := ih (tick := tick+1) (n := n) tail only.2 (by
          rw [List.length_cons,show tick+(rest.length+1) = tick+1+rest.length by omega] at after
          exact after)
        revert good
        cases drive machine Full.engine p f b n (atCode c v k (tick+1)) s <;> exact id
      · have no : spent machine b (atCode c w k tick) = true := by
          simp [spent,atCode,found,Nat.le_of_not_lt time]
        simp only [drive,no,if_true]
        rfl

theorem haltsPrefix (pos : machine.rest w = proofs ++ code) (only : proofs.all ghost = true)
    (ty : typed p f s = true)
    (after : ∀ v, machine.rest v = code → Halts p f Q (atCode c v k (tick+proofs.length)) s) :
    Halts p f Q (atCode c w k tick) s := by
  induction proofs generalizing w tick with
  | nil => exact after w pos
  | cons x rest ih =>
    simp only [List.cons_append] at pos
    obtain ⟨v,found,tail⟩ := viewed pos
    simp only [List.all_cons,Bool.and_eq_true] at only
    obtain ⟨m,halts⟩ := ih (tick := tick+1) tail only.2 (by
      rw [List.length_cons,show tick+(rest.length+1) = tick+1+rest.length by omega] at after
      exact after)
    refine ⟨m+1,fun b enough n fuel => ?_⟩
    change tick + (m+1) ≤ b.steps at enough
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨less,next⟩ := charge (c := c) (k := k) (n := n) (b := b) (tick := tick)
        found only.1 ty (by omega)
      obtain ⟨out,done,post⟩ := halts b (by change tick+1+m ≤ b.steps; omega) n (by omega)
      rw [next,done]
      exact ⟨_,rfl,post⟩

#print axioms charge
#print axioms safePrefix
#print axioms haltsPrefix
end Makoto.S1.Raw.Full.Goal.Erased
