import HostScheduleTerminal

/-! Every program exit and Core fault is reachable in the same
    projected machine. Rejected scheduler operations and deadlock
    remain distinct outcomes without this interpretation. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

variable [DecidableEq V]

def Supported (x : System C V) :=
  x.pool.stop ≠ .invalid ∧ x.pool.stop ≠ .deadlock

theorem last (same : Matches x t) (ok : Backed x) (active : x.pool.stop = .live)
    (endStep : (tick cur p b c x a).pool.stop ≠ .live)
    (supported : Supported (tick cur p b c x a)) :
    Outcome (model cur p b) t (tick cur p b c x a) := by
  obtain ⟨q,hit⟩ := current ok
  let e := event cur p b x.pool a q
  let op := command cur p q
  let source := {x.pool with spent := e.state.ticks}
  have eq : tick cur p b c x a = commit cur p c x a op e := by
    simp only [tick,hit,active,op,e,event]
  rw [eq] at endStep supported ⊢
  rcases classified (s := source) (.inl active) c a op e.status e.mark with localStop|done|bad
  · rcases localStop with still|blocked|invalid
    · exact (endStep still).elim
    · exact (supported.2 blocked).elim
    · exact (supported.1 invalid).elim
  · obtain ⟨ret,main,stop⟩ := done
    change (commit cur p c x a op e).pool.stop = _ at stop
    simp only [Outcome,stop]
    exact returned same hit main ret
  · obtain ⟨why,err,stop⟩ := bad
    change (commit cur p c x a op e).pool.stop = _ at stop
    simp only [Outcome,stop]
    exact aborted same hit err

theorem outcomes (same : Matches x t) (good : Closed p) (active : x.pool.stop = .live)
    (ok : Ready cur p x) (xs : List (Answer V)) (supported : Supported (run cur p b c x xs)) :
    Outcome (model cur p b) t (run cur p b c x xs) := by
  induction xs generalizing x t with
  | nil =>
    change Outcome _ t x
    simp only [Outcome,active]
    exact ⟨t,.refl,same⟩
  | cons a xs ih =>
    change Supported (run cur p b c (tick cur p b c x a) xs) at supported
    change Outcome _ t (run cur p b c (tick cur p b c x a) xs)
    by_cases live : (tick cur p b c x a).pool.stop = .live
    · obtain ⟨mid,u,one,two,join⟩ := pair same good ok active live
      obtain ⟨born,track⟩ := tracking (b := b) (c := c) good ok.2.1 a
      have backed := tickBacked ok.1 born live
      have next : Ready cur p (tick cur p b c x a) := by
        obtain ⟨v,found⟩ := current backed
        refine ⟨backed,track,⟨v,found,track _ _ found⟩,?_⟩
        intro thread mem unfinished
        obtain ⟨ne,v,hit⟩ := waiting backed thread mem unfinished
        exact ⟨ne,v,hit,track _ _ hit⟩
      exact prepend (.step (.step .refl one) two) (ih join live next supported)
    · rw [stopped _ _ _ _ _ _ live] at supported ⊢
      exact last same ok.1 active live supported

theorem fromCore {bytes : List UInt8} {fid depth : Nat} (ok : check bytes depth fid = some p)
    (seed : Seed) (xs : List (Answer V)) (pass : Supported (run cur p b c (initial cur p fid seed) xs)) :
    ∃ entry, Raw.beginAt cur p fid = some entry ∧
      Outcome (model cur p b) (first entry) (run cur p b c (initial cur p fid seed) xs) := by
  obtain ⟨_,good,root⟩ := accepted ok
  obtain ⟨entry,begins⟩ := (definedAt (cur := cur)).mp root
  have rootReady : Ready cur p (initial cur p fid seed : System C V) :=
    ready (b := b) (c := c) ok seed [] rfl
  exact ⟨entry,begins,outcomes (initialTable seed begins) good rfl rootReady xs pass⟩

#print axioms last
#print axioms outcomes
#print axioms fromCore
end Makoto.S1.Cooperative.Network.Registry.Simulation
