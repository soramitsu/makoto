import HostScheduleResultDelivery

/-! For every slot still present, the two machines agree in both directions
    on the returned payload or live continuation. Removed slots are outside this relation. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def Slots (x : System C V) (t : Table C V) :=
  ∀ q ∈ full x.pool,
    ((∀ v, Recorded t q.status.id v ↔ q.status.result = some v) ∧
    (q.status.result = none ↔ ∃ cfg, x.stack q.status.id = some cfg ∧
      t.tasks.read q.status.id = some (.live 0 ⟨cfg,none⟩)))

theorem slots (ok : Backed x) (same : Accurate x t) : Slots x t := by
  intro q mem
  cases done : q.status.result with
  | none =>
    obtain ⟨cfg,atSlot⟩ := Option.isSome_iff_exists.mp ((ok.2.2 q mem).2.2 done)
    have active := (liveSlot same.1 _ _).mpr atSlot
    exact ⟨fun v => by simp only [Recorded,active,reduceCtorEq,Option.some.injEq],
      fun _ => ⟨cfg,atSlot,active⟩,fun _ => rfl⟩
  | some result =>
    have rest : q ∈ x.pool.rest := by
      rcases List.mem_cons.mp mem with rfl | was
      · change x.pool.current.result = some result at done
        rw [ok.1] at done
        contradiction
      exact was
    have record := same.2 q rest result done
    unfold Recorded at record
    constructor
    · intro v
      simp [Recorded,record]
    · simp [record]

open Tasks.Selection.Terminal
variable [DecidableEq V] {bytes : List UInt8} {fid depth : Nat}

theorem complete (ok : check bytes depth fid = some p) (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    let z := run cur p b c (initial cur p fid seed) xs
    ∃ entry ds t, Raw.beginAt cur p fid = some entry ∧ ds.length = 2 * xs.length ∧
      Replay (model cur p b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running t) ∧
      Slots z t ∧ Delivery z.pool t ∧
      (∀ i tag job, t.tasks.read i = some (.live tag job) →
        tag = 0 ∧ job.reply = none ∧ z.stack i = some job.state) ∧
      ∀ q ∈ full z.pool, q.status.result ≠ none → z.stack q.status.id = none := by
  obtain ⟨entry,ds,t,beginAt,size,trace,accurate,delivery,_⟩ := projection ok seed xs live
  obtain ⟨ready,_,freed⟩ := registry ok seed xs live
  exact ⟨entry,ds,t,beginAt,size,trace,slots ready.1 accurate,delivery,allLive accurate.1,freed⟩

#print axioms slots
#print axioms complete
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
