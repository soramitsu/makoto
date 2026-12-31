import HostRegistrySurvive

/-! Stack allocation is exact at every live prefix. The scheduler
    cannot silently abandon an old continuation or retain a completed
    worker's stack after publishing its result. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}
open Schema
variable {p : Program} {C : Type} {cur : Raw.Cursor C} {cfg : Raw.Config C}
    {k : Raw.Spine C} {l : Raw.Loop} {b : Raw.Budget} {a : Raw.Advice}

variable {x : System C V} {a : Answer V} {op : Op} {e : Raw.Event C}

def Accounted (x : System C V) :=
  ∀ i, (x.stack i).isSome = true → Present x.pool i

theorem accountStart (cur : Raw.Cursor C) (p : Program) (fid : Nat) (seed : Seed) :
    Accounted (initial cur p fid seed : System C V) := by
  intro i slot
  by_cases eq : i = 1
  · exact .inl eq
  simp [initial,eq] at slot

theorem exactSlots (ok : Backed x) (all : Accounted x) (i : Nat) :
    (x.stack i).isSome ↔ Pending (full x.pool) i := by
  constructor
  · exact fun seen => (present ok).mp (all i seen)
  · rintro ⟨t,mem,rfl,live⟩
    exact (ok.2.2 t mem).2.2 live

theorem released (ok : Backed x) (all : Accounted x)
    (t : Thread Unit V) (mem : t ∈ full x.pool) (done : t.status.result ≠ none) :
    x.stack t.status.id = none := by
  cases hit : x.stack t.status.id with
  | none => rfl
  | some y =>
    obtain ⟨u,other,id,live⟩ := (exactSlots ok all t.status.id).mp (by simp [hit])
    cases uniqueId ok.2.1 other mem id
    exact (done live).elim

variable [DecidableEq V]

theorem accountCommit (ok : Backed x) (all : Accounted x)
    (live : (commit cur p c x a op e).pool.stop = .live) :
    Accounted (commit cur p c x a op e) := by
  let s := {x.pool with spent := e.state.ticks}
  let out := transit c s a op e.status e.mark
  have valid : Valid (fun i => (x.stack i).isSome) s := ok
  intro i found
  change (stacks cur p x op out e i).isSome = true at found
  have old (h : i ≠ x.pool.current.id) (prev : (x.stack i).isSome) :
      Present out i :=
    survives valid c a op e.status e.mark (all i prev) (fun _ => h) live
  unfold stacks at found
  split at found
  · rename_i eq
    split at found
    · contradiction
    · rename_i no
      exact survives valid c a op e.status e.mark (.inl eq) (fun returned => (no returned).elim) live
  · rename_i other
    cases op with
    | spawn fid =>
      simp only at found
      split at found
      · rename_i fresh
        rw [fresh.2]
        exact birth valid c a fid e.status e.mark fresh.1 live
      · exact old other found
    | _ => exact old other found

theorem accountTick (ok : Backed x) (all : Accounted x)
    (live : (tick cur p b c x a).pool.stop = .live) :
    Accounted (tick cur p b c x a) := by
  obtain ⟨y,found⟩ := current ok
  cases h : x.pool.stop with
  | live =>
    simp only [tick,h,found] at live ⊢
    exact accountCommit ok all live
  | _ => simp [tick,h] at live

theorem accountRun (ok : Backed x) (all : Accounted x) {xs : List (Answer V)}
    (births : Births cur p b c x xs) (live : (run cur p b c x xs).pool.stop = .live) :
    Accounted (run cur p b c x xs) := by
  induction xs generalizing x with
  | nil => exact all
  | cons a xs ih =>
    change (run cur p b c (tick cur p b c x a) xs).pool.stop = .live at live
    have next : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro gone
      rw [stopped _ _ _ _ _ _ gone] at live
      contradiction
    exact ih (tickBacked ok births.1 next) (accountTick ok all next) births.2 live

theorem registry {bs : List UInt8} {n fid : Nat} (ok : check bs n fid = some p)
    (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    let z := run cur p b c (initial cur p fid seed) xs
    Ready cur p z ∧ (∀ i, (z.stack i).isSome ↔ Pending (full z.pool) i) ∧
      ∀ t ∈ full z.pool, t.status.result ≠ none → z.stack t.status.id = none := by
  obtain ⟨_,good,entry⟩ := accepted ok
  have startOk : (Raw.beginAt cur p fid).isSome := Option.isSome_iff_exists.mpr (definedAt.mp entry)
  have all := accountRun (start fid seed startOk) (accountStart _ _ _ _)
    (launches good (trackedStart good fid seed) xs).1 live
  have safe := ready ok seed xs live
  exact ⟨safe,exactSlots safe.1 all,released safe.1 all⟩

#print axioms exactSlots
#print axioms released
#print axioms accountCommit
#print axioms accountRun
#print axioms registry
end Makoto.S1.Cooperative.Network.Registry
