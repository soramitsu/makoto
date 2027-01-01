import HostScheduleResultSwitch

/-! Every cooperative answer preserving a live pool either leaves the wake
    pending or selects its owner and records delivery. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable [DecidableEq V] {i : Nat} {v : V}

theorem preserve (valid : Valid P s) (h : Buffered s i v) (status : Raw.Status) (mark : Raw.Mark)
    (live : (transit c s a op status mark).stop = .live) :
    Preserved (transit c s a op status mark) i v := by
  cases status with
  | abort => contradiction
  | running => exact .inl (keepEffect valid h c a op)
  | returned => exact yieldReturn valid h a.value live
  | switched =>
    let out := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    change Preserved (switchOut c out) i v
    refine yieldSaved (P := fun _ => True) ?_ ?_ live
    · have loose : Valid (fun _ => True) s :=
        ⟨valid.1,lift valid.2 (Nat.le_refl _) (fun _ _ _ _ => trivial)⟩
      cases mark with
      | wait => exact loose
      | ret => exact unlocked loose _
      | _ => exact localEffect loose _ _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    · cases mark with
      | wait => exact h
      | ret =>
        simp only [out,unlock]
        split
        · exact h
        split <;> exact h
      | _ => exact keepEffect valid h c a op

theorem carried (ok : Backed x) (pending : Buffered x.pool i v)
    (now : x.pool.stop = .live) (live : (tick cur p b c x a).pool.stop = .live) :
    Preserved (tick cur p b c x a).pool i v := by
  obtain ⟨cfg,slot⟩ := current ok
  simp only [tick,now,slot,commit] at live ⊢
  let e := event cur p b x.pool a cfg
  exact preserve (s := {x.pool with spent := e.state.ticks, stop := .live}) (op := command cur p cfg)
    (a := a) (c := c) (P := fun j => (x.stack j).isSome) ok pending e.status e.mark live

#print axioms preserve
#print axioms carried
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
