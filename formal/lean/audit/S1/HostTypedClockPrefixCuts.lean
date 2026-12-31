import HostTypedClockPrefix

/-! Every cut has the same live control state under both schedulers,
    unless a checked sleep was incompatible with the singleton task.
    In that case both schedulers reach the first conflicting instruction. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S : Type} {obs : Machine.Obs} {cur : Raw.Cursor C} {eng : Engine S}
    {view : S → Machine.Memory obs} {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q y z : Raw.Config C} {s m u : S} {n i j : Nat}

variable {xs : List Turn}

def Both (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value)
    (q : Raw.Config C) (xs : List Turn) (z : Raw.Config C) (v : Meter) :=
  Replay cur p b codes seed idle q {} xs z v ∧
  Replay Raw.source p b codes seed idle (Raw.erase cur q) {} xs (Raw.erase cur z) v

theorem Trail.both (compat : Compatible eng view) (path : Trail cur eng view p f b q s xs z u)
    {codes : Codes Raw.Full.Value} {v : Meter}
    (ready : forecast codes {} (xs.map Prod.fst) = some v)
    (seed : Seed) (idle : Raw.Full.Value) : Both cur p b codes seed idle q xs z v :=
  ⟨path.replay compat ready seed idle,path.source.replay compat ready seed idle⟩

def Clash (cur : Raw.Cursor C) (eng : Engine S) (view : S → Machine.Memory obs)
    (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value)
    (q : Raw.Config C) (s : S) (xs : List Turn) : Prop :=
  ∃ j y m v rel delay status d, j < xs.length ∧
    Trail cur eng view p f b q s (xs.take j) y m ∧
    forecast codes {} ((xs.take j).map Prod.fst) = some v ∧
    Both cur p b codes seed idle q (xs.take j) y v ∧
    Raw.Full.Go cur eng p f b y m d ∧
    inspect cur p y (view m) = .sleep rel delay status ∧
    Valid cur p y (view m) (project view d) (.sleep rel delay status) ∧
    Conflict codes v rel delay status

theorem Trail.clash (compat : Compatible eng view) (path : Trail cur eng view p f b q s xs z u)
    {codes : Codes Raw.Full.Value} (bad : forecast codes {} (xs.map Prod.fst) = none)
    (seed : Seed) (idle : Raw.Full.Value) : Clash cur eng view p f b codes seed idle q s xs := by
  obtain ⟨before,rel,delay,status,after,v,split,ready,conflict⟩ := refusalIff.mp bad
  obtain ⟨y,m,prior,suffix⟩ := path.cut before.length
  have short : before.length < xs.length := by
    have same := congrArg List.length split
    simp only [List.length_map,List.length_append,List.length_cons] at same
    omega
  have first : forecast codes {} ((xs.take before.length).map Prod.fst) = some v := by
    rw [List.map_take,split,List.take_left]
    exact ready
  have next : (xs.drop before.length).map Prod.fst = .sleep rel delay status :: after := by
    rw [List.map_drop,split,List.drop_left]
  generalize dropped : xs.drop before.length = ys at suffix next
  cases suffix with
  | here => contradiction
  | @next _ _ _ _ _ d go tail =>
    have eq := (List.cons.inj next).1
    have fact := compat.valid (q := y) go.1
    change inspect cur p y (view m) = _ at eq
    rw [eq] at fact
    exact ⟨_,y,m,v,rel,delay,status,d,short,prior,first,prior.both compat first seed idle,
      go,eq,fact,conflict⟩

def AllCuts (cur : Raw.Cursor C) (eng : Engine S) (view : S → Machine.Memory obs)
    (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (q : Raw.Config C) (s : S) (xs : List Turn) (z : Raw.Config C) (u : S) : Prop :=
  ∀ i, i ≤ xs.length → ∃ y m,
    Trail cur eng view p f b q s (xs.take i) y m ∧
    Trail cur eng view p f b y m (xs.drop i) z u ∧
    Raw.Full.Live Raw.source eng p f b i (Raw.erase cur q) s (Raw.erase cur y) m ∧
    ∀ codes seed idle,
      ((∃ v, forecast codes {} ((xs.take i).map Prod.fst) = some v ∧
        Both cur p b codes seed idle q (xs.take i) y v) ∨
       (forecast codes {} ((xs.take i).map Prod.fst) = none ∧
        Clash cur eng view p f b codes seed idle q s (xs.take i)))

theorem Trail.cuts (compat : Compatible eng view) (path : Trail cur eng view p f b q s xs z u) :
    AllCuts cur eng view p f b q s xs z u := by
  intro i le
  obtain ⟨y,m,left,right⟩ := path.cut i
  have source := left.source.live
  rw [List.length_take,Nat.min_eq_left le] at source
  refine ⟨y,m,left,right,source,?_⟩
  intro codes seed idle
  cases forecasted : forecast codes {} ((xs.take i).map Prod.fst) with
  | none => exact .inr ⟨rfl,left.clash compat forecasted seed idle⟩
  | some v => exact .inl ⟨v,rfl,left.both compat forecasted seed idle⟩

theorem prefixes (compat : Compatible eng view) (path : Raw.Full.Live cur eng p f b n q s z u) :
    ∃ xs, xs.length = n ∧ Trail cur eng view p f b q s xs z u ∧
      AllCuts cur eng view p f b q s xs z u := by
  obtain ⟨xs,len,exactPath⟩ := collect view path
  exact ⟨xs,len,exactPath,exactPath.cuts compat⟩

#print axioms Trail.clash
#print axioms Trail.cuts
#print axioms prefixes
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
