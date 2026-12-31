import HostTypedClockEntry

/-! A live prefix records one local advice and clock reading for every
    real effect. It can stop at a call, a suspended loop or any other
    continuation. It does not assume the execution eventually returns. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S : Type} {obs : Machine.Obs} {cur : Raw.Cursor C} {eng : Engine S}
    {view : S → Machine.Memory obs} {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q y z : Raw.Config C} {s m u : S} {n i j : Nat}

abbrev Turn := Reading × Raw.Advice

inductive Trail (cur : Raw.Cursor C) (eng : Engine S) (view : S → Machine.Memory obs)
    (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Raw.Config C → S → List Turn → Raw.Config C → S → Prop where
  | here (q : Raw.Config C) (s : S) : Trail cur eng view p f b q s [] q s
  | next {q z : Raw.Config C} {s u : S} {xs : List Turn}
      {d : Raw.Full.Reply S Raw.Full.Value}
      (go : Raw.Full.Go cur eng p f b q s d)
      (rest : Trail cur eng view p f b (Raw.step cur p b d.advice q).state d.data xs z u) :
      Trail cur eng view p f b q s ((inspect cur p q (view s),d.advice)::xs) z u

variable {xs : List Turn}

theorem collect (view : S → Machine.Memory obs) (path : Raw.Full.Live cur eng p f b n q s z u) :
    ∃ xs, xs.length = n ∧ Trail cur eng view p f b q s xs z u := by
  induction path with
  | here => exact ⟨[],rfl,.here ..⟩
  | more go _ ih =>
    obtain ⟨xs,rfl,rest⟩ := ih
    exact ⟨_,rfl,.next go rest⟩

theorem Trail.live (path : Trail cur eng view p f b q s xs z u) :
    Raw.Full.Live cur eng p f b xs.length q s z u := by
  induction path with
  | here => exact .here ..
  | next go _ ih => exact .more go ih

theorem Trail.cut (path : Trail cur eng view p f b q s xs z u) (i : Nat) :
    ∃ y m, Trail cur eng view p f b q s (xs.take i) y m ∧
      Trail cur eng view p f b y m (xs.drop i) z u := by
  induction path generalizing i with
  | here => simp only [List.take_nil,List.drop_nil]; exact ⟨_,_,.here ..,.here ..⟩
  | next go rest ih =>
    cases i with
    | zero => exact ⟨_,_,.here ..,.next go rest⟩
    | succ i =>
      obtain ⟨y,m,left,right⟩ := ih i
      exact ⟨y,m,.next go left,right⟩

/-- Both cursor representations see the identical effect sequence. -/
theorem Trail.source (path : Trail cur eng view p f b q s xs z u) :
    Trail Raw.source eng view p f b (Raw.erase cur q) s xs (Raw.erase cur z) u := by
  induction path with
  | here => exact .here ..
  | @next q z s u xs d go rest ih =>
    have move : Raw.Full.Go Raw.source eng p f b (Raw.erase cur q) s d := by
      obtain ⟨effect,shape,status,result⟩ := go
      refine ⟨?_,shape,?_,result⟩
      · rw [show (Raw.erase cur q).live.stack = q.live.stack.map (Raw.eraseCont cur) from rfl,
          (Raw.Full.fetching (cur := cur) (m := eng) (p := p) (f := f) s q.live.stack).1]
        exact effect
      · rw [← Raw.simulation cur]
        exact status
    rw [← inspectSource]
    apply Trail.next move
    rw [← Raw.simulation cur]
    exact ih

def responses (idle : Raw.Full.Value) (xs : List Turn) :=
  xs.map fun (r,a) => r.issue (encode idle a)

def Replay (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (codes : Codes Raw.Full.Value) (seed : Seed) (idle : Raw.Full.Value)
    (q : Raw.Config C) (t : Meter) (xs : List Turn) (z : Raw.Config C) (v : Meter) :=
  run cur p b codes (single seed t q) (responses idle xs) = single seed v z

theorem Trail.replay (compat : Compatible eng view) (path : Trail cur eng view p f b q s xs z u)
    {codes : Codes Raw.Full.Value} {t v : Meter}
    (ready : forecast codes t (xs.map Prod.fst) = some v)
    (seed : Seed) (idle : Raw.Full.Value) : Replay cur p b codes seed idle q t xs z v := by
  induction path generalizing t with
  | here =>
    cases ready
    rfl
  | @next q z s u xs d go rest ih =>
    simp only [List.map_cons,forecast] at ready
    split at ready <;> try contradiction
    rename_i pass
    have fact := compat.valid (q := q) go.1
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := q) compat.law go.1
    have free := Raw.Full.unspent (.inl go.2.2.1)
    have one := Clock.running seed idle fact alone quiet free pass go.2.2.1
    simp only [project] at one
    simp only [Replay,responses,List.map_cons,run,List.foldl_cons,one]
    exact ih ready

#print axioms collect
#print axioms Trail.cut
#print axioms Trail.source
#print axioms Trail.replay
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
