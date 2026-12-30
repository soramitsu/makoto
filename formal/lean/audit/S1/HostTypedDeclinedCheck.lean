import HostTypedDeclinedComplete

/-! Build the refusal path from the active caller and the allocation
    outcome. A refusal requires a live caller, a real spawn, and a
    checked handle slot protected through the option switch. -/
namespace Makoto.S1.Cooperative.Network.Typed.Declined
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg mid : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s m : Calls.State} {tr : Spawn.Transfer} {slot n j : Nat} {grant : Bool}
    {codes : Codes Raw.Full.Value}


structure Receipt (C : Type) where
  caller : Func
  start : Raw.Config C
  branch : Raw.Config C
  before : Calls.State
  capture : Spawn.Transfer
  slot : Nat
  out : Raw.Full.Answer C Calls.State Raw.Full.Value

def check (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (x : System C Raw.Full.Value) (s : Calls.State) (grant : Bool) (n j : Nat) :
    Option (Receipt C) := do
  let .live := x.pool.stop | none
  guard (decide (x.pool.spent + 1 ≤ b.steps))
  guard (!grant || decide (4096 ≤ (liveOthers x.pool).length + 1))
  let f ← p.fns[s.live.fid]?
  let q ← x.stack x.pool.current.id
  let tr ← Spawn.atSite cur p q s
  let (mid,m) ← Fork.guarded cur p f b n (following cur p b x q grant)
    (Spawn.decline tr) tr.dst
  let slot ← switchSlot cur p mid m tr
  guard (decide (mid.ticks + 1 ≤ b.steps))
  let .success out := Raw.Full.drive cur Calls.engine p f b j (next cur p b mid) m | none
  return ⟨f,q,mid,m,tr,slot,out⟩

variable {r : Receipt C}

theorem verified (ok : check cur p b x s grant n j = some r) :
    p.fns[s.live.fid]? = some r.caller ∧
    Path cur p r.caller b x grant r.start r.branch s r.before r.capture n r.slot ∧
    Raw.Full.drive cur Calls.engine p r.caller b j (next cur p b r.branch) r.before =
      .success r.out := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨_,room,_,denied,_,fn,_,stack,_,read,⟨_,_⟩,early,_,choice,_,fits,ok⟩ := ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i out done
  cases ok
  exact ⟨fn,⟨live,stack,room,denied,read,early,choice,fits⟩,done⟩

/-- A successful check determines a single trace for both cursors.
    No separate schedule, data result, ownership, or time hypothesis. -/
theorem checked (ok : check cur p b x s grant n j = some r)
    (main : x.pool.current.id = 1) (code : Codes Raw.Full.Value) :
    (Spawn.decline r.capture).input = s.input ∧
    Raw.Full.final Calls.engine p r.caller s r.out.memory r.out.value ∧
    (r.capture.args.flatMap Raw.Full.Value.owners ++ Calls.engine.gone s) <:+
      Calls.engine.gone r.out.memory ∧ r.out.state.ticks ≤ b.steps ∧
    ∃ xs : List Raw.Advice, xs.length = n ∧
      Exits x (run cur p b code x (replies grant xs r.out)) r.out.value r.out.state.ticks ∧
      Exits (Network.observe cur x)
        (run Raw.source p b code (Network.observe cur x) (replies grant xs r.out))
        r.out.value r.out.state.ticks := by
  obtain ⟨_,path,done⟩ := verified ok
  exact completed path main done code

#print axioms verified
#print axioms checked
end Makoto.S1.Cooperative.Network.Typed.Declined
