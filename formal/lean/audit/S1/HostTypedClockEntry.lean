import HostTypedClockMixed
import HostTypedClockRefusal

/-! Execute from decoded bytes and determine the complete outcome from
    the original allocating run. Both cursors use the same checked tape,
    allocation oracle and scheduler seed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

abbrev Result (C : Type) (obs : Machine.Obs) := Playback C (HostBox.Memory obs) Raw.Full.Value
abbrev Output (obs : Machine.Obs) := Out Raw.Window (HostBox.Memory obs)

variable {a : HostBox.Request obs} {out : Output obs} {log : Result Raw.Window obs}
    {codes : Codes Raw.Full.Value} {seed : Seed} {bs : List UInt8}

def launch (cur : Raw.Cursor C) (p : Schema.Program) (a : HostBox.Request obs)
    (codes : Codes Raw.Full.Value) (seed : Seed) : Option (Result C obs) :=
  if a.budget.depth = 0 then none else
  match p.fns[a.fid]?,Raw.beginAt cur p a.fid with
  | some f,some _ =>
    match Raw.Full.Calls.prepare p f a.args with
    | some m => reservePlay a.oracle cur p f a.budget codes Raw.Full.unit a.fuel
        (initial cur p a.fid seed) (HostBox.start a f m)
    | none => none
  | _,_ => none

def transcript (p : Schema.Program) (a : HostBox.Request obs) (out : Output obs) :
    Option (List Reading) := do
  let f ← p.fns[a.fid]?
  let q ← Raw.beginAt Raw.machine p a.fid
  let m ← Raw.Full.Calls.prepare p f a.args
  return readings HostBox.Memory.host Raw.machine p a.budget q (HostBox.start a f m)
    out.choices out.history

def trace (seed : Seed) (u : Meter) (out : Output obs) (rs : List Reading) : Result C obs :=
  ⟨terminal seed u out.value out.state.ticks,out.memory,
    answers Raw.Full.unit out.value rs out.choices,out.history⟩

def Matched (p : Schema.Program) (a : HostBox.Request obs) (codes : Codes Raw.Full.Value)
    (seed : Seed) (out : Output obs) (log : Result Raw.Window obs) :=
  ∃ rs u, transcript p a out = some rs ∧ forecast codes {} rs = some u ∧
    log = trace seed u out rs ∧
    run Raw.machine p a.budget codes (initial Raw.machine p a.fid seed) log.answers = log.state

theorem launchIff :
    launch Raw.machine p a codes seed = some log ↔
      ∃ out, HostReserve.enter p a = .success out ∧ Matched p a codes seed out log := by
  unfold launch HostReserve.enter
  split
  · simp
  cases index : p.fns[a.fid]? with
  | none => simp
  | some f =>
    cases hit : Raw.beginAt Raw.machine p a.fid with
    | none => simp
    | some q =>
      simp only
      cases init : Raw.Full.Calls.prepare p f a.args with
      | none => simp
      | some m =>
        simp only [Matched,transcript,index,hit,init,Option.bind_eq_bind,Option.bind_some,
          Option.pure_def,Option.some.injEq,Typed.start seed hit]
        have eq := exactPlayback (allocating obs a.oracle) (cur := Raw.machine) (p := p)
          (f := f) (b := a.budget) (codes := codes) (idle := Raw.Full.unit)
          (n := a.fuel) (seed := seed) (q := q) (t := {}) (s := HostBox.start a f m)
          (log := log)
        rw [show solo seed q = single seed {} q from rfl]
        simpa only [exists_eq_left',exists_and_left] using eq

theorem entryIff :
    (Raw.decodeAll bs).bind (fun p => launch Raw.machine p a codes seed) = some log ↔
    ∃ p out, Raw.decodeAll bs = some p ∧ HostReserve.entry bs a = .success out ∧
      Matched p a codes seed out log := by
  cases dec : Raw.decodeAll bs with
  | none => simp
  | some p => simp [HostReserve.entry,dec,launchIff]

/-- Every refusal following a successful local drive identifies an
    actual sleep instruction after a compatible prefix. Otherwise both
    players and both scheduler replays agree on the whole result. -/
def Predicted (p : Schema.Program) (a : HostBox.Request obs) (out : Output obs) :=
  ∃ rs, transcript p a out = some rs ∧ out.choices ≠ [] ∧ rs.length = out.choices.length ∧
    ∀ codes seed,
      let xs := answers Raw.Full.unit out.value rs out.choices
      let ma := launch Raw.machine p a codes seed
      let so := launch Raw.source p a codes seed
      (ma = none ↔ Incompatible codes {} rs) ∧
      (so = none ↔ Incompatible codes {} rs) ∧
      ∀ u, forecast codes {} rs = some u →
        ma = some (trace seed u out rs) ∧ so = some (trace seed u out rs) ∧
        run Raw.machine p a.budget codes (initial Raw.machine p a.fid seed) xs =
          terminal seed u out.value out.state.ticks ∧
        run Raw.source p a.budget codes (initial Raw.source p a.fid seed) xs =
          terminal seed u out.value out.state.ticks

theorem predicted (ok : HostReserve.enter p a = .success out)
    (paired : Carried p a out) : Predicted p a out := by
  have depth : a.budget.depth ≠ 0 := by
    intro zero
    simp [HostReserve.enter,zero] at ok
  obtain ⟨f,q,m,index,hit,init,nonempty,len,both⟩ := paired
  have atSource : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
    rw [← Raw.initial Raw.machine,hit]
    rfl
  refine ⟨_,?_,nonempty,len,?_⟩
  · simp [transcript,index,hit,init]
  intro codes seed
  obtain ⟨ma,so,replay⟩ := both codes seed Raw.Full.unit
  simp only [launch,depth,index,hit,init,atSource,if_false,ma,so,Option.map_eq_none_iff,refusalIff]
  refine ⟨trivial,trivial,?_⟩
  intro u ready
  rw [ready]
  exact ⟨rfl,rfl,replay u ready⟩

#print axioms launchIff
#print axioms entryIff
#print axioms predicted
end Makoto.S1.Cooperative.Network.Typed.Clock
