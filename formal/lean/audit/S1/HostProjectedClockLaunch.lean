import HostProjectedClockCompatible

/-! The online player consumes host observations, allocation replies
    and projected reserves from one store. A successful log identifies the
    complete run and the scheduler replay that produced its result. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive HostReserve
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {a : HostBox.Request obs} {out : Output obs} {log : Result Raw.Window obs}
    {codes : Codes Raw.Full.Value} {seed : Seed} {bs : List UInt8}
    {oracle : HostBox.Oracle} {s : HostBox.Memory obs} {op : StmtKind}
    {n : Nat} {q : Raw.Config C}

def launch (cur : Raw.Cursor C) (p : Schema.Program) (a : HostBox.Request obs)
    (codes : Codes Raw.Full.Value) (seed : Seed) : Option (Result C obs) :=
  if a.budget.depth = 0 then none else
  match p.fns[a.fid]?,Raw.beginAt cur p a.fid with
  | some f,some _ =>
    match Raw.Full.Calls.prepare p f a.args with
    | some m => playWith (Projected.engine obs a.oracle) HostBox.Memory.host cur p f
        a.budget codes Raw.Full.unit a.fuel (initial cur p a.fid seed) (HostBox.start a f m)
    | none => none
  | _,_ => none

theorem launchIff :
    launch Raw.machine p a codes seed = some log ↔
      ∃ out, Projected.enter p a = .success out ∧ Matched p a codes seed out log := by
  unfold launch Projected.enter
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
        have eq := exactPlayback (compatible obs a.oracle) (cur := Raw.machine) (p := p)
          (f := f) (b := a.budget) (codes := codes) (idle := Raw.Full.unit)
          (n := a.fuel) (seed := seed) (q := q) (t := {}) (s := HostBox.start a f m)
          (log := log)
        rw [show solo seed q = single seed {} q from rfl]
        simpa only [exists_eq_left',exists_and_left] using eq

theorem entryIff :
    (Raw.decodeAll bs).bind (fun p => launch Raw.machine p a codes seed) = some log ↔
    ∃ p out, Raw.decodeAll bs = some p ∧ Projected.entry bs a = .success out ∧
      Matched p a codes seed out log := by
  cases dec : Raw.decodeAll bs with
  | none => simp
  | some p => simp [Projected.entry,dec,Projection.launchIff]

#print axioms launchIff
#print axioms entryIff
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection
