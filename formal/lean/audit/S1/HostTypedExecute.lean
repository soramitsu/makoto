import HostTypedAccept
import HostTypedRun
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

open Raw.Full (Value)
variable {fid : Nat} {args : List Value} {input : Raw.Full.Calls.Oracle}
    {codes : Codes Value} {seed : Seed} {log : Playback Raw.Window Raw.Full.Calls.State Value}

/-- Enter a single task with the actual arguments and byte oracle.
    No trace, store, function table entry or result is supplied. -/
def execute (p : Program) (fid : Nat) (args : List Value) (b : Raw.Budget)
    (n : Nat) (input : Raw.Full.Calls.Oracle) (codes : Codes Value) (seed : Seed) :
    Option (Playback Raw.Window Raw.Full.Calls.State Value) :=
  if b.depth = 0 then none else
  match p.fns[fid]?,Raw.beginAt Raw.machine p fid with
  | some f,some _ =>
    match Raw.Full.Calls.prepare p f args with
    | some store => play Raw.machine Raw.Full.Calls.engine p f b codes Raw.Full.unit n
        (initial Raw.machine p fid seed) (Raw.Full.Calls.boot f fid store b input)
    | none => none
  | _,_ => none

def trace (seed : Seed) (out : Raw.Full.Calls.Good) :
    Playback Raw.Window Raw.Full.Calls.State Value :=
  ⟨final seed out.value out.state.ticks,out.memory,
    supply Raw.Full.unit out.value out.choices,out.history⟩

theorem executionIff :
    execute p fid args b n input codes seed = some log ↔
    ∃ out, Raw.Full.Calls.enter p fid args b n input = .success out ∧ log = trace seed out := by
  unfold execute Raw.Full.Calls.enter
  split
  · simp
  cases index : p.fns[fid]? with
  | none => simp
  | some f =>
    cases hit : Raw.beginAt Raw.machine p fid with
    | none => simp
    | some q =>
      simp only
      cases ready : Raw.Full.Calls.prepare p f args with
      | none => simp
      | some m =>
        rw [start seed hit]
        exact exactPlayback Raw.Full.Calls.lawful (plain _ _ _)

theorem entryIff (bs : List UInt8) :
    (Raw.decode bs).bind (fun q => execute q fid args b n input codes seed) = some log ↔
    ∃ out, Raw.Full.Calls.entry bs fid args b n input = .success out ∧ log = trace seed out := by
  cases dec : Raw.decode bs with
  | none => simp [Raw.Full.Calls.entry,dec]
  | some q => simpa only [Raw.Full.Calls.entry,dec,Option.bind_some] using
      (executionIff (p := q) (fid := fid) (args := args) (b := b) (n := n)
        (input := input) (codes := codes) (seed := seed) (log := log))

#print axioms executionIff
#print axioms entryIff
end Makoto.S1.Cooperative.Network.Typed
