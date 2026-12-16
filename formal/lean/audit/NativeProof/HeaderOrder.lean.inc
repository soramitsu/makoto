import HeaderMerge
import HeaderTrace
import ReleaseSite

/-!
Recover the order of the shared C log before splitting it into samples.
Grants advance the allocator clock without emitting a line. Free hooks
emit their line before advancing it. The callee ends before caller drops.
-/
namespace NativeProof.HeaderOrder
open HeaderMerge (Step inject schedule)
open HeaderTrace (Capture Write)
open TransferRange (Sample)
open Arena (Event)
open ArenaTrace (Groups)

-- ASCII record tag, one-based call, allocation tick and operation site.
structure Mark where
  tag : Nat
  row : Nat
  tick : Nat
  site : Nat
  deriving DecidableEq, Repr

-- Label each word by its source site. Replacing pointer and value bits
-- here leaves the ordinal used by inject unchanged.
def labels (ws : List Write) : List HeaderMerge.Timed :=
  ws.map fun w => (w.item.1, w.site, 0)

theorem ordinals (ws : List Write) :
    (labels ws).map Prod.fst = (ws.map Write.item).map Prod.fst := by
  simp [labels, Function.comp_def]

def log (row clock : Nat) : List Step → List Mark
  | [] => []
  | .action (.event (.grant _)) :: rest => log row (clock+1) rest
  | .action (.event (.free b)) :: rest =>
      ⟨'F'.toNat, row, clock, ReleaseSite.site b.serial⟩ :: log row (clock+1) rest
  | .action (.transfer a) :: rest => ⟨'T'.toNat, row, clock, a.kind⟩ :: log row clock rest
  | .write w :: rest => ⟨'W'.toNat, row, clock, w.1⟩ :: log row clock rest

def line (row : Nat) (events : List Event) (moves : List Sample) (c : Capture) : List Mark :=
  let steps := inject (labels c.writes) (schedule 0 events moves)
  let inside := steps.length - (events.length - c.finish)
  [⟨'B'.toNat, row, c.start, 0⟩, ⟨'S'.toNat, row, c.start, 0⟩] ++
    log row 0 (steps.take inside) ++ [⟨'E'.toNat, row, c.finish, 0⟩] ++
    log row c.finish (steps.drop inside)

def trace (calls : Groups) (stop : List Event) (moves : List (List Sample))
    (headers : List Capture) : List Mark :=
  ((calls.zip (moves.zip headers)).zipIdx.flatMap fun ((es, data, c), i) =>
    line (i+1) es data c) ++ log (calls.length+1) 0 (stop.map fun e => .action (.event e))

-- Predict the portable order from the plans and the normalized allocation
-- ledger, without the raw logs, transfer addresses or table observations.
def planned : List Capture :=
  (HeaderPlan.plan.zip (ArenaRecord.calls.zip HeaderTrace.callers)).map fun (e, es, k) =>
    ⟨0, e.tick, [], HeaderTrace.expected e 0 0 none, es.length-k, []⟩

def moves : List (List Sample) :=
  TransferPlan.plan.map (List.map fun a => ⟨a.kind, a.tick, 0, 0, 0, [], []⟩)

def expected := trace ArenaRecord.calls ArenaRecord.finalDrops moves planned

def count (tag : Nat) := (expected.filter fun x => x.tag == tag).length
def words (site : Nat) := (expected.filter fun x => x.tag == 'W'.toNat && x.site == site).length

theorem inventory :
    planned.length = 35 ∧ moves.length = 35 ∧ expected.length = 242 ∧
    count 'B'.toNat = 35 ∧ count 'S'.toNat = 35 ∧ count 'E'.toNat = 35 ∧
    count 'F'.toNat = 50 ∧ count 'T'.toNat = 45 ∧ count 'W'.toNat = 42 ∧
    words 0 = 7 ∧ words 1 = 15 ∧ words 2 = 10 ∧ words 3 = 10 := by
  decide +kernel

-- The two fields share a clock and a transfer ordinal. Exchanging
-- them preserves every summary count.
theorem tied :
    (expected.filter fun x => x.row == 10 && x.tick == 3) =
      [⟨'W'.toNat,10,3,0⟩, ⟨'W'.toNat,10,3,1⟩, ⟨'T'.toNat,10,3,1⟩,
       ⟨'W'.toNat,10,3,2⟩, ⟨'E'.toNat,10,3,0⟩] := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``ordinals
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``tied

end NativeProof.HeaderOrder
