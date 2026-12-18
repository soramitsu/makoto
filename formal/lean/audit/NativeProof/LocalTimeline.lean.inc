import LocalLimitOrder
import LocalCallTrace

/-!
An address-free schedule for the whole direct-table log. Include the
clock on decisions as well as samples and transfers. The caller's
lookup supplies the selected length, first index and target capacity.
The owner bank supplies the capacity of a dropped vector.
-/
namespace NativeProof.LocalTimeline
open LocalPlan (Row)
open LocalCaller (Observation)
open LocalRoute (charge)

inductive Event where
  | outer (tag site : Nat)
  | sample (site : Nat)
  | branch (site taken : Nat)
  | test (site left right taken : Nat)
  deriving DecidableEq, Repr

abbrev Mark := Nat × Event
abbrev Line := List Mark
abbrev Rows := List Line

def bit (b : Bool) : Nat := if b then 1 else 0
def guardAt (t i : Nat) (b : Bool) : Mark := (t, .branch i (bit b))
def samples (t : Nat) (ns : List Nat) : Line := ns.map fun n => (t,.sample n)
def move (t i : Nat) : Mark := (t,.outer 'T'.toNat i)
def writeAt (t i : Nat) : Mark := (t,.outer 'W'.toNat i)
def freeAt (t i : Nat) : Mark := (t,.outer 'F'.toNat i)

def capacity (owner : Nat) := ((PayloadFixture.bank owner).getD []).length

def vector (t owner : Nat) : Line :=
  let n := capacity owner
  [(t,.sample 41), (t,.test 41 n 0 (bit (n != 0)))] ++
    if n = 0 then [] else [freeAt t 1]

def key (t owner : Nat) : Line := (t,.sample 40) :: vector t owner

def entry (t k v : Nat) : Line :=
  [(t,.sample 39)] ++ key t k ++ vector (t+charge k) v

-- A successful growth consumes an unlogged grant. A live old buffer
-- requires a copy and a release before the new capacity is installed.
def reserve (r : Row) (o : Observation) : Line :=
  if !o.grows || r.kind == 1 then []
  else (if o.cap = 0 then [] else [move (r.start+1) 0, freeAt (r.start+1) 0]) ++
       [writeAt r.ready 0]

def appendPath (r : Row) (o : Observation) : Line :=
  let t := r.ready
  let denied := r.kind == 1
  samples r.start [5,6,7] ++ reserve r o ++
    [writeAt t 1, (t,.sample 8), guardAt t 4 denied] ++
    (if denied then entry t r.key r.value else
      [(t,.test 28 o.len o.target (bit (decide (o.len ≥ o.target)))), move t 1, writeAt t 2]) ++
    [guardAt r.finish 5 denied, guardAt r.finish 6 denied]

def replacePath (r : Row) (o : Observation) : Line :=
  let t := r.start
  [(t,.test 31 o.stop o.len (bit (decide (o.stop < o.len))))] ++
    samples t [9,10] ++ [move t 5] ++ samples t [11,12] ++ [move t 2] ++
    samples t [13,14,15,16,17,18,19,20,21,22] ++ key t r.key

def erasePath (r : Row) (o : Observation) : Line :=
  let t := r.start
  [(t,.test 32 o.stop o.len (bit (decide (o.stop ≥ o.len)))),
    move t 3, (t,.sample 25), move t 4, writeAt t 3] ++
    samples t [26,27,28,29,30,31,32,33,34,35,36,37] ++
    entry t r.first 0 ++ samples r.finish [38]

def call (r : Row) (o : Observation) : Line :=
  let t := r.start
  let f := r.finish
  let remove := r.kind == 0 || r.kind == 4
  let last := if remove then f+charge r.key else f
  [(t,.outer 'B'.toNat 0), (t,.sample 1), (t,.sample 2), guardAt t 1 (!remove), (t,.sample 3)] ++
    (if remove then [] else samples t [4]) ++
    [(t,.outer 'S'.toNat 0), guardAt t (if remove then 3 else 2) o.hit] ++
    (if remove then (if o.hit then erasePath r o else [])
     else (if o.hit then replacePath r o else appendPath r o) ++
       [guardAt f 7 o.hit] ++ (if o.hit then samples f [23] else []) ++ [guardAt f 8 (r.kind != 1)]) ++
    [guardAt f 9 o.hit] ++ (if o.hit then samples f [24] else []) ++
    [(f,.outer 'E'.toNat 0), guardAt f 10 remove] ++
    (if remove then key f r.key else []) ++ [guardAt last 11 o.hit] ++
    if o.hit then vector last r.prior else []

def direct := List.zipWith call LocalPlan.plan LocalCaller.plan
def cleanup : Line := (List.range ArenaRecord.finalDrops.length).map fun t => freeAt t 1
def schedule : Rows := direct ++ [cleanup]

def outer (row : Nat) (m : Mark) : Option HeaderOrder.Mark :=
  match m.2 with
  | .outer tag i => some ⟨tag,row,m.1,i⟩
  | _ => none

def transferLog (rows : Rows) :=
  rows.zipIdx.flatMap fun (xs,i) => xs.filterMap (outer (i+1))

def project (m : Mark) : Option LocalLimitOrder.Event :=
  match m.2 with
  | .outer .. => none
  | .sample i => some (0,i)
  | .branch i b | .test i _ _ b => some (i,b)

def probe (m : Mark) : Option LocalCapacity.Probe :=
  match m.2 with
  | .test i a b result => some (if i = 41 then (i,m.1,a,result) else (i,a,b,result))
  | _ => none

def locals (xs : Rows) := xs.map (List.filterMap project)
def tests (xs : Rows) := xs.map (List.filterMap probe)

theorem counts :
    direct.length = 35 ∧ direct.flatten.length = 1140 ∧ cleanup.length = 4 ∧
    schedule.flatten.length = 1144 := by decide +kernel

theorem headers : transferLog schedule = HeaderOrder.expected := by decide +kernel

theorem ordered : LocalLimitOrder.Verified (locals direct) (tests direct) :=
  LocalLimitOrder.verify (by decide +kernel)

theorem bounds :
    (tests direct).map (List.filter (fun p => p.1 != 41)) = LocalLimits.plan := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``headers
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``bounds

end NativeProof.LocalTimeline
