import LocalWireTransfer
import LocalOperands

/-!
Fill the predicate stream with the ordered probe and comparison
operands from the generated search in this process. The query object
in the caller is a different address from its by-value copy.
-/
namespace NativeProof.LocalWireLookup
open LocalWire (Row Rows Matched codes good)
open LocalWire.Atom (tag num)
open LocalWireTransfer (record)
open LocalCaller (Observation)
open LocalOperands (Pair)
open PlainTrace (Frame Cell)
open LocalPredicateOrder (Item)
open LocalTimeline (bit)

def vector (addr : Nat) (c : Cell) := [num addr, num c.ptr, num c.len, num c.cap]

def operands (f : Frame) (pair : Pair) : Item → Option Row
  | .ordinary .key =>
    let p := pair.2
    some (num p.entry :: (vector p.key.addr p.key ++ pair.1.2.1.map num))
  | .ordinary .compare =>
    (LocalOperands.emit f pair).map fun (p,q,w,c) => [num p, num q, num w, num c]
  | .test (_,_,i,site,n,w,b) => some [num i, num site, num n, num w, num b]
  | _ => none

def candidate (n t : Nat) (f : Frame) (pair : Pair) : Option Rows :=
  (LocalPredicateOrder.probe n t f.query.len pair.1).mapM fun e => do
    return record (LocalPhase.tag e) n t (← operands f pair e)

def call (n t : Nat) (o : Observation) (f : Frame) (xs : LocalPorts.Samples) : Option Rows := do
  let key ← xs.head?
  guard (key.site == 1 && key.tick == t && f.query.len == o.steps.length &&
         o.probes.length == (LocalOperands.probes f).length)
  let q := record 81 n t (vector key.addr f.query)
  let hashes := o.steps.zipIdx.map fun ((b,s),i) =>
    record 72 n t [num i, num (f.query.ptr+i), num b, num s]
  let bucket := record 66 n t (vector f.selected.addr f.selected)
  let probes ← (LocalOperands.aligned o f).mapM (candidate n t f)
  let last := record 69 n t ([o.slot,o.len,o.cap,o.stop,bit o.hit,bit o.grows,o.target].map num)
  return [q] ++ hashes ++ [bucket] ++ probes.flatten ++ [last]

def walk (n : Nat) : List Observation → List LocalPlan.Row → List Frame →
    List LocalPorts.Samples → Option Rows
  | [], [], [], [] => some []
  | o :: os, r :: rs, f :: fs, xs :: other => do
    let row ← call n r.start o f xs
    return row ++ (← walk (n+1) os rs fs other)
  | _, _, _, _ => none

def lookup := walk 1 LocalCaller.plan LocalPlan.plan

def marker : Row → Option (Nat × Nat × Nat)
  | .tag b :: .num r :: .num t :: _ => some (r,t,b)
  | _ => none

def expected := LocalPhase.expected.zipIdx.flatMap fun (ps,i) =>
  ps.map fun (_,t,b) => some (i+1,t,b)

-- Preserve all positions including the C comparison before its P result.
def paired (rs : Rows) : Bool := rs.map marker == expected

theorem tagged {rs : Rows} (ok : paired rs = true) :
    rs.map marker = expected ∧ rs.length = 379 := by
  have eq : rs.map marker = expected := beq_iff_eq.mp ok
  exact ⟨eq, by rw [← List.length_map (f := marker), eq]; decide +kernel⟩

def check (ns : List Nat) (bound : Rows → Bool) : Option Rows → Bool
  | none => false
  | some rs => bound rs && good rs && ns == codes rs

def Verified (ns : List Nat) (bound : Rows → Bool) (result : Option Rows) : Prop :=
  ∃ rs, result = some rs ∧ bound rs = true ∧ Matched ns rs

theorem verify {ns : List Nat} {bound : Rows → Bool} {result : Option Rows}
    (accepted : check ns bound result = true) : Verified ns bound result := by
  cases result with
  | none => contradiction
  | some rs =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at accepted
    exact ⟨rs, rfl, accepted.1.1, LocalWire.verify accepted.1.2 accepted.2⟩

theorem changed {ns ms : List Nat} {bound : Rows → Bool} {result : Option Rows}
    (seen : Verified ns bound result) (different : LocalWire.bytes ms ≠ LocalWire.bytes ns) :
    check ms bound result = false := by
  cases h : check ms bound result with
  | false => rfl
  | true =>
    obtain ⟨rs, rfl, _, ok⟩ := seen
    obtain ⟨_, eq, _, changed⟩ := verify h
    cases eq
    exact (LocalWire.changed ok different changed).elim

def fromShared : Row → Option (Nat × Nat × Nat)
  | [.tag 85, .num r, .num t, .tag b] => some (r,t,b)
  | _ => none

def complete (rs : Rows) :=
  rs.length == 1523 && (rs.filterMap fromShared).map some == expected

theorem joined {ms rs : Rows} (all : complete ms = true) (ok : paired rs = true) :
    ms.length = 1523 ∧ rs.length = 379 ∧
    (ms.filterMap fromShared).map some = rs.map marker := by
  obtain ⟨tags, count⟩ := tagged ok
  simp only [complete, Bool.and_eq_true, beq_iff_eq] at all
  exact ⟨all.1,count,all.2.trans tags.symm⟩

run_cmd do
  checkNativeProofAxioms ``tagged
  checkNativeProofAxioms ``joined
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``changed

end NativeProof.LocalWireLookup
