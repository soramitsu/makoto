import LinkedFlowProof
import ResidualPublicationCall

/-! Connect fetched program counters to the byte-level contract. -/
namespace NiuePay.A64.Residual.Fetch
open NiuePay.Batch Adaptive Bytes Arguments
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

private theorem noCut (pc : Nat) (h : Head) (atCut : cut pc = some h) :
    fetch false pc = none := by simp [fetch, atCut]

private theorem noVector : fetch false 171 = none := by rfl
private theorem vectorCut : cut 171 = none := by rfl

-- Both the word and successor PCs are forced by the image. Unreachable
-- arms must also denote the same functions. No branch oracle is needed.
theorem unique {b : Bool} {pc : Nat} {f g : Handler}
    (a : Flow b pc f) (c : Flow b pc g) : f = g := by
  induction a generalizing g <;> cases c <;>
    grind [noCut, noVector, vectorCut]


/-- A handler table justified exclusively by linked instruction fetches. -/
structure Program where
  start : Handler
  slow : Handler
  fast : Handler
  both : Handler
  init : Flow true 0 start
  a : Flow true 84 slow
  b : Flow true 761 fast
  c : Flow true 805 both

def measured : Program :=
  ⟨_, _, _, _, entry, checked, regular, mixed⟩

theorem only (p : Program) : p = measured := by
  rcases p with ⟨s,t,u,v,hs,ht,hu,hv⟩
  have ds := unique hs entry
  have dt := unique ht checked
  have du := unique hu regular
  have dv := unique hv mixed
  subst s t u v
  rfl

def dispatch (p : Program) (h : Head) (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    Stores.Result :=
  let state : Publication.LogState := ⟨Physical.resume h d,[]⟩
  match h with
  | .checked => p.slow ⟨.checked,n,s,i,r,0⟩ state
  | .regular => p.fast (Physical.fast n s i r) state
  | .mixed => p.both (Physical.fast n s i r) state

def iterate (p : Program) (n : Lengths) (s : Totals) (load : Nat → Option Row) :
    Nat → Stores.Result → Option (Outcome Totals × Stores.Log)
  | _, none => none
  | _, some (.done out, log) => some (out, log)
  | 0, some (.loop .., _) => none
  | fuel+1, some (.loop h i d, log) => do
    let r ← load i.toNat
    let (state, events) ← dispatch p h n s d i r
    iterate p n s load fuel (some (state, log ++ events))

private theorem steps (n : Lengths) (s : Totals) (load : Nat → Option Row)
    (fuel : Nat) (current : Stores.Result) :
    iterate measured n s load fuel current = Publication.walk n s load fuel current := by
  induction fuel generalizing current with
  | zero =>
    cases current with
    | none => rfl
    | some pair => rcases pair with ⟨st,_⟩; cases st <;> rfl
  | succ fuel ih =>
    rcases current with _ | ⟨state, log⟩
    · rfl
    cases state with
    | done => rfl
    | loop h i d =>
      have same (r : Row) : dispatch measured h n s d i r = Publication.row h n s d i r := by
        cases h <;> rfl
      simp only [iterate, Publication.walk, same]
      cases load i.toNat with
      | none => rfl
      | some r =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases Publication.row h n s d i r with
        | none => simp only [Option.bind_none, Option.map_none, Publication.walk]
        | some pair => exact ih (some (pair.1, log ++ pair.2))

def count (n : Lengths) (m : Memory) (b : Bases) : Option Word :=
  if n.valid ∧ 1024 ≤ n.kind.toNat then
    Selector.ISA.run ((Mach.batchWords.drop 171).take 578) (kinds m b)
  else some 0

def call (p : Program) (m : Memory) (x : Registers) (sp : Word) : Option Stores.ResultBytes := do
  let a ← decode m x sp
  let s ← Stores.readTotals m (x 0)
  let n := a.lengths
  let x8 ← count n m a.bases
  let first := p.start ⟨.entry,n,s,0,⟨0,0,0,0,0,0,0,0⟩,x8⟩ ⟨Physical.call,[]⟩
  let (out, log) ← iterate p n s (read m a.bases) n.kind.toNat first
  return ⟨out, log, Stores.flush m (x 0) log⟩

theorem callEq (p : Program) (m : Memory) (x : Registers) (sp : Word) :
    call p m x sp = Publication.call m x sp := by
  rw [only p]
  unfold call count Publication.call Publication.execute Publication.run Execution.sample
  simp only [vectorWords, steps, Option.bind_eq_bind, Option.bind_assoc]
  rfl

theorem linked (p : Program) {m : Memory} {x : Registers} {sp last : Word} {a : Inputs}
    {s : Totals} {data : Data} (abi : Convention m x sp last a)
    (layout : Stores.Layout m (x 0) sp s a.bases a.lengths data) :
    ∃ result : Stores.ResultBytes,
      call p m x sp = some result ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) a.lengths s data =
        some result.out ∧
      BatchPost a.lengths s (AdaptiveBatch.rows data 0 a.lengths.kind.toNat) result.out ∧
      Stores.Published m (x 0) sp a.bases a.lengths data result ∧
      decode result.after x sp = some a := by
  rw [callEq]
  exact Publication.linked abi layout

#print axioms unique
#print axioms only
#print axioms callEq
#print axioms linked
end NiuePay.A64.Residual.Fetch
