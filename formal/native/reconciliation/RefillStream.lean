import RefillDispatch
import BoundaryResult

/-!
Read the scratch bytes after each row, before any intervening call.
The interference function can replace all volatile inputs and inactive
bytes. It preserves the cache, live constants and X21 as required by
the caller. A list here denotes the producer trace, with no implied
allocation or read past the end of the trace.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200
attribute [local irreducible] step begin Retail.receipt Retail.generate

structure Calls where
  between : Nat → Generator.State → Slot → Generator.State × Slot
  preserves : ∀ k s b, Live s →
    Live (between k s b).1 ∧ (between k s b).1.x 21 = s.x 21

def quiet : Calls := ⟨fun _ s b => (s,b),fun _ _ _ h => ⟨h,rfl⟩⟩

structure Trace where
  state : Generator.State
  slot : Slot
  rows : List Row

def drive (calls : Calls) (p : Word) :
    Nat → Nat → Generator.State → Slot → Option Trace
  | 0, _, s, old => some ⟨s,old,[]⟩
  | n+1, k, s, old => do
    let (t,slot) ← step s old
    let row ← loadRow (view slot p) p
    let next := calls.between k t slot
    let tail ← drive calls p n (k+1) next.1 next.2
    return ⟨tail.state,tail.slot,row :: tail.rows⟩

-- Iterate the original receipt transition, including the conditional
-- fourth draw. Keep this recurrence independent of the register model.
private def advanceBy (next : Word → Word) : Nat → Word → Word
  | 0, x => x
  | n+1, x => advanceBy next n (next x)

private theorem advanceStep (next : Word → Word) (n : Nat) (x : Word) :
    advanceBy next (n+1) x = advanceBy next n (next x) := by
  rw [advanceBy]

def endSeed := advanceBy (fun y => (Retail.receipt y).2)
attribute [local irreducible] endSeed

private theorem seedStep (n : Nat) (x : Word) :
    endSeed (n+1) x = endSeed n (Retail.receipt x).2 := by
  unfold endSeed
  exact advanceStep (fun y => (Retail.receipt y).2) n x

variable {p : Word}

theorem sequence (fit : p.toNat + 160 < 2^64) (calls : Calls) (n k : Nat)
    {s : Generator.State} (h : Live s) (old : Slot) :
    ∃ t, drive calls p n k s old = some t ∧ Live t.state ∧
      t.state.x 21 = endSeed n (s.x 21) ∧
      t.rows = (Retail.generate n (s.x 21)).map project := by
  induction n generalizing s old k with
  | zero =>
    rw [drive,Retail.generate,endSeed]
    exact ⟨_,rfl,h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,slot,ran,live,seed,fields,_⟩ := iteration h old
    have row := projected fields p fit
    obtain ⟨ready,same⟩ := calls.preserves k u slot live
    obtain ⟨tail,took,next,last,rows⟩ := ih (k+1) ready (calls.between k u slot).2
    rw [same,seed] at last rows
    rw [drive,seedStep,Retail.generate,List.map_cons]
    refine ⟨⟨tail.state,tail.slot,project (Retail.receipt (s.x 21)).1 :: tail.rows⟩,
      ?_,next,last,congrArg (List.cons _) rows⟩
    simp only [ran,Option.bind_eq_bind,Option.bind_some,row,took]
    rfl

/-- No reset of the seed at a batch boundary, including a short tail. -/
theorem splitAt (left right : Nat) (seed : Word) :
    Retail.generate (left+right) seed =
      Retail.generate left seed ++ Retail.generate right (endSeed left seed) ∧
    endSeed (left+right) seed =
      endSeed right (endSeed left seed) := by
  induction left generalizing seed with
  | zero =>
    rw [Nat.zero_add,Retail.generate]
    unfold endSeed
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add,Retail.generate,Retail.generate,seedStep,seedStep]
    obtain ⟨rows,final⟩ := ih (Retail.receipt seed).2
    rw [rows,final,List.cons_append]
    exact ⟨rfl,rfl⟩

def observe (init body table : List Nat) (calls : Calls) (p : Word)
    (s : Generator.State) (old : Slot) (n : Nat) (seed : Word) := do
  if Code.accepts init body table then
    if n = 0 then return (seed,[])
    let t ← drive calls p n 0 (begin s seed) old
    return (t.state.x 21,t.rows)
  else none

theorem generated (fit : p.toNat + 160 < 2^64) (calls : Calls) (s : Generator.State)
    (old : Slot) (n : Nat) (seed : Word) :
    observe Code.initWords Code.bodyWords Code.constants calls p s old n seed =
      some (endSeed n seed,(Retail.generate n seed).map project) := by
  by_cases empty : n = 0
  · subst n
    simp only [observe,Code.accepted,if_true,Retail.generate,endSeed]
    rfl
  obtain ⟨ready,eq⟩ := prepared s seed
  obtain ⟨t,ran,_,last,rows⟩ := sequence fit calls n 0 ready old
  rw [eq] at last rows
  simp only [observe,Code.accepted,if_true,if_neg empty,ran,Option.bind_eq_bind,Option.bind_some,last,rows]
  rfl

#print axioms sequence
#print axioms splitAt
#print axioms generated
end NiuePay.A64.Deferred.Capture.Projection.Refill
