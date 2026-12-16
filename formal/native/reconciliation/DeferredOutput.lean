import DeferredLinked
import DeferredStoreRun

/-!
Recover the returning segment by following the same cuts and row
addresses as the batch executor. The model projects away private
stack traffic. No store to the record is permitted at a continuing
cut. Replay the returning segment's stores, in instruction order.
-/
namespace NiuePay.A64.Deferred.Output
open NiuePay.Batch
open Bytes (Memory Call)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

structure Segment where
  pc : Nat
  cpu : CPU
  row : Option Row

def start (s : Totals) : Segment := ⟨0, abi s, none⟩

def rowPath (s : Totals) (b : Bool) (i : Word) (d : Totals) (r : Row) : Segment :=
  if b then ⟨76, atHead true (reserve s) d i (-(s.p + d.m) - i), some r⟩
  else ⟨130, atHead false (reserve d) d i 0, some r⟩

def evaluate (n : Lengths) (p : Segment) : Option Stop :=
  run code n p.row 128 p.pc p.cpu

def cut (n : Lengths) (p : Segment) := (evaluate n p).map Stop.cut

private theorem rowCut (n : Lengths) (s : Totals) (b : Bool) (i : Word) (d : Totals) (r : Row) :
    cut n (rowPath s b i d r) = if b then Linked.fast n s d i r else Linked.slow n d i r := by
  cases b <;> rfl

/-- Recover a candidate final path. Exhausting fuel before a return
cannot yield a record since replay rejects a continuing cut. -/
def lastPath (n : Lengths) (s : Totals) (read : Nat → Option Row) :
    Nat → Segment → Option Segment
  | 0, p => some p
  | fuel+1, p =>
    match cut n p with
    | some (.loop b i d) => (read i.toNat).bind fun r =>
        lastPath n s read fuel (rowPath s b i d r)
    | _ => some p

variable {x : Call} {m : Memory} {n : Lengths} {s : Totals} {out : Outcome Totals}

private theorem done {p : Segment} (h : cut n p = some (.done out)) :
    evaluate n p = some (.done out) := by
  unfold cut at h
  cases eval : evaluate n p with
  | none => rw [eval] at h; contradiction
  | some t =>
    rw [eval, Option.map_some] at h
    cases t <;> simp [Stop.cut] at h
    rw [h]

theorem reached {p : Segment} {fuel : Nat} {read : Nat → Option Row}
    (rep : Stores.Represents m x n p.cpu)
    (actual : walk Linked.fast Linked.slow n s read fuel (cut n p) = some out) :
    ∃ q, lastPath n s read fuel p = some q ∧ Stores.Represents m x n q.cpu ∧
      evaluate n q = some (.done out) := by
  induction fuel generalizing p with
  | zero =>
    cases h : cut n p with
    | none => rw [h, walk] at actual; contradiction
    | some c =>
      cases c with
      | loop => rw [h, walk] at actual; contradiction
      | done t =>
        rw [h, walk] at actual
        cases Option.some.inj actual
        exact ⟨p, rfl, rep, done h⟩
  | succ fuel ih =>
    rw [lastPath]
    cases h : cut n p with
    | none => rw [h, walk] at actual; contradiction
    | some c =>
      cases c with
      | done t =>
        rw [h, walk] at actual
        cases Option.some.inj actual
        exact ⟨p, rfl, rep, done h⟩
      | loop b i d =>
        rw [h, walk] at actual
        cases hr : read i.toNat with
        | none => rw [hr] at actual; contradiction
        | some r =>
          rw [hr] at actual
          have next : Stores.Represents m x n (rowPath s b i d r).cpu := by
            cases b <;> exact Stores.atLoop _ _ _ _ _ _ _ _
          simp only [hr, Option.bind_some]
          exact ih next (by rw [rowCut]; exact actual)

def writeback (n : Lengths) (s : Totals) (read : Nat → Option Row)
    (x : Call) (m : Memory) (unknown : Nat → Nat → Word) : Option Memory := do
  let p ← lastPath n s read n.kind.toNat (start s)
  StoreRun.replay n p.row x unknown 128 p.pc p.cpu m

theorem stored {read : Nat → Option Row} (region : Stores.Region x) (opening : Bytes.Opening m x s)
    (actual : walk Linked.fast Linked.slow n s read n.kind.toNat (Linked.entry n s) = some out)
    (unknown : Nat → Nat → Word) :
    ∃ post, writeback n s read x m unknown = some post ∧
      Bytes.readOpening post x = some out.totals ∧ Stores.Outside m post x 0 96 := by
  obtain ⟨p, last, rep, finish⟩ := reached (p := start s) (s := s) (read := read)
    (fuel := n.kind.toNat) (Stores.initial opening n) actual
  rw [writeback, last]
  exact StoreRun.returned region rep finish unknown

theorem batch {v : Bytes.Slice} (view : Bytes.View m x v) (opening : Bytes.Opening m x s)
    (snap : Nat → Memory) (writes : ∀ j, j < v.count.toNat → Bytes.Writes m (snap j) x)
    (unknown : Nat → Nat → Word) :
    let n := Bytes.lengths v.count
    ∃ out post, Bytes.run Linked.entry Linked.fast Linked.slow m x s snap = some out ∧
      writeback n s (fun j => Bytes.fetch (snap j) x j) x m unknown = some post ∧
      Bytes.readOpening post x = some out.totals ∧ Stores.Outside m post x 0 96 ∧
      BatchPost n s v.selected out ∧ (roomLoop step n s v.selected).returns .entry out := by
  obtain ⟨out, actual, same, post⟩ := Linked.bytes view s opening snap writes
  let read := fun j => Bytes.fetch (snap j) x j
  have rows : ∀ j, j < v.count.toNat → read j = v.selected[j]? :=
    fun j lt => Bytes.selectedRow (Bytes.afterWrites view (writes j lt)) j lt
  have walked := agreementRead Linked.entry Linked.fast Linked.slow Linked.start
    Linked.guarded Linked.checked (Bytes.lengths v.count) s v.selected (fun _ => Bytes.size view)
    read rows
  rw [← Linked.agreement _ _ _ (fun _ => Bytes.size view), same] at walked
  obtain ⟨mem, replay, visible, unchanged⟩ := stored view.record opening walked unknown
  exact ⟨out, mem, actual, replay, visible, unchanged, post⟩

#print axioms reached
#print axioms stored
#print axioms batch
end NiuePay.A64.Deferred.Output
