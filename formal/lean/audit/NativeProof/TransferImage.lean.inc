import TransferRange

/-!
Replay only initialized 24-byte fields of the bucket allocations,
indexed by their actual addresses. No restart at a call boundary.
A local input supplies its own bytes. A bucket input must already be
present, including the whole old suffix before an overlapping shift.
Freed storage loses all cells, including the unobservable spare tail.
-/
namespace NativeProof.TransferImage
open TransferRange (Sample)
open Arena (Event)
open ArenaTrace (Groups)

abbrev Heap := List (Nat × Nat)

def expire (h : Heap) (e : Event) : Heap :=
  match e with
  | .grant _ => h
  | .free b => h.filter fun d => decide (d.1 < b.base ∨ b.base+b.size ≤ d.1)

def fetch (h : Heap) (p : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (h.lookup p = some x) && fetch h (p+24) xs

def install (h : Heap) (p : Nat) : List Nat → Heap
  | [] => h
  | x :: xs => install ((p,x) :: h) (p+24) xs

def localSource (a : Sample) := a.kind == 1 || a.kind == 2
def localResult (a : Sample) := a.kind == 3 || a.kind == 5

def effect (h : Heap) (a : Sample) : Option Heap :=
  if a.output = a.input ∧ a.width = a.input.length*24 ∧
      (localSource a = true ∨ fetch h a.src a.input = true) then
    some (if localResult a then h else install h a.dst a.output)
  else none

def call (h : Heap) (tick : Nat) (es : List Event) : List Sample → Option Heap
  | [] => some (es.foldl expire h)
  | a :: rest => do
    guard (tick ≤ a.tick ∧ a.tick ≤ tick + es.length)
    let earlier := es.take (a.tick - tick)
    let next ← effect (earlier.foldl expire h) a
    call next a.tick (es.drop (a.tick - tick)) rest

def run (h : Heap) : Groups → List (List Sample) → Option (Heap × List Heap)
  | [], [] => some (h, [])
  | es :: calls, data :: samples => do
    let next ← call h 0 es data
    let (last, history) ← run next calls samples
    return (last, next :: history)
  | _, _ => none

-- Use only the addresses of the independent post-call observations
-- for the reads. Missing fields do not decode as an empty descriptor.
def read (h : Heap) (cells : List ArenaFields.Sample) :=
  cells.map fun z => h.lookup z.1

abbrev Agrees (history : List Heap) (snapshots : List (List ArenaFields.Sample)) :=
  history.length = snapshots.length ∧
  ∀ z ∈ history.zip snapshots, read z.1 z.2 = z.2.map (fun c => some c.2)

def check (calls : Groups) (stop : List Event) (data : List (List Sample))
    (snapshots : List (List ArenaFields.Sample)) : Bool :=
  match run [] calls data with
  | some (last, history) => decide (Agrees history snapshots ∧ stop.foldl expire last = [])
  | none => false

variable {h next : Heap} {p q : Nat} {xs : List Nat} {a : Sample}

theorem source (ok : fetch h p xs = true) (i : Nat) (x : Nat) (atCell : xs[i]? = some x) :
    h.lookup (p+i*24) = some x := by
  induction xs generalizing p i with
  | nil => simp at atCell
  | cons v vs ih =>
    rw [fetch, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases i with
    | zero =>
      cases Option.some.inj atCell
      simpa using ok.1
    | succ i =>
      rw [show p + (i+1)*24 = p+24 + i*24 by omega]
      exact ih ok.2 i atCell

theorem outside (other : q < p ∨ p+xs.length*24 ≤ q) :
    (install h p xs).lookup q = h.lookup q := by
  induction xs generalizing h p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at other
    have ne : q ≠ p := by omega
    rw [install, ih (by omega)]
    have cmp : (q == p) = false := by
      cases e : (q == p) with
      | true => exact (ne (eq_of_beq e)).elim
      | false => rfl
    simp [List.lookup, cmp]

theorem written (i : Nat) (x : Nat) (atCell : xs[i]? = some x) :
    (install h p xs).lookup (p+i*24) = some x := by
  induction xs generalizing h p i with
  | nil => simp at atCell
  | cons v vs ih =>
    rw [install]
    cases i with
    | zero =>
      cases Option.some.inj atCell
      rw [outside (by omega)]
      simp
    | succ i =>
      rw [show p + (i+1)*24 = p+24 + i*24 by omega]
      exact ih i atCell

theorem transfer (ok : effect h a = some next) :
    (localSource a = false → ∀ i x, a.input[i]? = some x → h.lookup (a.src+i*24) = some x) ∧
    (localResult a = false → ∀ i x, a.input[i]? = some x → next.lookup (a.dst+i*24) = some x) ∧
    (∀ addr, addr < a.dst ∨ a.dst+a.width ≤ addr → next.lookup addr = h.lookup addr) := by
  unfold effect at ok
  split at ok
  · rename_i valid
    obtain ⟨same, width, prior⟩ := valid
    cases Option.some.inj ok
    refine ⟨?_, ?_, ?_⟩
    · intro heap
      exact source (prior.resolve_left (by simp [heap]))
    · intro heap i x hit
      rw [if_neg (by simp [heap]), same]
      exact written i x hit
    · intro addr other
      split
      · rfl
      · rw [same]
        exact outside (by rw [← width]; exact other)
  · contradiction

variable {calls : Groups} {stop : List Event} {data : List (List Sample)}
  {snapshots : List (List ArenaFields.Sample)}

def Verified (calls : Groups) (stop : List Event) (data : List (List Sample))
    (snapshots : List (List ArenaFields.Sample)) : Prop :=
  ∃ last history, run [] calls data = some (last, history) ∧
    history.length = snapshots.length ∧ stop.foldl expire last = [] ∧
    ∀ (i : Nat) (fields : List ArenaFields.Sample), snapshots[i]? = some fields →
      ∃ image, history[i]? = some image ∧
        ∀ v ∈ fields, image.lookup v.1 = some v.2

theorem verify (ok : check calls stop data snapshots = true) :
    Verified calls stop data snapshots := by
  cases ran : run [] calls data with
  | none => simp [check, ran] at ok
  | some result =>
    obtain ⟨last, history⟩ := result
    simp only [check, ran, decide_eq_true_eq] at ok
    obtain ⟨⟨length, all⟩, free⟩ := ok
    refine ⟨last, history, ran, length, free, ?_⟩
    intro i fields here
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp here
    have inside : i < history.length := length.symm ▸ lt
    have both : i < (history.zip snapshots).length := by rw [List.length_zip]; omega
    have paired := all _ (List.getElem_mem both)
    rw [List.getElem_zip, eq] at paired
    refine ⟨_, List.getElem?_eq_getElem inside, ?_⟩
    intro v mem
    obtain ⟨j, valid, hv⟩ := List.mem_iff_getElem.mp mem
    have item := congrArg (fun xs : List (Option Nat) => xs[j]?) paired
    simpa only [read, List.getElem?_map, List.getElem?_eq_getElem valid, Option.map_some,
      hv, Option.some.injEq] using item

private def overlap : Sample := ⟨4, 0, 560, 512, 96, [3,4,5,6], [3,4,5,6]⟩
private def start := install [] 512 [1,2,3,4,5,6]

theorem controls :
    (effect start overlap).map (fun h => fetch h 512 [3,4,5,6]) = some true ∧
    effect [] overlap = none ∧
    effect start {overlap with output := [3,4,3,4]} = none ∧
    effect (expire start (.free ⟨1, 512, 144⟩)) overlap = none ∧
    check [[]] [] [[]] [[(512,0)]] = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``source
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``written
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.TransferImage
