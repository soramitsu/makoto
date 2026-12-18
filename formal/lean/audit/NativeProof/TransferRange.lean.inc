import TransferPlan
import TransferBytes
import ArenaFields
import PlainTrace

/-!
Check the exact operands of one transfer between two allocation events.
A zero-width move still has a source and a destination. The source may
point just beyond the allocation, but no access is admitted there.
Other transfers must use disjoint regions, even when the bytes agree.
-/
namespace NativeProof.TransferRange
open Arena (State Good Block)
open TransferPlan (Op)
open TransferBytes (Memory Holds Copied Written)

structure Sample where
  kind : Nat
  tick : Nat
  src : Nat
  dst : Nat
  width : Nat
  input : List Nat
  output : List Nat
  deriving DecidableEq, Repr

abbrev Port (s : State) (id off addr n : Nat) :=
  0 < addr ∧ addr % 8 = 0 ∧ addr < 2^64 ∧ addr+n ≤ 2^64 ∧
  if id = 0 then off = 0 ∧ 0 < n ∧ PlainTrace.Stack s addr n
  else ∃ b ∈ s.live, b.serial = id ∧ addr = b.base+off ∧ off+n ≤ b.size

abbrev Fields (s : State) (ids words : List Nat) :=
  ids.length = words.length ∧
  ∀ z ∈ ids.zip words, z.2 < 2^192 ∧ ArenaFields.Referent s z.1 z.2

abbrev Matches (s : State) (op : Op) (a : Sample) :=
  a.kind = op.kind ∧ a.tick = op.tick ∧
  a.width = a.input.length * 24 ∧ a.output = a.input ∧
  Port s op.src op.srcOff a.src a.width ∧ Port s op.dst op.dstOff a.dst a.width ∧
  (if op.kind = 4 then op.src ≠ 0 ∧ op.src = op.dst ∧ a.src = a.dst + 48
   else a.src+a.width ≤ a.dst ∨ a.dst+a.width ≤ a.src) ∧
  Fields s op.owners a.input

def test (s : State) (op : Op) (a : Sample) := decide (Matches s op a)

def Owned (s : State) (id off addr n : Nat) : Prop :=
  if id = 0 then PlainTrace.Stack s addr n
  else ∃ b ∈ s.live, b.serial = id ∧ addr = b.base + off ∧ off + n ≤ b.size ∧
    (0 < n → ArenaLifetime.access s b off n = some addr) ∧
    ∀ j, j < n → Arena.Contains b (addr+j) ∧
      ∀ c ∈ s.live, Arena.Contains c (addr+j) → c = b

theorem owned {s : State} {id off addr n : Nat} (ok : Good s) (bound : Port s id off addr n) :
    Owned s id off addr n := by
  have info := bound.2.2.2.2
  unfold Owned
  by_cases h : id = 0
  · rw [if_pos h] at info ⊢
    exact info.2.2
  rw [if_neg h] at info ⊢
  obtain ⟨b, live, serial, eq, fits⟩ := info
  refine ⟨b, live, serial, eq, fits, ?_, ?_⟩
  · intro positive
    simp [ArenaLifetime.access, live, positive, fits, eq]
  · intro j lt
    have inside : Arena.Contains b (addr+j) := by unfold Arena.Contains; omega
    exact ⟨inside, fun _ hc other => Arena.unique ok hc live other inside⟩

structure Safe (s : State) (op : Op) (a : Sample) : Prop where
  checked : Matches s op a
  fromLive : Owned s op.src op.srcOff a.src a.width
  toLive : Owned s op.dst op.dstOff a.dst a.width
  size : a.width = op.owners.length * 24
  referents : ∀ (i p : Nat), op.owners[i]? = some p →
    ∃ bits, a.input[i]? = some bits ∧ a.output[i]? = some bits ∧
      bits < 2^192 ∧ ArenaFields.Referent s p bits
  witness : ∃ h : Memory, Holds h a.src a.input
  effect : ∀ h : Memory, Holds h a.src a.input → Copied h a.dst a.src a.width a.output
  store : ∀ h : Memory, Written h a.dst a.width a.output
  empty : a.width = 0 → ∀ h, TransferBytes.move h a.dst a.src a.width = h

theorem safe {s : State} {op : Op} {a : Sample}
    (ok : Good s) (valid : test s op a = true) : Safe s op a := by
  have data := of_decide_eq_true valid
  obtain ⟨_, _, size, same, src, dst, _, len, all⟩ := data
  refine ⟨of_decide_eq_true valid, owned ok src, owned ok dst, by rw [size, len], ?_, ?_,
    fun _ before => TransferBytes.transfer before size same,
    fun _ => TransferBytes.store size same, ?_⟩
  · intro i p selected
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp selected
    have enough : i < a.input.length := len ▸ lt
    have both : i < (op.owners.zip a.input).length := by rw [List.length_zip]; omega
    have paired := all _ (List.getElem_mem both)
    rw [List.getElem_zip, eq] at paired
    exact ⟨_, List.getElem?_eq_getElem enough, by rw [same, List.getElem?_eq_getElem enough], paired⟩
  · exact ⟨_, (TransferBytes.installed (fun _ => none) a.src (TransferBytes.bytes a.input)).1⟩
  · intro zero h
    rw [zero]
    exact (TransferBytes.zero h a.dst a.src).1

private def fixture : State := ⟨4, [⟨4, 1024, 144⟩, ⟨3, 512, 48⟩]⟩
private def shiftOp : Op := ⟨4, 1, 4, 48, 4, 0, [0,0,0,0]⟩
private def shiftData : Sample := ⟨4, 1, 1072, 1024, 96, [0,0,0,0], [0,0,0,0]⟩
private def tailOp : Op := ⟨4, 0, 3, 48, 3, 0, []⟩
private def tailData : Sample := ⟨4, 0, 560, 512, 0, [], []⟩

theorem controls :
    test fixture shiftOp shiftData = true ∧
    test fixture {shiftOp with kind := 0} {shiftData with kind := 0} = false ∧
    test fixture shiftOp {shiftData with output := [0,1,0,0]} = false ∧
    test fixture shiftOp {shiftData with tick := 2} = false ∧
    test fixture shiftOp {shiftData with src := 1120} = false ∧
    test fixture tailOp tailData = true ∧
    test fixture tailOp {tailData with src := 512} = false ∧
    test fixture {tailOp with srcOff := 96, dstOff := 48}
      {tailData with src := 608, dst := 560} = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``owned
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``controls

end NativeProof.TransferRange
