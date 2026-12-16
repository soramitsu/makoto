import DropCode
import DropMemory

/-!
Small-step semantics for the linked pair of drop routines. The two STP
and LDP pairs are modeled as slots in the private, disjoint stack area.
The caller provides a readable memory image for the node fields. Reads
and releases appear in program order and are checked against liveness
separately. The external free returns normally and may change all three
volatile registers relevant here. No other instruction uses a volatile
register besides those shown and X16 in the verified stub.
-/
namespace NativeProof.DropMachine
open DropCode DropMemory

structure Frame where
  r20 : Nat
  r19 : Nat
  link : Option (Nat × Nat)

structure Saved where
  sp : Nat
  r19 : Nat
  r20 : Nat
  fp : Nat
  stack : List Frame

structure Volatile where
  arg : Nat
  tmp : Nat
  lr : Nat

structure CPU where
  pc : Nat
  k : Saved
  v : Volatile
  low : Nat

structure World where
  mem : Memory
  clobber : CPU → Volatile

abbrev Outcome := CPU × List Event

-- The signed branch displacements have already been resolved by decode.
-- X30 is in the same slot coordinates as the PC. Passing slot 58 transfers
-- control to the binding checked by stubSlot.
def tick (w : World) (code : List Op) (s : CPU) : Option Outcome := do
  let k := s.k
  let v := s.v
  let next := s.pc + 1
  if s.pc = 58 then
    return (⟨v.lr, k, w.clobber s, s.low⟩, [.free v.arg])
  let op ← code[s.pc]?
  let proceed := fun pc k v => (CPU.mk pc k v s.low, ([] : List Event))
  let read := fun base offset width (write : Nat → CPU) => do
    let value ← load w.mem (base + offset) width
    return (write value, [Event.read base offset width value])
  match op with
  | .pushPair =>
    guard (32 ≤ k.sp)
    let stack := Frame.mk k.r20 k.r19 none :: k.stack
    return (⟨next, { k with sp := k.sp - 32, stack }, v, min s.low (k.sp - 32)⟩, [])
  | .saveLink =>
    let frame :: rest := k.stack | none
    let stack := { frame with link := some (k.fp, v.lr) } :: rest
    return proceed next { k with stack } v
  | .setFrame => return proceed next { k with fp := k.sp + 16 } v
  | .restoreLink =>
    let frame :: _ := k.stack | none
    let (fp, lr) ← frame.link
    return proceed next { k with fp } { v with lr }
  | .popPair =>
    let frame :: stack := k.stack | none
    return proceed next { k with sp := k.sp + 32, r20 := frame.r20, r19 := frame.r19, stack } v
  | .keepArg => return proceed next { k with r19 := v.arg } v
  | .passSaved => return proceed next k { v with arg := k.r19 }
  | .ret => return proceed v.lr k v
  | .call pc => return proceed pc k { v with lr := next }
  | .jump pc => return proceed pc k v
  | .zeroArg pc => return proceed (if v.arg = 0 then pc else next) k v
  | .zeroTmp pc => return proceed (if v.tmp = 0 then pc else next) k v
  | .zeroByte pc => return proceed (if v.tmp % 2^32 = 0 then pc else next) k v
  | .zeroSaved pc => return proceed (if k.r19 = 0 then pc else next) k v
  | .loadFirst offset =>
    read v.arg offset 8 fun x => ⟨next, k, { v with tmp := x }, s.low⟩
  | .loadCap offset =>
    read k.r19 offset 8 fun x => ⟨next, k, { v with tmp := x }, s.low⟩
  | .loadTag offset =>
    read k.r19 offset 1 fun x => ⟨next, k, { v with tmp := x }, s.low⟩
  | .loadPtr offset =>
    read k.r19 offset 8 fun x => ⟨next, k, { v with arg := x }, s.low⟩
  | .loadSaved offset =>
    read k.r19 offset 8 fun x => ⟨next, { k with r19 := x }, v, s.low⟩

def run (w : World) (code : List Op) (s : CPU) : Nat → Option Outcome
  | 0 => some (s, [])
  | n + 1 => do
    let (mid, first) ← tick w code s
    let (last, rest) ← run w code mid n
    return (last, first ++ rest)

def Reaches (w : World) (code : List Op) (s t : CPU) (es : List Event) :=
  ∃ n, run w code s n = some (t, es)

theorem join {w : World} {code : List Op} {s mid t : CPU} {xs ys : List Event}
    (first : Reaches w code s mid xs) (rest : Reaches w code mid t ys) :
    Reaches w code s t (xs ++ ys) := by
  obtain ⟨n, a⟩ := first
  obtain ⟨m, b⟩ := rest
  refine ⟨n + m, ?_⟩
  induction n generalizing s xs with
  | zero =>
    simp [run] at a
    obtain ⟨rfl, rfl⟩ := a
    simpa using b
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [run] at a ⊢
    cases advance : tick w code s with
    | none => simp [advance] at a
    | some pair =>
      obtain ⟨next, es⟩ := pair
      cases path : run w code next n with
      | none => simp [advance, path] at a
      | some pair =>
        obtain ⟨after, remaining⟩ := pair
        simp [advance, path] at a
        obtain ⟨rfl, rfl⟩ := a
        simp [ih path]

run_cmd checkNativeProofAxioms ``join

end NativeProof.DropMachine
