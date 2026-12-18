import ResidualBytes

/-!
Observe the source registers before each STR or STP through X0, in
program order. The scalar interpreters still perform each instruction,
including the original write into their output bank. The independent
log below is projected onto addresses only after all four cuts have been
checked against their original results.
-/
namespace NiuePay.A64.Residual.Stores
open NiuePay.Batch
set_option autoImplicit false

structure Store where
  slot : Nat
  value : Word

abbrev Log := List Store
abbrev Result := Option (Adaptive.Stop × Log)

structure Trace (α : Type) where
  cpu : α
  writes : Log := []

/-- Decode only the nonnegative scaled stores based at X0. Each slot
denotes eight bytes. Ignore SP-relative spills in this output projection.
The independent agreement checks prohibit a missing or repeated slot. -/
def observed (x : Bank) (w : Nat) : Log :=
  let first := w % 32
  if w &&& 0xffe003e0 = 0xa9000000 then
    let offset := w / 32768 % 64
    [⟨offset, x first⟩, ⟨offset + 1, x (w / 1024 % 32)⟩]
  else if w &&& 0xffc003e0 = 0xf9000000 then
    [⟨w / 1024 % 4096, x first⟩]
  else []

def follow {α : Type} (regs : α → Bank) (step : α → Nat → Option α)
    (s : Trace α) (w : Nat) : Option (Trace α) := do
  let t ← step s.cpu w
  return ⟨t, s.writes ++ observed (regs s.cpu) w⟩

def scan {α : Type} (regs : α → Bank) (step : α → Nat → Option α) :
    List Nat → Trace α → Option (Trace α)
  | [], s => some s
  | w :: ws, s => (follow regs step s w).bind (scan regs step ws)

def stop {α : Type} (finish : α → Option Adaptive.Stop) (s : Trace α) : Result :=
  (finish s.cpu).map fun out => (out, s.writes)

def firstWords (t : Totals) (count : Nat) : Log :=
  (List.range count).map fun j => ⟨j, Entry.opening t j⟩

def image (t : Totals) := firstWords t 12

def rowLog (stop : Adaptive.Stop) : Adaptive.Stop × Log :=
  match stop with
  | .loop .. => (stop, [])
  | .done out => (stop, image out.totals)

def entryLog (stop : Adaptive.Stop) : Adaptive.Stop × Log :=
  match stop with
  | .loop .. => (stop, [])
  | .done out => (stop, if out.code = 7 then [] else image out.totals)

end NiuePay.A64.Residual.Stores
