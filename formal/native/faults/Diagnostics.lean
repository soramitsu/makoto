import Std

/-! Arguments and destinations of Darwin ARM64 checked-fault calls.
The import model observes bytes passed to fwrite on stderr, then the exit
status. A successful return from fwrite may clobber every caller-saved register.
All addresses here are unslid. Darwin maps the image at a page-aligned slide. -/
namespace Norito.Native.Diagnostics

def bits (w lo n : Nat) := (w >>> lo) % 2^n

def relative (pc imm width scale : Nat) : Option Nat := do
  let offset : Int := if imm < 2^(width-1) then (imm : Int) else (imm : Int) - (2^width : Nat)
  let result := (pc : Int) + offset * (scale : Int)
  guard (0 ≤ result)
  return result.toNat

def page (pc w : Nat) := relative (pc / 4096 * 4096) (4 * bits w 5 19 + bits w 29 2) 21 4096

structure Render where
  stderrSlot : Nat
  bytes : Nat
  count : Nat
  writeTarget : Nat
  status : Nat
  exitTarget : Nat
  deriving DecidableEq, Repr

/-- Decode the ten words, including both call arguments and the unconditional
reload of W0 after the opaque returning call. fwrite's element size is one. -/
def decode (pc : Nat) (code : List Nat) : Option Render := do
  let [gp, slot, stream, cp, add, size, count, write, status, quit] := code | none
  guard (gp &&& 0x9f00001f == 0x90000008 && slot &&& 0xffc003ff == 0xf9400108 &&
    stream == 0xf9400103 && cp &&& 0x9f00001f == 0x90000000 &&
    add &&& 0xffc003ff == 0x91000000 && size == 0x52800021 &&
    count &&& 0xffe0001f == 0x52800002 && write &&& 0xfc000000 == 0x94000000 &&
    status &&& 0xffe0001f == 0x52800000 && quit &&& 0xfc000000 == 0x94000000)
  return ⟨(← page pc gp) + 8 * bits slot 10 12, (← page (pc+12) cp) + bits add 10 12,
    bits count 5 16, ← relative (pc+28) (bits write 0 26) 26 4, bits status 5 16,
    ← relative (pc+36) (bits quit 0 26) 26 4⟩

/-- Observable control classes over the complete set of external write/exit imports.
Other steps overapproximate local branches, internal calls, returns and pure libc calls. -/
inductive Op | ordinary | write | status | exit
  deriving DecidableEq

def classify (writes statuses exits : List Nat) (pc : Nat) : Op :=
  if pc ∈ writes then .write else if pc ∈ statuses then .status else
    if pc ∈ exits then .exit else .ordinary

inductive Outcome | returned | terminated
  deriving DecidableEq

/-- Finite executions record every call to fwrite on stderr. A returning fwrite
resumes at PC+4 regardless of its return value. Exit never returns. -/
inductive Trace (op : Nat → Op) : Nat → List Nat → Outcome → Prop
  | ret {pc} : op pc = .ordinary → Trace op pc [] .returned
  | stop {pc} : Trace op pc [] .terminated
  | step {pc next events result} : op pc = .ordinary → Trace op next events result → Trace op pc events result
  | status {pc events result} : op pc = .status → Trace op (pc+4) events result → Trace op pc events result
  | write {pc events result} : op pc = .write → Trace op (pc+4) events result → Trace op pc (pc::events) result

private theorem exitStops {op pc events result} (h : op pc = Op.exit)
    (t : Trace op pc events result) : events = [] ∧ result = .terminated := by
  cases t <;> simp_all

private theorem statusStops {op pc events result} (s : op pc = Op.status) (e : op (pc+4) = Op.exit)
    (t : Trace op pc events result) : events = [] ∧ result = .terminated := by
  cases t with
  | status _ next => exact exitStops e next
  | _ => simp_all

theorem terminalDiagnostic {op : Nat → Op}
    (paired : ∀ pc, op pc = .write → op (pc+4) = .status ∧ op (pc+8) = .exit)
    {pc events result} (t : Trace op pc events result) :
    events.length ≤ 1 ∧ (result = .returned → events = []) := by
  induction t with
  | ret _ | stop => simp
  | step _ _ ih | status _ _ ih => exact ih
  | write h next _ =>
    obtain ⟨s,e⟩ := paired _ h
    obtain ⟨rfl,rfl⟩ := statusStops s e next
    simp

theorem pairedFromTable (writes statuses exits : List Nat)
    (ok : writes.all (fun p => decide (classify writes statuses exits (p+4) = .status ∧
      classify writes statuses exits (p+8) = .exit)) = true) :
    ∀ pc, classify writes statuses exits pc = .write →
      classify writes statuses exits (pc+4) = .status ∧ classify writes statuses exits (pc+8) = .exit := by
  intro pc h
  have mem : pc ∈ writes := by
    by_cases m : pc ∈ writes
    · exact m
    · by_cases s : pc ∈ statuses <;> by_cases e : pc ∈ exits <;> simp [classify, m, s, e] at h
  exact of_decide_eq_true ((List.all_eq_true.mp ok) _ mem)

structure RotateGuard where
  limit : Nat
  high : Nat
  zero : Nat
  deriving DecidableEq, Repr

/-- Save FP/LR on the private stack, compare W1 to a width, branch unsigned
higher-or-same, then independently branch on W1 being zero. -/
def guards (pc : Nat) (code : List Nat) : Option RotateGuard := do
  let [save, fp, cmp, hs, cbz] := code | none
  guard (save == 0xa9bf7bfd && fp == 0x910003fd && cmp &&& 0xffc003ff == 0x7100003f &&
    hs &&& 0xff00001f == 0x54000002 && cbz &&& 0xff00001f == 0x34000001)
  return ⟨bits cmp 10 12, ← relative (pc+12) (bits hs 5 19) 19 4,
    ← relative (pc+16) (bits cbz 5 19) 19 4⟩

def selected (g : RotateGuard) (n : Nat) : Option Nat :=
  if g.limit ≤ n then some g.high else if n = 0 then some g.zero else none

/-- Source evaluation checks the right shift, then the subtraction, then the
wrapping left shift. Too-large shifts are faults even for a wrapping shift. -/
def source (width n first sub left : Nat) : Option Nat :=
  if width ≤ n then some first else if width < n then some sub else
    if width ≤ width - n then some left else none

theorem select_eq_source (width n first sub left : Nat) :
    selected ⟨width,first,left⟩ n = source width n first sub left := by
  by_cases high : width ≤ n
  · simp [selected, source, high]
  have safeSub : ¬width < n := by omega
  by_cases zero : n = 0
  · simp [selected, source, zero]
  have goodShift : ¬width ≤ width - n := by omega
  simp [selected, source, high, safeSub, zero, goodShift]

end Norito.Native.Diagnostics
