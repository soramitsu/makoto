import CounterTrace

/-! Memory contract from the linked counter instruction to the next call.
The stack argument is SP *after* the private prefix has reserved 608
bytes. Assume accessible normal memory, a private writable frame, LSE
and a loader supplying the executable resolver in the indicated slot.
The static checks identify the requested binding, not the loaded code.
All intervals are half-open. -/
namespace NiuePay.HandlerMemory
open Relocated CounterTrace
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def image := Mach.unpack Mach.pages

/-- The image's thread variable descriptors are backed by the file.
The zero-fill section has no file data. -/
def sections (f : Mach.Reader) : Bool :=
  Mach.header f && Mach.mapping f Mach.length &&
  Mach.name f 1280 "__thread_vars" && Mach.name f 1296 "__DATA" &&
  Mach.u64 f 1312 == Mach.base + 0x60c00 && Mach.u64 f 1320 == 120 &&
  Mach.words f 1328 8 == [0x60c00, 3, 0, 0, 0x13, 0, 0, 0] &&
  Mach.name f 1520 "__bss" && Mach.name f 1536 "__DATA" &&
  Mach.u64 f 1552 == Mach.base + 0x60cc0 && Mach.u64 f 1560 == 152 &&
  Mach.words f 1568 8 == [0, 3, 0, 0, 1, 0, 0, 0]

/-- The first eager binding requests libSystem's __tlv_bootstrap at
segment three, offset 0xc00. The four repeated binds skip 16 bytes
after each eight-byte slot. One more bind completes the five slots. -/
def binding (f : Mach.Reader) : Bool :=
  Mach.words f 1952 3 == [12, 56, 24] &&
  Mach.name f 1976 "/usr/lib/libSystem.B.dylib" &&
  Mach.words f 1688 2 == [409784, 56] &&
  Mach.bytes f 409784 [0x11, 0x40] && Mach.name f 409786 "__tlv_bootstrap" &&
  Mach.bytes f 409802 [0x51, 0x73] && Mach.uleb f 409804 == some (0xc00, 409806) &&
  Mach.bytes f 409806 [0xc0, 4, 16, 0x90] &&
  (List.range 5).all (fun i => Mach.u64 f (0x60c00 + i*24) == 0)

theorem linked : sections image = true ∧ binding image = true := by decide

def within (lo len p size : Int) := lo ≤ p ∧ p + size ≤ lo + len

def apart (x n y k : Int) := x+n ≤ y ∨ y+k ≤ x

/-- The loader resolves the indirect target to a separate, aligned
instruction. The frame and SP at handler entry must both fit. -/
structure Layout (m : Mapping) (sp tls : Int) : Prop where
  aligned : sp % 16 = 0
  lower : 0x100000000 ≤ sp
  upper : sp + 608 < limit
  privateFrame : apart sp 608 m.base extent
  resolver : 0x100000000 ≤ tls ∧ tls+4 ≤ limit ∧ tls % 4 = 0
  externalCode : apart tls 4 m.base extent
  separateCode : apart tls 4 sp 608

def span (p n : Int) := 0 ≤ p ∧ 0 < n ∧ p+n ≤ limit

/-- Even a last byte at UINT64_MAX narrows exactly. -/
theorem narrow {p n : Int} (h : span p n) (i : Int) (lo : 0 ≤ i) (hi : i < n) :
    ((BitVec.ofInt 64 (p+i)).toNat : Int) = p+i := by
  obtain ⟨_, _, _⟩ := h
  rw [BitVec.toNat_ofInt]
  change (((p+i) % limit).toNat : Int) = _
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]

def text (m : Mapping) (p : Int) :=
  within (m.base+0x838) 0x49920 p 4 ∧ p % 4 = 0 ∧ span p 4

def localWord (sp p : Int) :=
  within sp 608 p 8 ∧ p % 8 = 0 ∧ span p 8

def slot (m : Mapping) (p : Int) :=
  within (m.base+0x60c00) 120 p 8 ∧ p % 8 = 0 ∧ span p 8

def counter (m : Mapping) (p : Int) :=
  within (m.base+0x60cc0) 152 p 8 ∧ p % 8 = 0 ∧ span p 8

def addr : Access → Int
  | .rmw p _ | .read p _ | .write p _ => p

/-- Each event touches exactly one eight-byte cell. The two STPs
are represented by their four components. Their stored pointers
address either the live frame or text. -/
def permitted (m : Mapping) (sp tls : Int) : Access → Prop
  | .rmw p _ => counter m p ∧ apart p 8 sp 608 ∧ apart p 8 tls 4
  | .read p v => slot m p ∧ v = tls ∧ apart p 8 sp 608 ∧ apart p 8 tls 4
  | .write p v => localWord sp p ∧ apart p 8 m.base extent ∧ apart p 8 tls 4 ∧
      (localWord sp v ∨ text m v)

def Safe (m : Mapping) (sp tls : Int) (s : State) : Prop :=
  s.regs 31 = sp ∧ span sp 608 ∧ sp % 16 = 0 ∧
  text m (s.regs 30) ∧ span s.pc 4 ∧ s.pc % 4 = 0 ∧
  (∀ a ∈ s.trace, permitted m sp tls a) ∧
  s.trace.Pairwise (fun a b => apart (addr a) 8 (addr b) 8) ∧
  (if s.pc = tls then slot m (s.regs 0) ∧ localWord sp (s.regs 8)
   else text m s.pc ∧ within m.base 0x5c000 (s.regs 1) 1 ∧ span (s.regs 1) 1 ∧
        (sp+48) % 16 = 0 ∧ (sp+64) % 16 = 0)

variable {m : Mapping} {sp tls : Int}

theorem inputs (h : Layout m sp tls) (r : Regs) :
    let s := start m.base sp r
    counter m (s.regs 9) ∧ s.regs 10 = 1 ∧ localWord sp (s.regs 0) ∧
    slot m (m.base+0x60c00) ∧ apart (s.regs 9) 8 (m.base+0x60c00) 8 ∧ text m s.pc := by
  have a := m.aligned
  have b := m.lower
  have c := m.upper
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  unfold extent at c
  simp [start, put, counter, slot, text, localWord, within, span, apart]
  all_goals omega

theorem safe (h : Layout m sp tls) {s : State} {v : BitVec 64}
    (e : result m.base sp tls v s) : Safe m sp tls s := by
  have a := m.aligned
  have b := m.lower
  have c := m.upper
  obtain ⟨d, f, g, privateFrame, resolver, externalCode, separateCode⟩ := h
  unfold apart extent at privateFrame externalCode
  unfold apart at separateCode
  unfold extent at c
  obtain ⟨rsp, path⟩ := e
  split at path
  · obtain ⟨pc, lr, x1, events⟩ := path
    have neq : m.base+0x445c0 ≠ tls := by omega
    simp [Safe, pc, lr, rsp, x1, events, neq, permitted, addr, text, localWord,
      counter, apart, within, span, extent]
    all_goals omega
  · obtain ⟨pc, lr, x0, x8, _, _, events⟩ := path
    simp [Safe, pc, lr, rsp, x0, x8, events, permitted, addr, text, localWord,
      counter, slot, apart, within, span]
    all_goals omega

theorem checked (h : Layout m sp tls) (v : BitVec 64) (r : Regs) :
    sections image = true ∧ binding image = true ∧
    ∃ s, run m.base sp tls v r = some s ∧ result m.base sp tls v s ∧
      Safe m sp tls s ∧ s.regs 18 = r 18 := by
  obtain ⟨s, runEq, actual, saved⟩ := exits m.base sp tls v r
  exact ⟨linked.1, linked.2, s, runEq, actual, safe h actual, saved⟩

/-- The final instruction-sized range of the address space is
admissible, as is a frame immediately adjacent to the image. -/
theorem edge :
    Layout ⟨0x100000000, by decide, by decide, by decide⟩ 0x100084000 (limit-4) := by
  constructor <;> first | decide | (unfold apart; decide)

/-- All malformed placements below violate an explicit layout
condition. The frame may not intersect even one byte of the image. -/
theorem reject (bad :
    sp % 16 ≠ 0 ∨ sp+608 ≥ limit ∨ tls % 4 ≠ 0 ∨ tls+4 > limit ∨
    (tls < sp+608 ∧ sp < tls+4) ∨
    (tls < m.base+extent ∧ m.base < tls+4) ∨
    (sp < m.base+extent ∧ m.base < sp+608)) : ¬ Layout m sp tls := by
  intro h
  obtain ⟨_, _, _, a, _, b, c⟩ := h
  unfold apart at a b c
  omega

#print axioms linked
#print axioms narrow
#print axioms inputs
#print axioms safe
#print axioms checked
#print axioms edge
#print axioms reject
end NiuePay.HandlerMemory
