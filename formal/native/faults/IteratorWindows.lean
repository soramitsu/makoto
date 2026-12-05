import ScalarWindows

namespace Norito.Native.Diagnostics.IteratorWindows
open Norito.Native.Diagnostics ScalarWindows

inductive Tag | other | iterator | remaining | stackResult | stackDescriptor deriving DecidableEq, Inhabited
abbrev Regs := Array Tag
def initial := (Array.replicate 32 Tag.other).set! 1 .iterator

inductive Test | zero | nonzero deriving DecidableEq

/-- Project the iterator identity and its Usize field at byte offset 24. Calls to the linked
    get_span receive a stack slice descriptor and a distinct stack indirect-result area.
    The typed helper takes shared input; it cannot write the caller's exclusive iterator. -/
def project (base helper pc word next : Nat) (r : Regs) : Option (Regs × List Test) := do
  let d := bits word 0 5
  let n := bits word 5 5
  let m := bits word 16 5
  if word &&& 0xff000000 == 0xb4000000 then
    let target ← relative pc (bits word 5 19) 19 1
    guard (target != pc+1)
    return (r,if r[d]! == .remaining then [if next == target then .zero else .nonzero] else [])
  if word &&& 0xff000010 == 0x54000000 || word &&& 0xff000000 == 0x34000000 then return (r,[])
  if word >>> 26 == 37 then
    guard (relative (base+4*pc) (bits word 0 26) 26 4 == some helper &&
           r[0]! == .stackDescriptor && r[8]! == .stackResult)
    return ((List.range 19).foldl (fun rs i => rs.set! i .other) r,[])
  if word &&& 0xffe0ffe0 == 0xaa0003e0 then return (r.set! d r[m]!,[])
  if word &&& 0xffc00000 == 0xf9400000 then
    return (r.set! d (if r[n]! == .iterator && bits word 10 12 == 3 then .remaining else .other),[])
  if word &&& 0xffc00000 == 0xa9400000 then -- LDP Xt,Xt2,[Xn,#signed7*8]
    let second := bits word 10 5
    let off := bits word 15 7
    let left := r[n]! == .iterator
    return ((r.set! d (if left && off == 3 then .remaining else .other)).set! second
      (if left && off == 2 then .remaining else .other),[])
  if word == 0x910023e8 then return (r.set! 8 .stackResult,[]) -- ADD X8,SP,#8
  if word == 0x910083e0 || word == 0x9100c3e0 then return (r.set! 0 .stackDescriptor,[])
  if word == 0xf9000688 then -- STR X8,[X20,#8] writes the cursor, disjoint from remaining at +24.
    guard (r[20]! == .iterator)
    return (r,[])
  if [0xd10143ff,0xd101c3ff,0x910103fd,0x910183fd,0xa9034ff4,0xa9047bfd,0xa90457f6,0xa9054ff4,0xa9067bfd,
      0x3dc00000,0x3d800be0,0x3d800fe0,0x7100011f,0xeb0a011f,0x7100057f,0x3cc103e0].contains word then
    return (r,[]) -- named stack frame, vector registers or flags alone
  if [0x39408029,0x39408028,0xb9400028,0xb9400288,0x1a9f07e3,0x394023e8,0x1a9f07eb,
      0x1a9f37ec,0xf100052a,0x1a8c016b].contains word then return (r.set! d .other,[])
  none

def tests (words : Array Nat) (base helper : Nat) (r : Regs) : List Nat → Option (List Test)
  | [] | [_] => some []
  | p::q::tail => do
    let (regs, here) ← project base helper p (← words[p]?) q r
    return here ++ (← tests words base helper regs (q::tail))

def certificate (ws : Array Nat) (base helper dest : Nat) : Bool :=
  (paths ws dest (ws.size+1) 0).any fun rows => !rows.isEmpty &&
    rows.all (fun row => tests ws base helper initial row == some [.nonzero,.zero])

def holds (remaining : Word) : Test → Prop
  | .zero => remaining = 0 | .nonzero => remaining ≠ 0

theorem fromEntry {ws base helper dest row} (cert : certificate ws base helper dest = true)
    (remaining : Word) (trace : ScalarWindows.Trace ws dest 0 row) :
    ¬ ∃ conditions, tests ws base helper initial row = some conditions ∧
      ∀ t ∈ conditions, holds remaining t := by
  cases hp : paths ws dest (ws.size+1) 0 with
  | none => simp [certificate,hp] at cert
  | some routes =>
    obtain ⟨_,all⟩ := (by simpa [certificate,hp] using cert :
        ¬routes.isEmpty = true ∧ ∀ row ∈ routes, tests ws base helper initial row = some [.nonzero,.zero])
    intro ⟨conds,eq,ok⟩
    rw [all row (pathsComplete trace hp)] at eq
    cases eq
    exact ok .nonzero (by simp) (ok .zero (by simp))

end Norito.Native.Diagnostics.IteratorWindows
