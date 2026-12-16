import BridgeCall
import RefillReady

/-!
Adapt the generator's relative SP convention to absolute addresses
at the call boundary. Restore its two address registers using the
returned SP, and take the nonvolatile bank from the batch replay.
No argument register is needed to resume generation.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option format.width 200

def dispatch (slide : Word) :=
  Boundary.Image.caller[197]?.bind fun w => AdapterCall.bl w (slide + 0x100000fcc)

theorem linked (slide : Word) :
    dispatch slide = some (slide + 0x10000755c,slide + 0x100000fd0) :=
  (Boundary.Image.binding slide).1

def enter (sp lr len : Word) (g : Generator.State) : Regs := fun i =>
  match i with
  | 0 => offset sp 128
  | 1 => offset sp 224
  | 2 => 0
  | 3 => len
  | 24 | 29 => sp + g.x i
  | 30 => lr
  | 31 => sp
  | _ => g.x i

def leave (g : Generator.State) (ret : AdapterExit.Return) (z : Regs) : Generator.State :=
  {g with x := fun i =>
    if i = 29 then ret.fp - ret.sp
    else if i = 24 then z 24 - ret.sp
    else if 19 ≤ i ∧ i ≤ 28 then z i
    else g.x i}

theorem addresses {g : Generator.State} (inv : Refill.Live g) (sp lr len : Word) :
    let y := enter sp lr len g
    y 0 = offset sp 128 ∧ y 1 = offset sp 224 ∧ y 2 = 0 ∧ y 3 = len ∧
    y 24 = offset sp 416 ∧ y 29 = offset sp 752 ∧ y 30 = lr ∧ y 31 = sp := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  · change sp + g.x 24 = _
    rw [inv.cursor]
    rfl
  · change sp + g.x 29 = _
    rw [inv.frame]
    rfl

theorem restored (g : Generator.State) (sp lr len slide : Word) (out : Outcome Totals) :
    let y := enter sp lr len g
    let ret := resume y out
    ret.target = lr ∧ ret.sp = sp ∧
      leave g ret (live y slide out) = g := by
  refine ⟨rfl,rfl,?_⟩
  have eq : (leave g (resume (enter sp lr len g) out)
      (live (enter sp lr len g) slide out)).x = g.x := by
    funext i
    by_cases fp : i = 29
    · subst i
      change sp + g.x 29 - sp = g.x 29
      exact (congrArg (· - sp) (BitVec.add_comm sp (g.x 29))).trans (BitVec.add_sub_cancel _ _)
    by_cases cur : i = 24
    · subst i
      change live (enter sp lr len g) slide out 24 - sp = g.x 24
      rw [saved _ _ _ _ (by decide) (by decide)]
      exact (congrArg (· - sp) (BitVec.add_comm sp (g.x 24))).trans (BitVec.add_sub_cancel _ _)
    rw [leave]
    simp only [if_neg fp,if_neg cur]
    split
    · rename_i h
      rw [saved _ _ _ i h.1 h.2]
      have cases : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
          i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
      rcases cases with h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    · rfl
  change {g with x := (leave g (resume (enter sp lr len g) out)
    (live (enter sp lr len g) slide out)).x} = g
  rw [eq]

#print axioms linked
#print axioms addresses
#print axioms restored
end NiuePay.A64.Deferred.Capture.Projection.Bridge
