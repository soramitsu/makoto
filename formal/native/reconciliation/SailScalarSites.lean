import SailScalar

/-! Check coverage of the entire remaining scalar arm of RetailDecode.
The reference plan below factors the word-level specification only in
the proof. The executable handler uses SailScalar.decoded directly. -/
namespace NiuePay.SailScalar
open RetailDecode (Registers Memory Effect cut field mask)
open Trajectory.Dispatch (Origin same)
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def chosen (w : Nat) : Bool :=
  !(w &&& 0x0a000000 == 0x08000000) && !(w &&& 0x1c000000 == 0x14000000) &&
  !(w &&& 0x0e000000 == 0x0e000000) && !SailAddition.chosen w

def reference (w : Nat) : Option Plan := do
  let d := cut w 5
  let n := field w 5 5
  let m := field w 16 5
  let wide := w.testBit 31
  let bits := if wide then 64 else 32
  let key := w &&& 0xffe0fc00
  let op := w >>> 24
  if [0x9a803400,0x1a803400].contains key then
    return .csinc d n m (field w 12 4) wide
  if [0xfa400000,0xfa402000,0xfa400800,0x7a400800,0x7a401800].contains key then
    return .ccmp (cut w 4) n (field w 12 4) m (w.testBit 11) wide
  if [0x52,0xd2,0x72].contains op && w.testBit 23 then
    let sh := field w 21 2 * 16
    return .move d (field w 5 16 <<< sh) bits (mask bits - (0xffff <<< sh)) (op == 0x72)
  if [0x12,0x32,0x72].contains op && !(w.testBit 23) then
    let ones := mask (field w 10 6 + 1)
    let rot := field w 16 6
    guard (rot < 32 && ones < 2^32)
    let imm := cut ((ones >>> rot) ||| (ones <<< (32-rot))) 32
    return .logical d n imm (op == 0x32) (op == 0x72)
  if key == 0xaa000000 || key == 0x2a000000 then return .orr d n m wide
  if key == 0xaa200000 then return .orn d n m
  if w &&& 0xfffffc00 == 0xd37df000 then return .left d n
  if w &&& 0xfffffc00 == 0xd350fc00 then return .right d n
  none

theorem scalar (r : Registers) (w : Nat) (h : SailAddition.chosen w = false) :
    RetailDecode.scalar r w = (reference w).bind (writes r) := by
  simp only [SailAddition.chosen,Bool.or_eq_false_iff,SailAddition.immediate,
    SailAddition.register] at h
  simp only [RetailDecode.scalar,reference,h.1,h.2,if_false,Bool.false_eq_true,
    Option.pure_def]
  split
  · simp only [Option.bind_some,writes,SailControl.condition]
    rfl
  split
  · simp only [bind,Option.bind_some,writes,Option.pure_def,SailControl.condition,
      SailAddition.implemented _ _ _ _ _ (by decide : 1 ≤ 1)]
  split
  · rfl
  split
  · unfold guard
    split <;> rfl
  split
  · rfl
  split
  · simp only [bind,Option.bind_some,writes,complement_eq]
  split
  · simp only [bind,Option.bind_some,writes,left_eq]
  split
  · simp only [bind,Option.bind_some,writes,right_eq]
  rfl

/-- No selected word may fail to produce a plan, and all its conditions
must be in the supported subset. Comparing two failures would be vacuous. -/
def ready : Option Plan → Bool
  | none => false
  | some (.csinc _ _ _ c _) | some (.ccmp _ _ c _ _ _) => c < 4
  | some _ => true

def accepts (w : Nat) : Bool :=
  if chosen w then
    decide (decoded .sail w = reference w) && ready (reference w)
  else true

theorem inventory : sites.all (fun s => accepts s.2) = true := by decide +kernel

theorem count : (sites.filter fun s => chosen s.2).length = 185 := by decide +kernel

theorem projected {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true)
    (o : Origin) : decoded o w = reference w ∧ ready (reference w) = true := by
  have good := List.all_eq_true.mp inventory _ site
  simp only [accepts,h,if_true,Bool.and_eq_true,decide_eq_true_eq] at good
  cases o
  · exact good
  · simp only [decoded,same] at good ⊢
    exact good

theorem total {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true)
    (o : Origin) (r : Registers) :
    ∃ updates, handler o r pc w = some ⟨cut (pc+4) 64,updates,none⟩ := by
  obtain ⟨eq,ok⟩ := projected site h o
  rw [handler,eq]
  cases hr : reference w with
  | none => simp [hr,ready] at ok
  | some p =>
    rw [hr] at ok
    cases p <;> try exact ⟨_,rfl⟩
    all_goals
      simp only [ready,decide_eq_true_eq] at ok
      have cases4 : ∀ c : Nat, c < 4 → c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
        intros; omega
      rcases cases4 _ ok with hc|hc|hc|hc <;> rw [hc] <;> exact ⟨_,rfl⟩

theorem agrees {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true)
    (o : Origin) (r : Registers) (m : Memory) :
    handler o r pc w = RetailDecode.execute r m pc w := by
  have eq := (projected site h o).1
  simp only [chosen,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  simp only [handler,eq,RetailDecode.execute,a,b,c,if_false,Bool.false_eq_true,
    scalar r w d,bind]
  cases reference w <;> rfl

/-- The exceptional Nat extensions disappear for every architectural
operand. This statement concerns input width, independent of site data. -/
theorem bounded (x : BitVec 64) :
    complement x.toNat = (~~~x).toNat ∧
    right x.toNat = (ubfm x 63 16).toNat := by
  rw [complement,if_pos x.isLt,right,if_pos x.isLt]
  have h : BitVec.ofNat 64 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_eq_of_lt x.isLt
  rw [h]
  exact ⟨rfl,rfl⟩

/-- Counts in SEE order for the eleven projected tags. Group membership
and field validation are checked independently by inventory. -/
def tags : List Nat := sites.filterMap fun s => do
  guard (chosen s.2)
  let g ← Trajectory.Dispatch.classify s.2
  let call ← Trajectory.Dispatch.sourceCall g s.2
  return call.1

theorem tagCounts :
    [40,41,43,54,55,78,120,122,188,696,698].map (fun t => tags.count t) =
    [2,17,6,1,51,5,10,4,11,23,55] := by decide +kernel

/-- Reject changes of group, argument count, flag opcode, reserved masks,
out-of-model SP destinations, shifts, sub-operations and W halfwords. -/
theorem rejects :
    lower .reg (41,[31,1,7,0,0,3,0]) = none ∧
    lower .immediate (41,[31,1,7,0,0,3]) = none ∧
    lower .immediate (41,[31,1,7,0,0,0,0]) = none ∧
    lower .immediate (40,[1,1,31,0,0,0,0]) = none ∧
    lower .immediate (43,[31,1,7,0,0,1,0]) = none ∧
    lower .immediate (43,[1,1,7,32,0,1,0]) = none ∧
    lower .immediate (78,[1,1,60,62,1,2,1]) = none ∧
    lower .reg (55,[8,31,1,22,0,0,1,1]) = none ∧
    lower .reg (120,[4,1,2,3,0,1]) = none ∧
    lower .reg (188,[9,8,1,4,8,0,1]) = none ∧
    lower .immediate (696,[1,2,2,3,0]) = none := by decide +kernel

/-- Distinguish XZR from SP, ORR from ANDS, CCMP immediates from register
reads, failed conditions, W overflow and MOVK preservation. The final
two cases record the model's behavior on overwide Nat inputs. -/
theorem controls :
    (lower .immediate (43,[3,31,15,31,0,1,0])).bind (writes (fun _ => 7)) =
      some [(3,0x1fffe)] ∧
    (lower .immediate (41,[31,1,7,0,0,3,0])).bind (writes (fun _ => 256)) =
      some [(32,4)] ∧
    (lower .reg (122,[0,1,0,5,1,0])).bind
      (writes (fun i => if i == 32 then 4 else if i == 1 then 5 else 0)) = some [(32,6)] ∧
    (lower .reg (120,[0,1,0,5,1,1])).bind
      (writes (fun i => if i == 32 then 4 else if i == 1 then 5 else 0)) = some [(32,2)] ∧
    (lower .reg (122,[4,1,0,0,1,1])).bind (writes (fun _ => 0)) = some [(32,4)] ∧
    (lower .reg (188,[9,8,1,3,8,0,0])).bind (writes (fun _ => 0xffffffff)) = some [(9,0)] ∧
    (lower .immediate (696,[2,11,1,3,0])).bind (writes (fun _ => 0xabcde123)) =
      some [(2,0xbe123)] ∧
    complement (2^64) = 0 ∧ right (2^64) = 2^48 := by decide +kernel

#print axioms bounded
#print axioms tagCounts
#print axioms rejects
#print axioms controls
#print axioms scalar
#print axioms inventory
#print axioms count
#print axioms projected
#print axioms total
#print axioms agrees
end NiuePay.SailScalar
