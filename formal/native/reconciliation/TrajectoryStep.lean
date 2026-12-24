import TrajectoryMemory

/-! The reference step has no predicted address, branch, register value or
memory input. Its code reader is supplied separately. Work.ok is always
true during an accepted execution. The speculative evaluator may continue
after a mismatch, but the flag can never become true again. -/
namespace NiuePay.Trajectory
open RetailDecode
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

abbrev Code := Nat → Option Nat

def commit (s : Work) (e : Effect) : Option Work := do
  let t : Work := ⟨e.next,applyWrites s.regs e.writes,s.stack,true⟩
  match e.data with
  | none => return t
  | some a =>
    if a.store then
      guard (storeOK a.address a.bytes = true)
      return {t with stack := write s.stack (a.address-base) a.bytes a.value}
    else return t

def step (code : Code) (img : Image) (s : Work) : Option Work := do
  let w ← code s.pc
  let e ← execute s.regs (memory img s.stack) s.pc w
  commit s e

-- Expose only the effective address, the load and the resulting writes.
private structure Move where
  store : Bool
  addr : Nat
  width : Nat
  unit : Nat
  val : Nat
  dst : Nat → List (Nat × Nat)

private def offset (r : Registers) (w : Nat) : Option Nat :=
  let op := w >>> 22
  let m := field w 16 5
  let pair := [0x2a4,0x2a5,0x1b3,0x1b4,0x1b5,0x1b6,0x2b4,0x2b5].contains op
  let size := if op == 0xe0 || op == 0xe1 then 1 else
    if op == 0x2b4 || op == 0x2b5 then 16 else 8
  if pair then some (signed (field w 15 7) 7 * size)
  else if op == 0x3e4 || op == 0x3e5 then some (field w 10 12 * size)
  else if [0x38606800,0xf8607800,0xfc606800].contains (w &&& 0xffe0fc00) then
    some (xreg r m * (if w.testBit 12 then size else 1))
  else if [0xe0,0x3e0,0x3e1].contains op && field w 10 2 == 0 then
    some (signed (field w 12 9) 9)
  else none

private def plan (r : Registers) (w adjusted : Nat) : Move :=
  let op := w >>> 22
  let d := cut w 5
  let n := field w 5 5
  let t := field w 10 5
  let store := !(w.testBit 22)
  let pair := [0x2a4,0x2a5,0x1b3,0x1b4,0x1b5,0x1b6,0x2b4,0x2b5].contains op
  let simd := w.testBit 26
  let size := if op == 0xe0 || op == 0xe1 then 1 else
    if op == 0x2b4 || op == 0x2b5 then 16 else 8
  let addr := if op == 0x1b3 then r n else adjusted
  let wb := if op == 0x1b3 || op == 0x1b6 then [(n,adjusted)] else []
  let readReg := if simd then vec r else xreg r
  let writeReg := if simd then putV else putX
  let bits := size*8
  let unit := if pair && !simd && addr % 16 == 0 then 16
    else if addr % 16 + min 8 size > 16 then 1 else min 8 size
  let val := cut (readReg d) bits + if pair then cut (readReg t) bits <<< bits else 0
  ⟨store,addr,if pair then size*2 else size,unit,val,fun v =>
    wb ++ (if store then [] else writeReg d (cut v bits) ++
      if pair then writeReg t (v >>> bits) else [])⟩

private def normal (pc : Nat) (m : Memory) (a : Move) : Option Effect := do
  guard (a.addr + a.width ≤ 2^64)
  let v ← if a.store then some a.val else loads m a.addr a.width
  return ⟨cut (pc+4) 64,a.dst v,some ⟨a.store,a.addr,a.width,v,a.unit⟩⟩

private def direct (fetch : Reader) (s : Work) (pc : Nat) (a : Move) : Work :=
  let loaded := fetch s.stack a.addr a.width
  let v := if a.store then a.val else loaded.1
  let stack := if a.store then write s.stack (a.addr-base) a.width v else s.stack
  let ok := if a.store then storeOK a.addr a.width else loaded.2
  ⟨cut (pc+4) 64,applyWrites s.regs (a.dst v),stack,ok && s.ok⟩

private theorem through {α : Type} (c : Prop) [Decidable c] (x y : Option Nat)
    (f : Nat → Option α) : (if c then x else y).bind f =
    if c then x.bind f else y.bind f := by split <;> rfl

private theorem normal_eq (r : Registers) (m : Memory) (pc w : Nat) :
    transfer r m pc w = (offset r w).bind fun d =>
      normal pc m (plan r w (cut (r (field w 5 5) + d) 64)) := by
  simp only [offset,through]
  rfl

private theorem direct_eq (fetch : Reader) (s : Work) (pc w : Nat) :
    move fetch s pc w = (offset s.regs w).bind fun d =>
      some (direct fetch s pc (plan s.regs w (cut (d + s.regs (field w 5 5)) 64))) := by
  simp only [offset,through]
  rfl

private theorem transfer_ok {fetch : Reader} {img : Image} (h : Valid img fetch)
    (s : Work) (pc : Nat) (a : Move)
    (ok : (direct fetch s pc a).ok = true) :
    s.ok = true ∧ (normal pc (memory img s.stack) a).bind (commit s) =
      some (direct fetch s pc a) := by
  by_cases store : a.store = true
  · simp [direct,store] at ok
    have ⟨lo,hi⟩ : base ≤ a.addr ∧ a.addr+a.width ≤ base+4096 := of_decide_eq_true ok.1
    have small : a.addr+a.width ≤ 2^64 := by unfold base at *; omega
    simp [direct,normal,commit,guard,small,store,ok.1,ok.2]
  · simp [direct,store] at ok
    obtain ⟨small,load⟩ := h _ _ _ ok.1
    simp [direct,normal,commit,guard,small,store,ok.1,ok.2,load]

private theorem pass {r : Registers} {pc w : Nat} {e : Effect}
    (ok : branch r pc w = some e) : e.data = none := by
  simp only [branch] at ok
  repeat' split at ok
  all_goals simp [Option.bind_eq_some_iff,guard] at ok
  all_goals first | (obtain ⟨_,_,rfl⟩ := ok; rfl) | (obtain ⟨_,rfl⟩ := ok; rfl) | (subst e; rfl)
  all_goals rename_i q; rw [← q.2]

private theorem plain {r : Registers} {pc w : Nat} {e : Effect}
    (no : ¬ w &&& 0x0a000000 == 0x08000000) (m : Memory)
    (h : dispatch r (fun _ => none) pc w = some e) :
    execute r m pc w = some e ∧ e.data = none := by
  rw [dispatch_eq] at h
  simp only [execute,if_neg no] at h ⊢
  refine ⟨h,?_⟩
  split at h
  · apply pass
    simpa using h
  · split at h <;> simp [Option.bind_eq_some_iff] at h <;> obtain ⟨_,_,rfl⟩ := h <;> rfl

theorem one {code : Code} {img : Image} {fetch : Reader} (h : Valid img fetch)
    (s : Work) (x : Nat × Nat) (hit : code x.1 = some x.2)
    (ok : (tick fetch s x).ok = true) :
    s.ok = true ∧ step code img s = some (tick fetch s x) := by
  rcases x with ⟨pc,w⟩
  let t := {s with ok := (s.pc == pc) && s.ok}
  change code pc = some w at hit
  by_cases tr : (w &&& 0x0a000000 == 0x08000000) = true
  · simp only [tick,if_pos tr,direct_eq] at ok ⊢
    cases off : offset s.regs w with
    | none => simp [off] at ok
    | some d =>
      simp only [off,Option.bind_some,Option.getD_some] at ok ⊢
      obtain ⟨yes,done⟩ := transfer_ok h t pc _ ok
      obtain ⟨eq,live⟩ := Bool.and_eq_true_iff.mp yes
      have same : s.pc = pc := eq_of_beq eq
      have clean : t = s := by unfold t; rw [eq,Bool.true_and]
      rw [clean,Nat.add_comm d] at done
      refine ⟨live,?_⟩
      have decoded : execute s.regs (memory img s.stack) s.pc w =
          normal pc (memory img s.stack) (plan s.regs w (cut (s.regs (field w 5 5) + d) 64)) := by
        rw [same]
        simp [execute,eq_of_beq tr,normal_eq,off]
      have finish : {s with ok := (s.pc == pc) && s.ok} = s := clean
      rw [finish,Nat.add_comm d]
      unfold step
      rw [show code s.pc = some w by rw [same,hit]]
      simpa [decoded] using done
  · simp only [tick,if_neg tr] at ok ⊢
    cases eq : dispatch s.regs (fun _ => none) pc w with
    | none => simp [eq] at ok
    | some e =>
      simp only [eq] at ok ⊢
      obtain ⟨loc,live⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨decoded,no⟩ := plain tr (memory img s.stack) eq
      have same : s.pc = pc := eq_of_beq loc
      simp [step,hit,decoded,no,commit,same,live]

#print axioms one
end NiuePay.Trajectory
