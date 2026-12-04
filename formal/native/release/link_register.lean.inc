import Flow

namespace Norito.Release.LinkRegister
open Norito.Native.Flow

inductive Op where
  | keep | save | restore | call
  deriving DecidableEq

-- Only the accepted paired store and paired load access the private saved word.
-- Other stores and callees have their stated memory domains. A returning call
-- may leave an arbitrary value in X30.
def decode (w d : Nat) : Option Op := do
  let rd := bits w 0 5
  let rn := bits w 5 5
  if w == 0xd63f0200 || w >>> 26 == 37 then return .call
  if w == 0xd65f03c0 || w >>> 26 == 5 || w &&& 0xff000010 == 0x54000000 ||
      w &&& 0x7e000000 == 0x34000000 || w &&& 0x7e000000 == 0x36000000 then return .keep
  if w &&& 0x3a000000 == 0x28000000 then
    guard (rn != 30)
    if bits w 26 1 == 0 && (rd == 30 || bits w 10 5 == 30) then
      guard (rd == 29 && bits w 10 5 == 30 && rn == 31 && bits w 30 2 == 2)
      let mode := bits w 23 2
      guard (mode != 0)
      let offset : Int := if mode == 1 then 0 else 8 * signed (bits w 15 7) 7
      guard ((-(d : Int) + offset + 8) == -8)
      return if bits w 22 1 == 1 then .restore else .save
    return .keep
  let g := bits w 25 4
  if [4,6,12,14].contains g then
    let op := w &&& 0x3b000000
    guard (op == 0x39000000 || op == 0x38000000 || op == 0x18000000 || w &&& 0xffe0fc00 == 0x4d40cc00)
    guard (rn != 30 && (rd != 30 || bits w 26 1 == 1))
    return .keep
  guard ([5,7,8,9,13,15].contains g)
  guard (rd != 30 || w &&& 0xffe0fc00 == 0x6e201c00 || w &&& 0xffe0fc00 == 0x0ee0e000)
  return .keep

structure Mark where
  reg : Bool
  slot : Bool
  deriving DecidableEq

def transfer (m : Mark) : Op → Mark
  | .keep => m
  | .save => ⟨m.reg, m.reg⟩
  | .restore => ⟨m.slot, m.slot⟩
  | .call => ⟨false, m.slot⟩

def weakens (m n : Mark) := (!n.reg || m.reg) && (!n.slot || m.slot)
abbrev W := BitVec 64
structure Values where
  reg : W
  slot : W

def holds (m : Mark) (saved : W) (v : Values) : Prop :=
  (m.reg = true → v.reg = saved) ∧ (m.slot = true → v.slot = saved)

def applyOp (op : Op) (calleeLR : W) (v : Values) : Values :=
  match op with
  | .keep => v
  | .save => ⟨v.reg,v.reg⟩
  | .restore => ⟨v.slot,v.slot⟩
  | .call => ⟨calleeLR,v.slot⟩

theorem transferSound (h : holds m saved v) :
    holds (transfer m op) saved (applyOp op x v) := by
  cases op <;> simp_all [transfer,applyOp,holds]

theorem weakenSound (h : weakens m n = true) (ok : holds m saved v) : holds n saved v := by
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := n
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [weakens,holds]

def accept (labels : Nat → Mark) (m : Mark) : Event → Bool
  | .localStep q => weakens m (labels q.pc) && (!((labels q.pc).slot) || 8 ≤ q.depth)
  | .ret _ | .tailCall _ _ => m.reg
  | .stop => true

def checks (env : Env) (f : Routine) (labels : Nat → Mark) (pair : Nat × Nat) : Bool :=
  (do
    let depth := f.depth pair.1
    let op ← decode pair.2 depth
    let es ← eval env f.start f.finish pair.2 ⟨pair.1,depth⟩
    return es.all (accept labels (transfer (labels pair.1) op))).getD false

structure Certified (env : Env) (f : Routine) (labels : Nat → Mark) : Prop where
  control : check env f = true
  entry : labels f.start = ⟨true,false⟩
  words : f.code.all (checks env f labels) = true

inductive Transition (env : Env) (f : Routine) (labels : Nat → Mark) : Point → Values → Event → Values → Prop where
  | exec (fetch : (p,w) ∈ f.code) (dec : decode w d = some op)
      (flow : eval env f.start f.finish w ⟨p,d⟩ = some es) (edge : e ∈ es)
      (reg : u.reg = (applyOp op afterCall v).reg)
      (privateSlot : (transfer (labels p) op).slot = true → u.slot = (applyOp op afterCall v).slot) :
      Transition env f labels ⟨p,d⟩ v e u

def accepted (labels : Nat → Mark) (incoming : W) (v : Values) : Event → Prop
  | .localStep q => holds (labels q.pc) incoming v
  | .ret _ | .tailCall _ _ => v.reg = incoming
  | .stop => True

theorem preservesLR (cert : Certified env f labels) (h : admits f q = true)
    (before : holds (labels q.pc) incoming v) (step : Transition env f labels q v e v') :
    accepts env f e = true ∧ accepted labels incoming v' e := by
  cases step with
  | exec fetch dec flow edge reg privateSlot =>
    rename_i p w d op es next
    have control := preserves cert.control h (.exec fetch flow edge)
    have dep : f.depth p = d := by simp [admits] at h; exact h.1.2
    have ok := List.all_eq_true.mp cert.words (p,w) fetch
    simp only [checks,dep,dec,flow,Option.pure_def] at ok
    have allowed := List.all_eq_true.mp ok e edge
    have computed := transferSound (op := op) (x := next) before
    have vals : holds (transfer (labels p) op) incoming v' :=
      ⟨fun h => reg.trans (computed.1 h), fun h => (privateSlot h).trans (computed.2 h)⟩
    refine ⟨control,?_⟩
    cases e with
    | localStep q => exact weakenSound (Bool.and_eq_true_iff.mp allowed).1 vals
    | ret d => exact vals.1 allowed
    | tailCall _ _ => exact vals.1 allowed
    | stop => trivial

inductive Run (env : Env) (f : Routine) (labels : Nat → Mark) (incoming : W) : Point → Values → Prop where
  | start : Run env f labels incoming ⟨f.start,0⟩ ⟨incoming,arbitrarySlot⟩
  | more : Run env f labels incoming q v → Transition env f labels q v (.localStep r) u → Run env f labels incoming r u

theorem runValid (cert : Certified env f labels) (run : Run env f labels incoming q v) :
    admits f q = true ∧ holds (labels q.pc) incoming v := by
  induction run with
  | start =>
    refine ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert.control).1).2,?_⟩
    simp [cert.entry,holds]
  | more _ step ih => exact preservesLR cert ih.1 ih.2 step

theorem returnToCaller (cert : Certified env f labels) (run : Run env f labels incoming q v)
    (step : Transition env f labels q v (.ret depth) u) : depth = 0 ∧ u.reg = incoming := by
  obtain ⟨point,vals⟩ := runValid cert run
  obtain ⟨stack,reg⟩ := preservesLR cert point vals step
  exact ⟨eq_of_beq stack,reg⟩

theorem tailPreservesCaller (cert : Certified env f labels) (run : Run env f labels incoming q v)
    (step : Transition env f labels q v (.tailCall dstPC depth) u) : u.reg = incoming := by
  obtain ⟨point,vals⟩ := runValid cert run
  have both := preservesLR cert point vals step
  exact both.2
end Norito.Release.LinkRegister
