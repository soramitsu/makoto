import HiddenGraph

/-!
A closure certificate for the projected Sail register and call graph.

Each generated function has a nonzero 16-bit key. The two low bits
encode proposed membership in the restricted and unfiltered closures.
Instead of trusting a reachability search, check closure at the root and
across every packed edge. A disabled dispatch edge still has to preserve
the unfiltered membership bit. Register references are grouped by register
ID and contain the keys of all direct users, including conservative extra
references at the root.

The encoding, extraction of the graph from C and projection of per-function
effects remain trusted. Covering a restricted execution also requires
the same enabled A64 dispatch cases and the indicated instruction fetches.
-/
namespace NiuePay.HiddenClosure
open SegmentReplay HiddenState
open HiddenRegisters (count mask maskAll)
open HiddenGraph (root ordinary gated refs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/-- Repeat a field at a fixed stride in 2^depth slots. -/
def spread (width field : Nat) : Nat → Nat
  | 0 => field
  | d+1 =>
    let low := spread width field d
    low ||| (low <<< (width*2^d))

theorem bit {width field d i b : Nat} (index : i < 2^d)
    (set : field.testBit b = true) :
    (spread width field d).testBit (width*i+b) = true := by
  induction d generalizing i with
  | zero =>
    have hi : i < 1 := index
    simp only [show i = 0 by omega, Nat.mul_zero, Nat.zero_add, spread]
    exact set
  | succ d ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true]
    by_cases lower : i < 2^d
    · exact .inl (ih lower)
    · right
      rw [Nat.two_pow_succ] at index
      have lo := Nat.mul_le_mul_left width (Nat.le_of_not_gt lower)
      have eq : width*i+b-width*2^d = width*(i-2^d)+b := by rw [Nat.mul_sub]; omega
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, eq]
      exact ⟨decide_eq_true (by omega), ih (by omega)⟩

def slot (w off : Nat) := (w >>> off) % 2^16

theorem extract {w off b : Nat} (hi : b < 16) :
    (slot w off).testBit b = w.testBit (off+b) := by
  rw [slot,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight]

/-- Each of the 256 lanes has a source key then a target key. -/
def Edge (blocks : List Nat) (x y : Nat) : Prop :=
  ∃ w ∈ blocks, ∃ i, i < 256 ∧ slot w (32*i) = x ∧ slot w (32*i+16) = y

def edgeOK (bits w : Nat) : Bool :=
  let needBits := w &&& spread 32 bits 8
  decide (needBits &&& (w >>> 16) = needBits) && decide (w >>> 8192 = 0)

theorem propagate {blocks : List Nat} {bits x y b : Nat}
    (checked : blocks.all (edgeOK bits) = true) (edge : Edge blocks x y)
    (bound : b < 16) (test : bits.testBit b = true) (source : x.testBit b = true) :
    y.testBit b = true := by
  obtain ⟨w,mem,i,hi,rfl,rfl⟩ := edge
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked w mem)).1
  have lane := bit (width := 32) (d := 8) (i := i) hi test
  rw [extract bound] at source ⊢
  have eq := congrArg (fun n => Nat.testBit n (32*i+b)) (of_decide_eq_true h)
  simp only [Nat.testBit_and, source, lane, Bool.true_and,Nat.testBit_shiftRight] at eq
  rw [show 32*i+16+b = 16+(32*i+b) by omega]
  exact eq

/-- An edge from the gated list can be used only in the unfiltered graph. -/
inductive Reach (all : Bool) : Nat → Prop
  | first : Reach all root
  | call {u v} : Reach all u → (Edge ordinary u v ∨ (all = true ∧ Edge gated u v)) → Reach all v

def flag (all : Bool) : Nat := if all then 1 else 0
def supportMask (all : Bool) := if all then maskAll else mask

theorem rootBits : root < 65536 ∧ root.testBit 0 = true ∧ root.testBit 1 = true ∧
    ordinary.length = 379 ∧ gated.length = 11 := by decide
theorem edges : ordinary.all (edgeOK 3) = true ∧ gated.all (edgeOK 2) = true := by decide

theorem reachable {all : Bool} {u : Nat} (reached : Reach all u) :
    u.testBit (flag all) = true := by
  induction reached with
  | first => cases all <;> first | exact rootBits.2.1 | exact rootBits.2.2.1
  | call _ edge ih =>
    rcases edge with edge | ⟨rfl,edge⟩
    · exact propagate edges.1 edge (by cases all <;> decide) (by cases all <;> decide) ih
    · exact propagate edges.2 edge (by decide) (by decide) ih

/-- Direct references and conservative aliases. Zero padding is inert
since a reachable function always has its membership bit set. -/
def Ref (u r : Nat) : Prop :=
  ∃ h : r < refs.length, ∃ i, i < 4096 ∧ slot refs[r] (16*i) = u

def permit (all : Bool) (r w : Nat) : Bool :=
  (supportMask all).testBit r ||
    decide (w &&& spread 16 (1 <<< flag all) 12 = 0)

def rowOK (r w : Nat) := (permit false r w && permit true r w) && decide (w >>> 65536 = 0)

def rows : Nat → List Nat → Bool
  | _, [] => true
  | r, w::ws => rowOK r w && rows (r+1) ws

private theorem row {ws : List Nat} {i r : Nat} (checked : rows r ws = true)
    (hi : i < ws.length) : rowOK (r+i) ws[i] = true := by
  induction ws generalizing i r with
  | nil => cases hi
  | cons w ws ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp checked
    cases i with
    | zero => exact head
    | succ i =>
      rw [List.getElem_cons_succ,show r+i.succ = r+1+i by omega]
      exact ih rest (Nat.lt_of_succ_lt_succ hi)

theorem references : refs.length = count ∧ rows 0 refs = true := by decide

theorem retained {all : Bool} {u r : Nat} (hit : Reach all u) (uses : Ref u r) :
    r ∈ supported count (supportMask all) := by
  obtain ⟨h,i,hi,rfl⟩ := uses
  have flags := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (row references.2 h)).1)
  rw [Nat.zero_add] at flags
  have ok : permit all r refs[r] = true := by
    cases all
    · exact flags.1
    · exact flags.2
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (references.1 ▸ h),?_⟩
  rcases (Bool.or_eq_true _ _).mp ok with present | clear
  · exact present
  · have active := reachable hit
    rw [extract (by cases all <;> decide)] at active
    have test : (1 <<< flag all : Nat).testBit (flag all) = true := by cases all <;> decide
    have lane := bit (width := 16) (d := 12) (i := i) hi test
    have eq := congrArg (fun n => Nat.testBit n (16*i + flag all)) (of_decide_eq_true clear)
    simp only [Nat.testBit_and,active,lane,Bool.true_and] at eq
    simp at eq

/-- A reference is made here or in the body of a direct callee.
The gated edges must be justified separately for the restricted case. -/
inductive Origin (all : Bool) (r : Nat) : Nat → Prop
  | here {u} : Ref u r → Origin all r u
  | down {u v} : (Edge ordinary u v ∨ (all = true ∧ Edge gated u v)) →
      Origin all r v → Origin all r u

theorem support {all : Bool} {r u : Nat} (used : Origin all r u)
    (hit : Reach all u) : r ∈ supported count (supportMask all) := by
  induction used with
  | here h => exact retained hit h
  | down e _ ih => exact ih (.call hit e)

def mentioned (all : Bool) : Mask
  | .reg r => Origin all r root
  | _ => True

private theorem allowed {all : Bool} {k : Cell} (uses : mentioned all k) :
    covers (supported count (supportMask all)) k := by
  cases k with
  | reg r => exact support (all := all) (u := root) (r := r) uses .first
  | _ => trivial

theorem bounds {all : Bool} {p : Code} (calls : Bounded (mentioned all) p) :
    Bounded (covers (supported count (supportMask all))) p := by
  induction p with
  | done | fault => trivial
  | ask k next ih => exact ⟨allowed calls.1, fun v => ih v (calls.2 v)⟩
  | put k args f next ih =>
    exact ⟨allowed calls.1, fun _ h => allowed (calls.2.1 _ h), ih calls.2.2⟩

variable {S : Type} {m : Machine S} {d : Decoder S} {s a : S} {n : Nat}

/-- This unary condition relates decoded semantic effects to direct
references and call edges. It has no support-list membership premise. -/
def Effects (d : Decoder S) (all : Bool) (domain : View → Prop) : Prop :=
  ∀ v, domain v → Bounded (mentioned all) (d.code v)

theorem dispatch {all : Bool} {domain : View → Prop} (effects : Effects d all domain) :
    Dispatch d count (supportMask all) domain :=
  fun v h => bounds (effects v h)

theorem unfiltered (faithful : Faithful m d) (effects : Effects d true (fun _ => True))
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excludedAll (d.cells s) (d.cells a)) (length : Nat) :
    HiddenSupport.Independent m d s a length HiddenRegisters.excludedAll :=
  HiddenSupport.unfiltered faithful (dispatch effects) same change length

theorem restricted (faithful : Faithful m d) (effects : Effects d false HiddenSupport.selected)
    (paths : Visits m s n HiddenSupport.selected) (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    HiddenSupport.Independent m d s a n HiddenRegisters.excluded ∧
      Visits m a n HiddenSupport.selected :=
  HiddenSupport.restricted faithful (dispatch effects) paths same change

theorem publication {fixed : SegmentRetail.Bytes} {t : S} (faithful : Faithful m d)
    (effects : Effects d false HiddenSupport.selected)
    (paths : Visits m s 20069979 HiddenSupport.selected)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a))
    (reference : run m 20069979 s = some t) (final : m.view t = SegmentRetail.point fixed 33) :
    ∃ b, run m 20069979 a = some b ∧ m.view b = m.view t ∧
      ∀ p, SegmentRetail.onResult p → (m.view b).mem p =
        some (SegmentRetail.octet SegmentRetail.output (p.toNat-0x330000fa0)) :=
  HiddenSupport.publication faithful (dispatch effects) paths same change reference final

/-- Synthetic controls include a transfer from a restricted caller
to an unfiltered-only callee, then an unfiltered transfer to a node in
neither closure. Tests include a bad transfer in lane 255 and a reference in lane
4095 of an omitted register. -/
theorem controls :
    edgeOK 3 (7 + (10 <<< 16)) = false ∧ edgeOK 2 (7 + (10 <<< 16)) = true ∧
    edgeOK 2 (6 + (8 <<< 16)) = false ∧
    edgeOK 3 ((7 + (10 <<< 16)) <<< 8160) = false ∧
    edgeOK 3 (7 <<< 8192) = false ∧
    permit false 992 7 = false ∧ permit true 992 7 = true ∧
    permit true 162 (7 <<< 65520) = false := by decide

#print axioms bit
#print axioms extract
#print axioms propagate
#print axioms rootBits
#print axioms edges
#print axioms reachable
#print axioms references
#print axioms retained
#print axioms support
#print axioms bounds
#print axioms dispatch
#print axioms unfiltered
#print axioms restricted
#print axioms publication
#print axioms controls
end NiuePay.HiddenClosure
