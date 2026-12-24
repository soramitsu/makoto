import Std

/-! Decoders with a final unit call removed by the sequential emulator backend.
Preserve tested callbacks, assertions, effects on opaque state, throws and
the special early instruction-exit call. -/
namespace NiuePay.Leaves
set_option autoImplicit false

inductive Guard where
  | assertCond | trace | clrbhb | cond | inside | sb | udf
  deriving DecidableEq
inductive Leaf where
  | pure | clear | stub | isb | sb
  deriving DecidableEq
inductive Query where
  | conditionPassed | haveTrace | haveCLRBHB | inIT | haveSB
inductive Halt where
  | assertion | unpredictable | undefined | other (tag : Nat)
inductive Reply (α : Type) where
  | normal (state : α)
  | raised (state : α) (why : Halt)

structure Calls (α : Type) where
  read : Query → α → Bool × α
  finish : α → Reply α

variable {α : Type}
def thenDo (r : Reply α) (k : α → Reply α) : Reply α :=
  match r with
  | .normal s => k s
  | .raised s f => .raised s f

def sail (h : Calls α) (cond : Nat) (tail : Leaf) : List Guard → α → Reply α
  | [], s =>
    match tail with
    | .pure | .stub => .normal s
    | .clear => clearLocal processor s
    | .isb => barrier true s
    | .sb => barrier false s
  | g::gs, s =>
    let next := sail h cond tail gs
    let endUnless := fun q =>
      let (b,t) := h.read q s
      if b then next t else thenDo (h.finish t) next
    match g with
    | .assertCond => if cond ≠ 15 then next s else .raised s .assertion
    | .trace => endUnless .haveTrace
    | .clrbhb => endUnless .haveCLRBHB
    | .cond => if cond ≠ 14 then .raised s .unpredictable else next s
    | .inside =>
      let (b,t) := h.read .inIT s
      if b then .raised t .unpredictable else next t
    | .sb =>
      let (b,t) := h.read .haveSB s
      if !b then .raised t .undefined else next t
    | .udf => .raised s .undefined
where
  processor : Nat := 0
  clearLocal (_ : Nat) (s : α) : Reply α := .normal s
  barrier (_ : Bool) (s : α) : Reply α := .normal s

/-- A fallthrough continues only in the absence of a pending exception.
An assertion failure is an immediate stop in both projections. -/
def block (h : Calls α) (cond : Nat) (g : Guard) (s : α) : Reply α :=
  let probe := fun q =>
    let (b,t) := h.read q s
    if !b then h.finish t else .normal t
  match g with
  | .assertCond => if cond == 15 then .raised s .assertion else .normal s
  | .trace => probe .haveTrace
  | .clrbhb => probe .haveCLRBHB
  | .cond => if cond == 14 then .normal s else .raised s .unpredictable
  | .inside =>
    let (b,t) := h.read .inIT s
    if b then .raised t .unpredictable else .normal t
  | .sb =>
    let (b,t) := h.read .haveSB s
    if !b then .raised t .undefined else .normal t
  | .udf => .raised s .undefined

def emitted (h : Calls α) (cond : Nat) : List Guard → α → Reply α
  | [], s => .normal s
  | g::gs, s => thenDo (block h cond g s) (emitted h cond gs)

theorem sequence (h : Calls α) (cond : Nat) (last : Leaf) (gs : List Guard) (s : α) :
    emitted h cond gs s = sail h cond last gs s := by
  induction gs generalizing s with
  | nil => cases last <;> rfl
  | cons g gs ih =>
    rw [emitted,sail.eq_def,show emitted h cond gs = sail h cond last gs from funext ih]
    cases g with
    | assertCond => by_cases a : cond = 15 <;> simp [block,thenDo,a]
    | cond => by_cases a : cond = 14 <;> simp [block,thenDo,a]
    | trace =>
      obtain ⟨b,t,hb⟩ : ∃ b t, h.read .haveTrace s = (b,t) := ⟨_,_,rfl⟩
      cases b <;> simp [block,hb,thenDo]
    | clrbhb =>
      obtain ⟨b,t,hb⟩ : ∃ b t, h.read .haveCLRBHB s = (b,t) := ⟨_,_,rfl⟩
      cases b <;> simp [block,hb,thenDo]
    | inside =>
      obtain ⟨b,t,hb⟩ : ∃ b t, h.read .inIT s = (b,t) := ⟨_,_,rfl⟩
      cases b <;> simp [block,hb,thenDo]
    | sb =>
      obtain ⟨b,t,hb⟩ : ∃ b t, h.read .haveSB s = (b,t) := ⟨_,_,rfl⟩
      cases b <;> simp [block,hb,thenDo]
    | udf => rfl

def wrap (h : Calls α) (test : Bool) (f : α → Reply α) (s : α) : Reply α :=
  if test then
    let (b,t) := h.read .conditionPassed s
    if b then f t else .normal t
  else f s

theorem decoder (h : Calls α) (cond : Nat) (test : Bool) (gs : List Guard) (last : Leaf) :
    wrap h test (emitted h cond gs) = wrap h test (sail h cond last gs) := by
  rw [show emitted h cond gs = sail h cond last gs from funext (sequence h cond last gs)]

/-- Compare the vector-insert case labels after the unsigned LowestSetBit
guard. This result concerns case selection, not the computation of indices. -/
def pick (labels : List (Nat × Nat)) (n : Nat) (wide : Bool) :=
  if 3 < n then none else labels.find? fun p => p == (8 * 2^n,if wide then 128 else 64)

theorem vector (n : Nat) (wide : Bool) :
    pick [(8,64),(8,128),(16,64),(16,128),(32,64),(32,128),(64,64),(64,128),
      (128,64),(128,128),(256,64),(256,128)] n wide =
    pick [(8,64),(8,128),(16,64),(16,128),(32,64),(32,128),(64,64),(64,128)] n wide := by
  by_cases h : 3 < n
  · simp [pick,h]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;>
    cases wide <;> decide

#print axioms sequence
#print axioms decoder
#print axioms vector
end NiuePay.Leaves
