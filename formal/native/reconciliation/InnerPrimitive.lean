import InnerReplyRows
import ScalarTrialAnswers
namespace NiuePay.InnerPrimitive
open InnerPaths OperandSites OperandMachine
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
noncomputable section
variable {σ : Type}

/-- The C loop tests its upper bound once after the final unsuccessful bit.
    Both paths return five on an all-zero input. -/
def low (c : Bool) (x : BitVec 5) : Int :=
  if c then (Scalar.scan true 5 x.toNat 0 6).getD (-1)
  else (Scalar.findSet false x).getD 5

theorem scan (x : BitVec 5) :
    Scalar.scan true 5 x.toNat 0 6 = some (low false x) ∧ low true x = low false x := by
  exact ⟨(Scalar.low_all x).1,by simp [low,(Scalar.low_all x).1]⟩

def read (m : Machine σ) (c : Bool) (s : Store σ) (key : String) (xs : List Int) : Int :=
  match xs with
  | [x] =>
    if key = "lowest" ∧ 0 ≤ x ∧ x < 32 then low c (BitVec.ofNat 5 x.toNat)
    else m.read s key xs
  | _ => m.read s key xs

def concrete (m : Machine σ) (c : Bool) : Machine σ := {m with read := read m c}

theorem responses (m : Machine σ) : concrete m true = concrete m false := by
  have eq : low true = low false := funext fun x => (scan x).2
  have same : read m true = read m false := by
    funext s k xs
    unfold read
    rw [eq]
  simp only [concrete,same]

theorem paired (m : Machine σ) (h : Implements m) : Implements (concrete m false) := h

theorem traces (m : Machine σ) (h : Implements m) (code : Code) (x : InnerLengths.Exit)
    (s : Store σ) :
    follow (concrete m true) code true x s = follow (concrete m false) code false x s := by
  rw [responses]
  exact same_path _ (paired m h) _ _ _

theorem five (m : Machine σ) (c : Bool) (s : Store σ) (x : BitVec 5) :
    (concrete m c).read s "lowest" [x.toNat] = ((Scalar.findSet false x).getD 5 : Nat) := by
  have lt : (x.toNat:Int) < 32 := by have := x.isLt; omega
  have nn : (0:Int) ≤ x.toNat := by omega
  cases c <;> simp [concrete,read,lt,nn,low,(Scalar.low_all x).1]

/-- Normal fetch results. The register bits denote the values sampled at
    the two tests, with the first returned memory halfword as input. -/
structure Fetch where
  nrw : Bool
  thumb : Bool
  half : BitVec 16

def encoding (f : Fetch) (c : Bool) : Nat :=
  if !f.nrw then 0 else if f.thumb then
    let top := if c then (f.half.toNat >>> 11) % 32 else f.half.toNat / 2^11 % 32
    if top < 29 then 2 else 3
  else 1

theorem encodings (f : Fetch) : encoding f true = encoding f false := by
  simp [encoding,Nat.shiftRight_eq_div_pow]

def T16 (r : Registers) (f : Fetch) :=
  encoding f false = 2 ∧ r.aarch32 = f.nrw ∧ r.word.toNat = f.half.toNat

theorem architecture (r : Registers) (f : Fetch) (hit : T16 r f) :
    r.aarch32 = true ∧ f.thumb = true ∧ encoding f true = 2 ∧
    InnerBuiltin.requires r .it := by
  obtain ⟨gate,stable,_⟩ := hit
  cases n : f.nrw <;> cases t : f.thumb <;>
    simp [encoding,n,t] at gate
  rw [encodings]
  simp [InnerBuiltin.requires,stable,n,encoding,t,gate]

/-- Keep the actual assertion in UsingAArch32 even for a feature vector
    in which no EL supports AArch64. -/
def inIT (r : Registers) (c : Bool) : Option Bool := do
  let a := r.aarch32
  if !ExecutionHelpers.supports c r.features then guard a
  let isa : Nat := if a then (if r.t then 2 else 1) else 0
  if isa == 2 then
    return if c then (r.it.toNat &&& 15) != 0 else r.it.toNat % 16 != 0
  return false

theorem it (r : Registers) (h : InnerBuiltin.requires r .it) (c : Bool) :
    inIT r c = some ((r.aarch32 && r.t) && (r.it.toNat % 16 != 0)) := by
  have mask : ∀ x : BitVec 8, x.toNat &&& 15 = x.toNat % 16 := by decide
  unfold InnerBuiltin.requires at h
  cases c <;> cases a : r.aarch32 <;> cases t : r.t <;>
    cases e : ExecutionHelpers.supports false r.features <;>
    simp [inIT,ExecutionHelpers.supports_eq,a,t,e,mask] at h ⊢ <;> rfl

theorem operand (r : Registers) (f : Fetch) (gate : T16 r f) (e : Scalar.Inputs)
    (mode : e.t32 = (r.aarch32 && r.t)) (reg : e.it = r.it) :
    inIT r false = some (Scalar.inIT e).src ∧ inIT r true = (Scalar.inIT e).dst := by
  have h := (architecture r f gate).2.2.2
  rw [it r h,it r h,(ScalarTrials.reply e).1,(ScalarTrials.reply e).2,mode,reg]
  exact ⟨rfl,rfl⟩

inductive Reason where | lowest | thumb

def pre (r : Registers) (f : Fetch) : Reason → Prop
  | .lowest => True
  | .thumb => T16 r f

structure Witness where
  decoder : String
  ordinal : Nat
  reason : Reason
  code : Code
  site : Site
  valid : ∀ {α : Type} (m : Machine α) (c : Bool) (s t : Store α) (r : Registers) (f : Fetch),
    m.lengths.word = r.word.toNat →
    source (concrete m c) code.early s = .ok t → pre r f reason → atCall site r

def guarded (x : InnerGuarded.Ticket) (v : Reason)
    (which : x.mode = match v with | .lowest => .imm5 | .thumb => .it) : Witness where
  decoder := x.decoder
  ordinal := x.ordinal
  reason := v
  code := x.code
  site := x.site
  valid := by
    intro α m c s t r f word ok entry
    apply InnerGuarded.available x (concrete m c) s t r ok
    rw [which]
    refine ⟨word,?_⟩
    cases v with
    | lowest => exact five m c
    | thumb => exact (architecture r f entry).2.2.2

def builtin (i : Fin 4817) (x : InnerBuiltin.Ticket) (which : x.mode = .it)
    (hit : InnerBuiltin.table[i.val]? = some [x]) : Witness where
  decoder := x.decoder
  ordinal := x.localIndex
  reason := .thumb
  code := x.code
  site := InnerBuiltin.site i x
  valid := by
    intro α m c s t r f word ok entry
    apply InnerBuiltin.enough i [x] x r hit (List.mem_singleton.mpr rfl)
    rw [which]
    exact (architecture r f entry).2.2.2

def reply (i : Fin 4817) (x : InnerReplies.Ticket) (which : x.mode = .it)
    (hit : InnerReplies.table[i.val]? = some [x]) : Witness where
  decoder := x.decoder
  ordinal := x.localIndex
  reason := .thumb
  code := x.code
  site := InnerReplies.site i x
  valid := by
    intro α m c s t r f word ok entry
    apply InnerReplies.enough i [x] x r hit (List.mem_singleton.mpr rfl)
    rw [which]
    exact (architecture r f entry).2.2.2

#print axioms scan
#print axioms responses
#print axioms paired
#print axioms traces
#print axioms five
#print axioms encodings
#print axioms architecture
#print axioms it
#print axioms operand
end
end NiuePay.InnerPrimitive
