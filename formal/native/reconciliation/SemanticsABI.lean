import SemanticsLink
import SemanticsPending

/- A byte-level interface for a matched-policy wrapper proof. Keep the
   register layout and the variable-sized payload decoder explicit.
   Exception flags and the four-byte enum follow the Darwin LP64 object. -/
namespace NiuePay.SemanticsABI
open SemanticsPending SemanticsDecode InnerCompletion InnerCleanup
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

def kinds := ["ConstrainedUnpredictable","ExceptionTaken","ImplementationDefined",
              "ReservedEncoding","SError","See","Undefined","Unpredictable"]

def octet (h : Heap) (a : Nat) := ((h a).getD 0).toNat
def pending (a : Nat) (h : Heap) := (octet h a).testBit 0

def le32 (a : Nat) (h : Heap) :=
  octet h a + 256 * (octet h (a+1) + 256 * (octet h (a+2) + 256 * octet h (a+3)))

def install (h : Heap) (a : Nat) (k : UInt8) :=
  store (store (store (store h a (some k)) (a+1) (some 0)) (a+2) (some 0)) (a+3) (some 0)

theorem readKind (h : Heap) (a : Nat) (k : UInt8) :
    le32 a (install h a k) = k.toNat := by
  simp [le32,octet,install,store]

def window (visible : List Span) (h : Heap) : Heap :=
  fun i => if visible.any (fun p => decide (p.base ≤ i ∧ i < p.base+p.size)) then h i else none

theorem window_eq {ps : List Span} {h k : Heap} (pres : Preserved ps h k) :
    window ps k = window ps h := by
  funext i
  simp only [window]
  split
  · rename_i seen
    obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp seen
    have hi : p.base ≤ i ∧ i < p.base+p.size := of_decide_eq_true hit
    exact pres p mem i hi
  · rfl

variable {α : Type}

structure Image (α : Type) where
  regs : List Span
  flag : Nat
  exception : Nat
  strings : List Span
  decode : Heap → Input α
  readFault : String → Heap → String × String
  init : Input α → Heap
  destroy : Heap → List Write
  invoke : String → List Scalar.Arg → Heap → Heap
  sail : String → List Scalar.Arg → Input α → Answer α

variable (d : Image α)

def occupied := ⟨d.flag,1⟩ :: ⟨d.exception,16⟩ :: (d.regs ++ d.strings)

def machine (h : Heap) := d.decode (window d.regs h)
def enter (x : Input α) := store (d.init x) d.flag (some 0)
def drop (h : Heap) := (d.destroy h).foldl perform h

def fault (h : Heap) : InnerPaths.Fault :=
  let visible := window (occupied d) h
  match kinds[le32 d.exception visible]? with
  | none => .failed "unknown tag"
  | some name =>
    let (arg,span) := d.readFault name visible
    .error name arg span

/-- Arbitrary external byte writes, disjoint only from the flag. -/
def foreign (x y : Bool) : Prop :=
  ∃ (h : Heap) (edits : List Write), (∀ w ∈ edits, Allowed [⟨d.flag,1⟩] w) ∧
    x = pending d.flag h ∧ y = pending d.flag (edits.foldl perform h)

def runtime : Runtime α Heap :=
  ⟨machine d,pending d.flag,fault d,drop d,foreign d,
    fun name args h k => k = d.invoke name args h⟩

def cpu : CPU α Heap := ⟨d.sail,runtime d,enter d,d.invoke⟩

structure Storage (d : Image α) : Prop where
  apart : ∀ p ∈ d.regs, ¬ Contains p d.flag
  load : ∀ x, machine d (d.init x) = x
  clean : ∀ h w, w ∈ d.destroy h → Allowed (occupied d) w

theorem start (x : Input α) : (runtime d).flag (enter d x) = false := by
  simp [runtime,enter,store,pending,octet]

theorem loaded (law : Storage d) (x : Input α) : machine d (enter d x) = x := by
  have h : Preserved d.regs (d.init x) (enter d x) := by
    intro p mem i hit
    have ne : i ≠ d.flag := fun eq => law.apart p mem (eq ▸ hit)
    simp [enter,store,ne]
  exact (congrArg d.decode (window_eq h)).trans (law.load x)

theorem foreignFlag {x y : Bool} (call : foreign d x y) : y = x := by
  obtain ⟨h,edits,safe,rfl,rfl⟩ := call
  have h' := cleanup edits [⟨d.flag,1⟩] h safe ⟨d.flag,1⟩ (by simp) d.flag (by simp [Contains])
  simp [pending,octet,h']

theorem stable (law : Storage d) : Preserves (runtime d) := by
  have kept (h : Heap) : Preserved (occupied d) h (drop d h) :=
    cleanup _ _ h (law.clean h)
  constructor
  · intro x y
    exact foreignFlag d
  · intro h
    have stableRegs : Preserved d.regs h (drop d h) := by
      intro p mem
      exact kept h p (by simp [occupied,mem])
    exact congrArg d.decode (window_eq stableRegs)
  · intro h
    have same := kept h ⟨d.flag,1⟩ (by simp [occupied]) d.flag (by simp [Contains])
    change pending _ (drop _ h) = pending _ h
    simp [pending,octet,same]
  · intro h _
    change fault d (drop d h) = fault d h
    simp only [fault,window_eq (kept h)]

structure Bodies (d : Image α) : Prop where
  effects : ∀ j args h, pending d.flag h = false →
    result (runtime d) (d.invoke (InnerChain.decoder j).target args h) =
      d.sail (InnerChain.decoder j).target args (machine d h)
  trace : ∀ j, SemanticsLink.Trace (cpu d) (InnerChain.decoder j).target

theorem laws (storage : Storage d) (bodies : Bodies d) : SemanticsLink.Laws (cpu d) := by
  refine ⟨stable d storage,loaded d storage,start d,fun _ _ _ => rfl,?_,bodies.trace⟩
  intro j args h k clear invoked
  change k = d.invoke _ args h at invoked
  subst k
  exact bodies.effects j args h clear

theorem steps (m : Model α Heap) (attached : m.cpu = cpu d)
    (storage : Storage d) (bodies : Bodies d) (other : TopControl.Handler α) (depth count : Nat) :
    TopControl.Relation.record (TopControl.run TopControl.patched (handlers m other true) depth .step []) count =
    TopControl.Relation.record (TopControl.run TopControl.sail (handlers m other false) depth .step []) count :=
  SemanticsLink.steps m (attached.symm ▸ laws d storage bodies) other depth count

#print axioms readKind
#print axioms window_eq
#print axioms start
#print axioms loaded
#print axioms foreignFlag
#print axioms stable
#print axioms laws
#print axioms steps
end
end NiuePay.SemanticsABI
