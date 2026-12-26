import SemanticsABI
import SemanticsThreaded
import SemanticsBodies

/-! The LLVM body theorems in the form of `SemanticsThreaded.Duties.body`.
The heap persists. `Rest` is any relation on the remaining state that reads
only bytes outside the nine register cells. It may follow pointers and may
be satisfied by infinitely many states. -/
namespace NiuePay.SemanticsBodyDuty
open SemanticsPending SemanticsDecode SemanticsMachine SemanticsImage SemanticsBodies
open SemanticsThreaded (Ends)
set_option autoImplicit false
noncomputable section

variable {α : Type}

/-- Bytes of live regions outside the nine named register cells. -/
def Outside (l : Layout) (x : Nat) : Prop :=
  (∃ p ∈ l.regions, Contains p x) ∧ ∀ i, i < 9 → ¬ Contains ⟨l.place i,8⟩ x

structure Representation (l : Layout) (α : Type) where
  view : Input α → Regs
  put : Input α → Regs → Input α
  read : ∀ t r, view (put t r) = r
  Rest : Input α → Heap → Prop
  footprint : ∀ t r h k, (∀ x, Outside l x → k x = h x) → Rest t h → Rest (put t r) k
  flag : Nat
  apart : Outside l flag

variable {l : Layout}

def Representation.Holds (p : Representation l α) (t : Input α) (h : Heap) : Prop :=
  Represents l h (p.view t) ∧ p.Rest t h

/-- The compiled body as one phase of the threaded machine. Every stop other
than a return is a failure, including exhaustion of the observation bound. -/
def phase (l : Layout) (text : Nat → Word) (name : String) (depth : Nat) (x : Word) (h : Heap) : Ends Heap :=
  match invoke (bytes l) (program text) 8 depth name [x] ⟨h,[],0⟩ with
  | .ok (_,s) => .to s.heap
  | .error _ => .fails

/-- Target, call depth, Sail operands, machine operand and register clause. -/
inductive Clause : String → Nat → List Scalar.Arg → Word → (Regs → Regs) → Prop
  | cfinv (x) : Clause Cfinv 1 [.unit] x Sail.cfinv
  | axflag (x) : Clause Axflag 1 [.unit] x Sail.axflag
  | xaflag (x) : Clause Xaflag 1 [.unit] x Sail.xaflag
  | setpan (v : BitVec 1) : Clause Setpan 1 [.word 1 v.toNat] (wide v) (Sail.setpan v)
  | sevl (x) : Clause Sevl 2 [.unit] x Sail.sevl

theorem outcome {base : Nat → Nat} (link : Linked l base) (text : Nat → Word) {h : Heap}
    {name : String} {depth : Nat} {args : List Scalar.Arg} {x : Word} {f : Regs → Regs}
    (clause : Clause name depth args x f) {s : Regs} (rep : Represents l h s) :
    ∃ writes : List Nat, (∀ i ∈ writes, i < 9) ∧
      Outcome l 32 (fun v k => v = 0 ∧ Represents l k (f s) ∧ Writes writes l h k)
        (invoke (bytes l) (program text) 8 depth name [x] ⟨h,[],0⟩) := by
  cases clause with
  | cfinv => exact ⟨[0],by decide,SemanticsBodies.cfinv link rep text x⟩
  | axflag => exact ⟨[0,1,2,3],by decide,SemanticsBodies.axflag link rep text x⟩
  | xaflag => exact ⟨[0,1,2,3],by decide,SemanticsBodies.xaflag link rep text x⟩
  | setpan v => exact ⟨[6],by decide,SemanticsBodies.setpan link rep text v⟩
  | sevl => exact ⟨[7],by decide,SemanticsBodies.sevl link rep text x⟩

/-- From any represented heap each body returns, satisfies its Sail clause,
restores the representation for the next call and keeps the exception flag. -/
theorem duty (p : Representation l α) {base : Nat → Nat} (link : Linked l base) {stack : Nat}
    (room : Roomy l stack 32) (text : Nat → Word) {t : Input α} {h : Heap} (holds : p.Holds t h)
    {name : String} {depth : Nat} {args : List Scalar.Arg} {x : Word} {f : Regs → Regs}
    (clause : Clause name depth args x f) :
    ∃ post, phase l text name depth x h = .to post ∧ p.Holds (p.put t (f (p.view t))) post ∧
      SemanticsABI.pending p.flag post = SemanticsABI.pending p.flag h := by
  obtain ⟨writes,small,out⟩ := outcome link text clause holds.1
  obtain ⟨v,s,ran,_,rep,quiet⟩ := returns room out
  have same : ∀ a, Outside l a → s.heap a = h a :=
    fun a away => quiet a away.1 fun i mem => away.2 i (small i mem)
  refine ⟨s.heap,by simp only [phase,ran],⟨by rw [p.read]; exact rep,
    p.footprint t _ h _ same holds.2⟩,?_⟩
  simp only [SemanticsABI.pending,SemanticsABI.octet,same p.flag p.apart]

/-- The body relation that the clauses give to unrestricted Sail. -/
def permitted (p : Representation l α) (name : String) (args : List Scalar.Arg) (t : Input α)
    (v : Answer α) : Prop :=
  ∃ depth x f, Clause name depth args x f ∧ v = .ok (p.put t (f (p.view t)))

/-- A returned or raised answer in the heap after a body. -/
def Representation.Encoded (p : Representation l α) (h : Heap) : Answer α → Prop
  | .ok t => p.Holds t h ∧ SemanticsABI.pending p.flag h = false
  | .thrown _ _ => False

/-- The conclusion that `Duties.body` asks of a returned call. The clear flag
also discharges its condition on unchecked exits. -/
theorem body (p : Representation l α) {base : Nat → Nat} (link : Linked l base) {stack : Nat}
    (room : Roomy l stack 32) (text : Nat → Word) {t : Input α} {h : Heap} (holds : p.Holds t h)
    (clear : SemanticsABI.pending p.flag h = false)
    {name : String} {depth : Nat} {args : List Scalar.Arg} {x : Word} {f : Regs → Regs}
    (clause : Clause name depth args x f) :
    ∃ post, phase l text name depth x h = .to post ∧
      (∃ v, permitted p name args t v ∧ p.Encoded post v) ∧
      SemanticsABI.pending p.flag post = false := by
  obtain ⟨post,ran,kept,flag⟩ := duty p link room text holds clause
  exact ⟨post,ran,⟨_,⟨depth,x,f,clause,rfl⟩,kept,flag.trans clear⟩,flag.trans clear⟩

/-- The heap of one body is the entry heap of the next, for any sequence. -/
inductive Runs (l : Layout) (text : Nat → Word) (p : Representation l α) : Input α → Heap → Input α → Heap → Prop
  | done (t h) : Runs l text p t h t h
  | call {t h post u k name depth args x f} (clause : Clause name depth args x f)
      (ran : phase l text name depth x h = .to post)
      (rest : Runs l text p (p.put t (f (p.view t))) post u k) : Runs l text p t h u k

theorem threaded (p : Representation l α) {base : Nat → Nat} (link : Linked l base) {stack : Nat}
    (room : Roomy l stack 32) (text : Nat → Word) {t u : Input α} {h k : Heap} (holds : p.Holds t h)
    (runs : Runs l text p t h u k) :
    p.Holds u k ∧ SemanticsABI.pending p.flag k = SemanticsABI.pending p.flag h := by
  induction runs with
  | done => exact ⟨holds,rfl⟩
  | call clause ran _ ih =>
    obtain ⟨_,eq,kept,flag⟩ := duty p link room text holds clause
    cases ran.symm.trans eq
    obtain ⟨last,bit⟩ := ih kept
    exact ⟨last,bit.trans flag⟩

/-- The premises have an instance for every input, whatever its depth. The
state outside the eight registers is not read from this sample heap. -/
def sampleRepresentation : Representation sample Regs where
  view t := t.state.2
  put t r := {t with state := (t.state.1,r)}
  read _ _ := rfl
  Rest _ _ := True
  footprint _ _ _ _ _ _ := trivial
  flag := 4096
  apart := by
    refine ⟨⟨⟨4096,256⟩,by simp [sample],by simp [Contains]⟩,fun i lt => ?_⟩
    have all : ∀ i, i < 9 → 4096 < sample.place i := by decide
    have := all i lt
    simp only [Contains]
    omega

theorem sample_holds (t : Input Regs) :
    sampleRepresentation.Holds t (sampleHeap t.state.2) ∧
      Linked sample sampleBase ∧ Roomy sample 8192 32 :=
  ⟨⟨sample_state _,trivial⟩,sample_linked,sample_roomy 32 (by decide)⟩

/-- These targets are real entries of the reconstructed decoder table. -/
theorem targets : ∀ name ∈ [Cfinv,Axflag,Xaflag,Setpan,Sevl],
    name ∈ InnerExitIndex.names ∧ name ∈ InnerJoin.inventory.map (·.target) := by
  decide +kernel

theorem decoders : (InnerJoin.inventory.filter fun d =>
    [Cfinv,Axflag,Xaflag,Setpan,Sevl].contains d.target).length = 8 := by decide +kernel

#print axioms outcome
#print axioms duty
#print axioms body
#print axioms threaded
#print axioms sample_holds
#print axioms targets
#print axioms decoders
end
end NiuePay.SemanticsBodyDuty
