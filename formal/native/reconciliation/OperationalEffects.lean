import OperationalMachine

/-! Relate operational execution to fault-aware dependency trees. Only a
successful A64 instruction may continue. In particular a change of mode
can affect the outcome and is itself a demand. Code selection receives
a visible view and a little-endian instruction word. Every script has a
faithful decoder, independently of any graph or successful execution. -/
namespace NiuePay.OperationalEffects
open SegmentReplay (View Machine run)
open HiddenState (Cell Mask Bounded Decoder Faithful)
open OperationalMachine
open HiddenSupport (fetch)
open HiddenDispatch (mentions)
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Body where
  regions : List HeapSafety.Region
  code : Script

abbrev Program := View → Nat → Body
def slots (v : View) : Slots := ⟨v,fun _ => 0⟩

def afterFetch (p : Program) (v : View) (x : Banks) : Outcome CPU :=
  match fetch v with
  | none => ([],none)
  | some w => execute (p v w).regions (p v w).code (slots v,x)

def cycle (p : Program) (s : CPU) : Outcome CPU :=
  let n := s.banks.control 27
  let r := if n = 0 then afterFetch p s.view s.banks else ([],none)
  (.read (.control 27) n :: r.1,r.2)

def machine (p : Program) : Machine CPU where
  step := fun s => (cycle p s).2
  view := CPU.view
  allowed := fun s => s.banks.control 27 = 0

def decode (p : Program) (v : View) : HiddenState.Code :=
  .ask (.control 27) fun n =>
    if n = 0 then
      match fetch v with
      | none => .fault
      | some w => compile (p v w).regions (p v w).code (slots v)
    else .fault

def decoder (p : Program) : Decoder CPU where
  cells := fun s => s.banks.cells
  code := decode p

/-- Equality includes all hidden bank contents and all projected reads
and writes. An instruction that traps after an earlier store still
reports the attempted execution prefix. -/
theorem exactStep (p : Program) (s : CPU) :
    HiddenState.eval (decode p s.view) s.banks.cells = observe (cycle p s) := by
  rw [decode,HiddenState.eval,cycle]
  simp only [Banks.cells]
  by_cases h : s.banks.control 27 = 0
  · simp only [h,if_true,afterFetch]
    cases fetch s.view with
    | none => rfl
    | some w =>
      simp only [refinement,observe]
      rfl
  · simp only [if_neg h]
    rfl

theorem faithful (p : Program) : Faithful (machine p) (decoder p) := by
  intro s
  exact (congrArg Prod.snd (exactStep p s)).symm

theorem actions (p : Program) (s : CPU) :
    HiddenState.actions (machine p) (decoder p) s = (cycle p s).1.filterMap action :=
  congrArg Prod.fst (exactStep p s)

theorem fault (p : Program) (s : CPU) :
    (machine p).step s = none ↔
      (HiddenState.eval (decode p s.view) s.banks.cells).2 = none := by
  rw [exactStep,observe,machine,Option.map_eq_none_iff]

/-- A successful multi-instruction execution has a single ordered event
stream. The first fault terminates both runs. -/
def executeMany (p : Program) : Nat → CPU → Outcome CPU
  | 0, s => ([],some s)
  | n+1, s => join (cycle p s) (executeMany p n)

theorem steps (p : Program) (n : Nat) (s : CPU) :
    (executeMany p n s).2 = run (machine p) n s ∧
    (executeMany p n s).1.filterMap action = HiddenState.history (machine p) (decoder p) n s := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [executeMany,run,HiddenState.history,actions]
    rw [show (machine p).step s = (cycle p s).2 from rfl]
    cases h : (cycle p s).2 with
    | none => simp [join,h]
    | some t => simp [join,h,(ih t).1,(ih t).2]

def root : Op → Option Cell
  | .read k _ | .write k _ => some k.key
  | .peek p _ | .poke p _ => some (.reg p.owner)
  | _ => none

def authorized (allow : Mask) : Script → Prop
  | .finish | .trap => True
  | .issue op tail => (∀ k, root op = some k → allow k) ∧ authorized allow tail
  | .branch _ l r => authorized allow l ∧ authorized allow r

/-- A syntactic origin condition on direct names. A successful
indirection demands the named root before addressing the private heap.
This condition does not mention the compiler or hidden-action trace. -/
def Sourced (p : Program) : Prop :=
  ∀ v w, fetch v = some w → authorized (mentions true w) (p v w).code

theorem bounded {w : Nat} {p : Script} (h : authorized (mentions true w) p)
    (rs : List HeapSafety.Region) (s : Slots) :
    Bounded (mentions true w) (compile rs p s) := by
  induction p generalizing s with
  | finish | trap => trivial
  | branch f l r ih il =>
    rw [compile]
    split
    · exact ih h.1 s
    · exact il h.2 s
  | issue op t ih =>
    obtain ⟨allowed,rest⟩ := h
    specialize ih rest
    cases op with
    | pure f => exact ih _
    | read k d => exact ⟨allowed _ rfl,fun _ => ih _⟩
    | write k f => exact ⟨allowed _ rfl,by simp,ih _⟩
    | checkByte e =>
      rw [compile,lower]
      split
      · trivial
      · exact ih _
    | load f d =>
      rw [compile,lower]
      split
      · trivial
      · exact ih _
    | store f g =>
      simp only [compile,lower]
      split
      · trivial
      · exact ih _
    | peek k d =>
      rw [compile,lower,HiddenState.Bounded]
      refine ⟨allowed _ rfl,?_⟩
      intro a
      split
      · trivial
      · exact ⟨trivial,fun _ => ih _⟩
    | poke k f =>
      rw [compile,lower,HiddenState.Bounded]
      refine ⟨allowed _ rfl,?_⟩
      intro a
      split
      · trivial
      · exact ⟨trivial,by simp,ih _⟩

theorem static {p : Program} (source : Sourced p) : HiddenDispatch.Static (decoder p) := by
  intro v w h
  change Bounded _ (decode p v)
  rw [decode,HiddenState.Bounded]
  refine ⟨trivial,?_⟩
  intro n
  split
  · rw [h]
    exact bounded (source v w h) _ _
  · trivial

def mode (s : CPU) := decide (s.banks.control 27 = 0)

theorem direct {p : Program} (source : Sourced p) (s : CPU) (n : Nat) :
    HiddenDispatch.DirectOn (machine p) (decoder p) mode s n := by
  intro i hi t reached w fetched
  by_cases ok : t.banks.control 27 = 0
  · rw [mode,decide_eq_true ok]
    exact HiddenState.branch (static source t.view w fetched) _
  · rw [actions]
    simp only [cycle,if_neg ok,List.filterMap_cons,action,List.filterMap_nil]
    intro e he
    rw [List.mem_singleton.mp he]
    trivial

theorem independent {p : Program} (source : Sourced p) {s a : CPU} {n : Nat}
    (isa : HiddenDispatch.A64 (machine p) mode s n)
    (paths : HiddenState.Visits (machine p) s n HiddenSupport.selected)
    (same : s.view = a.view)
    (change : HiddenState.VaryOnly HiddenRegisters.excluded s.banks.cells a.banks.cells) :
    HiddenSupport.Independent (machine p) (decoder p) s a n HiddenRegisters.excluded ∧
      HiddenState.Visits (machine p) a n HiddenSupport.selected :=
  HiddenDispatch.restrictedOn (faithful p) (direct source _ _) isa paths same change

#print axioms exactStep
#print axioms faithful
#print axioms actions
#print axioms fault
#print axioms steps
#print axioms bounded
#print axioms static
#print axioms direct
#print axioms independent
end NiuePay.OperationalEffects
