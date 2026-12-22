import DecodeLeaves
import BindingStep

/-! Integrate the erased terminal calls with the real decoder and
wrapper simulation. The terminal bodies use only three feature bits,
NZCV, the T32 predicate, the IT register and the stored condition.
The branch on the formal condition tests a different value. -/
namespace NiuePay.TopControl.Terminal
open Relation Dispatch.Binding
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

structure Plan where
  test : Bool
  guards : List Leaves.Guard
  last : Leaves.Leaf

structure Predicates where
  passed : List (List Bool)
  inside : List (List Bool)
  deriving DecidableEq

/-- The external machine view supplies three feature queries and
the outcomes of reading the flags and current instruction set. -/
structure Machine where
  nzcv : Fin 16
  thumbMode : Bool
  trace : Bool
  clrbhb : Bool
  sb : Bool

structure Answers where
  passed : Bool
  inside : Bool
  machine : Machine

def answers (table : Predicates) (m : Machine) (cond it : Nat) : Option Answers := do
  let pass ← table.passed[m.nzcv.val]?
  let row ← table.inside[m.thumbMode.toNat]?
  let ok ← pass[cond]?
  let active ← row[it]?
  return ⟨ok,active,m⟩

def ask (a : Answers) : Leaves.Calls Unit where
  read q _ := (match q with
    | .conditionPassed => a.passed
    | .inIT => a.inside
    | .haveTrace => a.machine.trace
    | .haveCLRBHB => a.machine.clrbhb
    | .haveSB => a.machine.sb, ())
  finish _ := .raised () (.other 3)

variable {α β γ : Type} {R : α → β → Prop}

def done (w : World α) : Leaves.Reply Unit → Outcome α
  | .normal _ => .ok w 0 0
  | .raised _ .assertion => .outside .contract
  | .raised _ .undefined => .thrown w ⟨1,0⟩
  | .raised _ .unpredictable => .thrown w ⟨2,0⟩
  | .raised _ (.other k) => .thrown w ⟨k,0⟩

def enter (generated : Bool) (p : Plan) (t : Predicates)
    (view : World α → Machine) (args : List Nat) (w : World α) : Outcome α :=
  match answers t (view w) (w.reg .cond) (w.reg .it) with
  | none => .outside .contract
  | some a =>
    let condition := args.headD 0
    let h := ask a
    let f := if generated then Leaves.emitted h condition p.guards
             else Leaves.sail h condition p.last p.guards
    done w (Leaves.wrap h p.test f ())

theorem exits {c : World α} {s : World β} (st : State R c s) (r : Leaves.Reply Unit) :
    Result R (done c r) (done s r) := by
  cases r with
  | normal => exact .ok st _ _
  | raised _ why =>
    cases why with
    | assertion => exact .outside _
    | undefined | unpredictable | other => exact .thrown st _

theorem body {c : World α} {s : World β} (st : State R c s)
    (p : Plan) (t u : Predicates) (same : t = u)
    (v : World α → Machine) (w : World β → Machine) (obs : v c = w s) (xs : List Nat) :
    Result R (enter true p t v xs c) (enter false p u w xs s) := by
  subst u
  unfold enter
  rw [obs,st.regs]
  cases answers t (w s) (s.reg .cond) (s.reg .it) with
  | none => exact .outside _
  | some a =>
    simp only [if_true,Bool.false_eq_true,if_false]
    rw [Leaves.decoder _ _ _ _ p.last]
    exact exits st _

def install (table : String → Option Plan) (generated : Bool) (t : Predicates)
    (view : World α → Machine) (other : Execute α) : Execute α :=
  fun fn xs w =>
    match table fn with
    | some p => enter generated p t view xs w
    | none => other fn xs w

/-- No premise on an execution routine supplied by the terminal table.
A missing plan delegates to the remaining decoder semantics. -/
structure Remaining (table : String → Option Plan) (R : α → β → Prop)
    (first : Execute α) (second : Execute β)
    (externalC : Handler α) (externalS : Handler β)
    (viewC : World α → Machine) (viewS : World β → Machine) : Prop where
  read : ∀ c s, State R c s → viewC c = viewS s
  body : ∀ symbol isa word before after fn args,
    instructionSet symbol = some isa →
    Dispatch.decode false isa word before = (after,.call fn args) →
    table fn = none →
    ∀ q ∈ candidates isa word, q.handler = fn →
      (q.params.map Formal.sail).Nodup → (q.params.map Formal.c).Nodup →
    ∀ locals frame, loadSail q.params args = some locals → loadC q.params args = some frame →
      Preserved q.params args locals frame →
    ∀ c s, State R c s → c.see = after → Result R (first fn args c) (second fn args s)
  external : ∀ sym xs, instructionSet sym = none →
    ∀ c s, State R c s → Result R (externalC sym xs c) (externalS sym xs s)

variable {table : String → Option Plan} {first : Execute α} {second : Execute β}
    {externalC : Handler α} {externalS : Handler β}
    {viewC : World α → Machine} {viewS : World β → Machine}

theorem restrict (h : Remaining table R first second externalC externalS viewC viewS)
    {t u : Predicates} (eq : t = u) :
    BodyDuties R (install table true t viewC first) (install table false u viewS second)
      externalC externalS := by
  refine ⟨?_,h.external⟩
  intro symbol isa word before after fn args mode call q mem name ds dc ls fs hs hc good c s st current
  unfold install
  cases selected : table fn with
  | some p => exact body st p t u eq viewC viewS (h.read c s st) args
  | none =>
    exact h.body symbol isa word before after fn args mode call selected q mem name ds dc ls fs
      hs hc good c s st current

#print axioms exits
#print axioms body
#print axioms restrict
end NiuePay.TopControl.Terminal
