import RegisterTables

/-! Security and execution-state reads at the translation announcement.

The descriptor's requested level and PSTATE.EL are independent. A
security query has two possible assertion failures. EL2 and EL3 both
lack AArch32 in the pinned configuration, but the argument passed to
ELStateUsingAArch32 still causes observably ordered reads. -/
namespace NiuePay.ArmSecurity
open AddressRegisters AddressContext
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

inductive Result where
  | mode64 | mode32 | secure | nonsecure | realm | root | disabled | invalidTag
  deriving DecidableEq

inductive Fault where
  | disabled | invalidTag
  deriving DecidableEq

def problem : Result → Option Fault
  | .disabled => some .disabled
  | .invalidTag => some .invalidTag
  | _ => none

inductive Test where
  | generic | enabled | rme | sel2 | nse | ns | legacy
  deriving DecidableEq

inductive Signal where
  | pstate
  | test (name : Test)
  deriving DecidableEq

structure Record where
  answer : Result
  reads : List Signal
  deriving DecidableEq

structure Facts where
  el : Fin 4
  generic : Bool
  enabled : Bool
  rme : Bool
  sel2 : Bool
  nse : Bool
  ns : Bool
  legacy : Bool

def select (s : Facts) : Test → Bool
  | .generic => s.generic
  | .enabled => s.enabled
  | .rme => s.rme
  | .sel2 => s.sel2
  | .nse => s.nse
  | .ns => s.ns
  | .legacy => s.legacy

/-- Programs come from independent path exploration. The explorer forks
again at each repeated read. Execution here makes the answers consistent. -/
inductive Code where
  | done (r : Result)
  | test (name : Test) (off on : Code)
  | level (el0 el1 el2 el3 : Code)
  deriving DecidableEq

def push (x : Signal) (r : Record) : Record := ⟨r.answer, x :: r.reads⟩

def eval (s : Facts) : Code → Record
  | .done r => ⟨r,[]⟩
  | .test k a b => push (.test k) (if select s k then eval s b else eval s a)
  | .level a b c d => push .pstate (match s.el.val with
      | 0 => eval s a
      | 1 => eval s b
      | 2 => eval s c
      | _ => eval s d)

structure Layout where
  nse : Field
  ns : Field
  legacy : Field
  rme : Fin 259
  deriving DecidableEq

def physical : Layout := ⟨⟨62,1⟩,⟨0,1⟩,⟨0,1⟩,232⟩

structure Inputs where
  layout : Layout
  el2 : Code
  el3 : Code
  current : Code

def rule : Code := .test .generic (.done .mode64) (.done .mode64)
def fixed : Record := ⟨.mode64,[.test .generic]⟩

open Signal (pstate test)

/-- With RME, a missing secure EL2 extension forces the effective NS bit
high. The 00 branch tests the extension once more. Without RME, testing
EL2 enablement precedes both the EL3 mode read and the final NS read. -/
def policy (s : Facts) : Record :=
  let start := [pstate,test .rme]
  if s.rme then
    if s.el = 3 then ⟨.root,start⟩ else
    let first := start ++ [test .nse,test .rme,test .sel2] ++
      (if s.sel2 then [test .ns] else [])
    if !s.sel2 || s.ns then ⟨if s.nse then .realm else .nonsecure,first⟩
    else if s.nse then ⟨.invalidTag,first⟩
    else ⟨.secure, first ++ [test .sel2]⟩
  else if s.el = 3 then ⟨.secure,start⟩
  else
    let first := start ++ (if s.el = 2 then [test .enabled] else [])
    if s.el = 2 ∧ s.enabled = false then ⟨.disabled,first⟩
    else ⟨if s.ns then .nonsecure else .secure,first ++ [test .generic,test .ns]⟩

def Valid (p : Inputs) : Prop :=
  p.layout = physical ∧ p.el2 = rule ∧ p.el3 = rule ∧
  ∀ (l : Fin 4) (a b c d e f g : Bool),
    eval ⟨l,a,b,c,d,e,f,g⟩ p.current = policy ⟨l,a,b,c,d,e,f,g⟩

instance (p : Inputs) : Decidable (Valid p) := by unfold Valid; infer_instance

theorem mode (s : Facts) : eval s rule = fixed := by simp [eval,fixed,rule,push]

theorem decision {p : Inputs} (ok : Valid p) (s : Facts) : eval s p.current = policy s :=
  ok.2.2.2 s.el s.generic s.enabled s.rme s.sel2 s.nse s.ns s.legacy

/-- Physical values in a fixed snapshot. Upper bits of narrow cells are
irrelevant. The virtual address and access level come from the caller. -/
structure Machine where
  bits : Slot → Word
  features : Fin 259 → Bool
  va : BitVec 64
  currentEL : Fin 4
  requestedEL : Fin 4

def store (s : Machine) (el2 : Bool) : Snapshot :=
  ⟨s.bits,s.va,s.features,el2⟩

/-- The remaining selectors in Config are overwritten by
AddressRegisters.configure before any dispatch. -/
def request (s : Machine) (el3 secure : Bool) : Config :=
  ⟨s.requestedEL,el3,false,secure,false,false,false,false⟩

def genericBit (s : Machine) :=
  (s.bits (if have64 standard (store s false) then .scr64 else .scr32)).getLsbD 0

def enabledBit (s : Machine) :=
  genericBit s || (s.features 117 && (s.bits .scr64).getLsbD 18)

def facts (s : Machine) : Facts :=
  ⟨s.currentEL,genericBit s,enabledBit s,s.features 232,s.features 117,
   (s.bits .scr64).getLsbD 62,(s.bits .scr64).getLsbD 0,(s.bits .scr32).getLsbD 0⟩

def genericRead (c : Bool) (s : Machine) :=
  let scr := if have64 standard (store s false) then s.bits .scr64
             else cut c 64 (s.bits .scr32) ⟨0,32⟩
  (cut c 64 scr standard.ns).getLsbD 0

theorem genericExact (c : Bool) (s : Machine) : genericRead c s = genericBit s := by
  unfold genericRead genericBit
  simp only [show standard.ns = ⟨0,1⟩ from rfl,atBit c _ 0 (by decide)]
  split
  · rfl
  · rw [cutExact _ _ _ _ (by decide)]
    simp [sailCut]

theorem enabledExact (c : Bool) (s : Machine) :
    enable c standard (request s false false) (store s false) = enabledBit s := by
  rw [enableExact]
  simp [active,request,store,enabledBit,genericBit]

def observe (c : Bool) (l : Layout) (s : Machine) (el2 el3 : Bool) : Facts :=
  ⟨s.currentEL,genericRead c s,enable c standard (request s el3 false) (store s el2),
   s.features l.rme,s.features standard.sel2,
   (cut c 64 (s.bits .scr64) l.nse).getLsbD 0,
   (cut c 64 (s.bits .scr64) l.ns).getLsbD 0,
   (cut c 64 (s.bits .scr32) l.legacy).getLsbD 0⟩

theorem observeExact (c : Bool) (s : Machine) :
    observe c physical s false false = facts s := by
  simp only [observe,physical,facts,enabledExact,genericExact,atBit c _ 62 (by decide),
    atBit c _ 0 (by decide)]
  rfl

structure Answers where
  two : Record
  three : Record
  current : Record

/-- Both mode programs ask only for the generic SCR bit. The seed
carries no assumed security, host or execution-state answer. -/
def derive (c : Bool) (p : Inputs) (s : Machine) : Answers :=
  let seed : Facts := ⟨0,genericRead c s,false,false,false,false,false,false⟩
  let two := eval seed p.el2
  let three := eval seed p.el3
  let observed := observe c p.layout s (two.answer == .mode32) (three.answer == .mode32)
  ⟨two,three,eval observed p.current⟩

def determined (s : Machine) : Answers :=
  ⟨fixed,fixed,policy (facts s)⟩

theorem exact {p : Inputs} (valid : Valid p) (c : Bool) (s : Machine) :
    derive c p s = determined s := by
  simp only [derive,determined,valid.1,valid.2.1,valid.2.2.1,mode,
    show (fixed.answer == .mode32) = false by decide,observeExact,decision valid]

/-- Characterize both assertion paths on raw register values. -/
def error (s : Machine) : Option Fault :=
  if s.features 232 then
    if s.currentEL ≠ 3 ∧ (s.bits .scr64).getLsbD 62 = true ∧ s.features 117 = true ∧
       (s.bits .scr64).getLsbD 0 = false then some .invalidTag else none
  else if s.currentEL = 2 ∧ enabledBit s = false then some .disabled else none

theorem errorExact (s : Machine) :
    problem (determined s).current.answer = error s := by
  have table : ∀ (e : Fin 4) (a b c d f g h : Bool),
      problem (policy ⟨e,a,b,c,d,f,g,h⟩).answer =
      if c then
        (if e ≠ 3 ∧ f = true ∧ d = true ∧ g = false then some .invalidTag else none)
      else (if e = 2 ∧ b = false then some .disabled else none) := by decide +kernel
  exact table s.currentEL (genericBit s) (enabledBit s) (s.features 232) (s.features 117)
    ((s.bits .scr64).getLsbD 62) ((s.bits .scr64).getLsbD 0) ((s.bits .scr32).getLsbD 0)

#print axioms mode
#print axioms decision
#print axioms genericExact
#print axioms enabledExact
#print axioms observeExact
#print axioms exact
#print axioms errorExact
end NiuePay.ArmSecurity
