import ArmSecurity

/-! Expand the three kinds of residual register queries into primitive
physical reads. A failed source assertion consumes only the prefix
leading to that assertion. In particular a failing CurrentSecurityState
has no effect when that query is skipped. -/
namespace NiuePay.ArmSecurity
open AddressRegisters AddressContext AddressFlow AddressInstances EmulatorCallbacks EmulatorReadback
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

inductive Fetch where
  | pstateEL
  | slot (r : Slot)
  | feature (i : Fin 259)
  deriving DecidableEq

def modeFlags (s : Machine) : List Fetch :=
  [.feature 4] ++ if s.features 4 then [] else
  [.feature 5] ++ if s.features 5 then [] else
  [.feature 6] ++ if s.features 6 then [] else [.feature 7]

def modePath (s : Machine) : List Fetch :=
  modeFlags s ++ [.slot (if have64 standard (store s false) then .scr64 else .scr32)]

def enablePath (s : Machine) : List Fetch :=
  modePath s ++ if genericBit s then [] else
    [.feature 117] ++ if s.features 117 then modePath s ++ [.slot .scr64] else []

def reads (s : Machine) : Signal → List Fetch
  | .pstate => [.pstateEL]
  | .test .generic => modePath s
  | .test .enabled => enablePath s
  | .test .rme => [.feature 232]
  | .test .sel2 => [.feature 117]
  | .test .nse | .test .ns => [.slot .scr64]
  | .test .legacy => [.slot .scr32]

def answer (a : Answers) : Dependency → Record
  | .a32 => a.three
  | .a32el2 => a.two
  | .security => a.current

def route (s : Machine) (a : Answers) : Action → List Fetch
  | .fetch r => [.slot r]
  | .flag i => [.feature i]
  | .ask k => (answer a k).reads.flatMap (reads s)

def failure (a : Answers) : Action → Option Fault
  | .ask k => problem (answer a k).answer
  | _ => none

def cfg (s : Machine) (a : Answers) :=
  request s (a.three.answer == .mode32) (a.current.answer == .secure)

def data (s : Machine) (a : Answers) := store s (a.two.answer == .mode32)

abbrev config (s : Machine) := cfg s (determined s)
abbrev registers (s : Machine) := data s (determined s)

theorem flags (s : Machine) :
    (modeReads standard (registers s)).flatMap (route s (determined s)) = modeFlags s := by
  change (modeReads standard (store s false)).flatMap (route s (determined s)) = modeFlags s
  simp only [modeReads,modeFlags,store,standard]
  split <;> simp [route]
  all_goals split <;> simp [route]
  all_goals split <;> simp [route]

theorem modeRoute (s : Machine) :
    route s (determined s) (.ask .a32) = modePath s ∧
    route s (determined s) (.ask .a32el2) = modePath s := by
  simp [route,determined,fixed,answer,reads]

theorem enableRoute (s : Machine) :
    (enableReads standard (config s) (registers s)).flatMap (route s (determined s)) =
      enablePath s := by
  have m3 : (config s).a32 = false := rfl
  have m2 : registers s = store s false := rfl
  simp only [enableReads,List.flatMap_append,flags,m3,enablePath,genericBit,modePath]
  rw [m2]
  have branch (c d : Bool) :
      ((if c then [] else [Action.flag 117] ++
        (if d then [Action.ask .a32] ++ [Action.fetch .scr64] else [])).flatMap
          (route s (determined s))) =
      (if c then [] else [Fetch.feature 117] ++
        (if d then modePath s ++ [Fetch.slot .scr64] else [])) := by
    cases c <;> cases d <;> simp [route,determined,fixed,answer,reads]
  simp only [Bool.false_eq_true,↓reduceIte]
  exact congrArg (fun xs => modePath s ++ xs) (branch (genericBit s) (s.features 117))

/-- The reads caused by the NS bit in IsSecureBelowEL3 still occur for
both bank readers. Neither takes the secure bank or asks for security. -/
theorem banks (s : Machine) :
    (actions standard (config s) (registers s) .load01).flatMap (route s (determined s)) =
      [.slot .base01] ++ modePath s ++ [.slot .ns0] ∧
    (actions standard (config s) (registers s) .load11).flatMap (route s (determined s)) =
      [.slot .base11] ++ modePath s ++ [.slot .ns1] := by
  obtain ⟨a,b,_⟩ := AddressRegisters.order (config s) (registers s)
  rw [a,b]
  have m : (config s).a32 = false := rfl
  simp [m,route,answer,determined,fixed,reads]

theorem noExtra (s : Machine) (r : Read) (h : r ≠ .security) :
    Action.ask .security ∉ actions standard (config s) (registers s) r := by
  let q := config s
  let z := registers s
  have m : q.a32 = false := rfl
  have modes : Action.ask .security ∉ modeReads standard z := by
    unfold modeReads
    split <;> simp
    all_goals split <;> simp
    all_goals split <;> simp
  have on : Action.ask .security ∉ enableReads standard q z := by
    simp [enableReads,modes,m]
  have host (zero : Bool) : Action.ask .security ∉ hostReads standard q z zero := by
    rw [hostOrder]
    split <;> simp
    split <;> simp [on]
    split <;> simp
  have vm : Action.ask .security ∉ actions standard q z .vmid := by
    rw [vmidOrder]
    cases active q z <;> cases z.a32el2 <;> cases z.features 55 <;> simp [on]
  change Action.ask .security ∉ actions standard q z r
  cases r
  case security => contradiction
  case host0 => exact host true
  case host2 => exact host false
  case vmid => exact vm
  all_goals simp [actions,access,m,standard]

/-- Exactly one possible point of failure. It is the first read of
TranslationRegime when the requested access level is zero. -/
def fault (s : Machine) : Option Fault :=
  if s.requestedEL = 0 then error s else none

def profile (s : Machine) := AddressRegisters.expected (config s) (registers s)

theorem first (s : Machine) (h : s.requestedEL = 0) :
    ∃ tail, (profile s).enter = .ask .security :: tail := by
  have l : (observed (config s) (registers s)).level = 0 := h
  simp only [profile,expected,annotate,description,choose,l]
  split <;> simp [actions]

theorem needed (s : Machine) :
    Action.ask .security ∈ (profile s).enter ↔ s.requestedEL = 0 := by
  constructor
  · intro seen
    obtain ⟨r,sel,edge⟩ := List.mem_flatMap.mp seen
    have eq : r = Read.security := by
      apply Classical.byContradiction; intro h
      exact noExtra s r h edge
    subst r
    let q := observed (config s) (registers s)
    change Read.security ∈ (choose q.level q.a32 q.host q.secure).reads at sel
    change q.level = 0
    have level (l : Fin 4) (a b c : Bool) : Read.security ∈ (choose l a b c).reads → l = 0 := by
      have t : ∀ (x : Fin 4) (y z u : Bool),
          Read.security ∈ (choose x y z u).reads → x = 0 := by decide +kernel
      exact t l a b c
    exact level _ _ _ _ sel
  · intro zero
    obtain ⟨_,eq⟩ := first s zero
    rw [eq]
    simp

theorem noLater (s : Machine) : Action.ask .security ∉ (profile s).payload := by
  intro mem
  obtain ⟨r,inList,seen⟩ := List.mem_flatMap.mp mem
  have eq : r = Read.security := by
    apply Classical.byContradiction; intro h
    exact noExtra s r h seen
  subst r
  have never (z : Regime) (a b c d : Bool) : Read.security ∉ (context z a b c d).reads := by
    cases z <;> cases a <;> cases c <;> cases d <;> simp [context]
  exact never _ _ _ _ _ inList

#print axioms flags
#print axioms modeRoute
#print axioms enableRoute
#print axioms banks
#print axioms noExtra
#print axioms first
#print axioms needed
#print axioms noLater
end NiuePay.ArmSecurity
