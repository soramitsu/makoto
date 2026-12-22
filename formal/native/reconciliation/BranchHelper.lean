import ConditionCoverage

/-! Normal AArch64 branch helpers. A choice of translation regime and TBI
is shared across interpreters. The projected state includes the hint
register and the two validity bits written with profiling inactive.
Each address is passed to the announcement before the PC update. -/
namespace NiuePay.BranchHelper
open RetailDecode (Effect)
set_option autoImplicit false

structure Route where
  top : Nat
  width : Nat
  sign : Bool
  deriving DecidableEq

structure Model where
  rows : List Route
  hint : Bool
  reset : Bool
  deriving DecidableEq

structure Config where
  el : Fin 4
  host : Bool
  regime32 : Bool
  tbi : Bool

def top (cfg : Config) := if cfg.regime32 then 31 else if cfg.tbi then 55 else 63

def specification (cfg : Config) (bit : Bool) : Route :=
  ⟨top cfg, top cfg + 1,
    (top cfg != 63) && (decide (cfg.el.val ≤ 1) || cfg.host) && bit⟩

def index (cfg : Config) (bit : Bool) : Nat :=
  16 * cfg.el.val + 8 * cfg.host.toNat + 4 * cfg.regime32.toNat + 2 * cfg.tbi.toNat + bit.toNat

def Valid (m : Model) : Prop :=
  m.rows.length = 64 ∧ ∀ (el : Fin 4) (h r t b : Bool),
    m.rows[index ⟨el,h,r,t⟩ b]? = some (specification ⟨el,h,r,t⟩ b)

instance (m : Model) : Decidable (Valid m) := by unfold Valid; infer_instance

def extend (x : Nat) (r : Route) : Nat :=
  let low := x % 2^r.width
  if r.sign then (2^64 - 2^r.width) + low else low

def address (m : Model) (cfg : Config) (x : Nat) : Option Nat :=
  let b := x.testBit (top cfg)
  (m.rows[index cfg b]?).map (extend x)

theorem computed {m : Model} (ok : Valid m) (cfg : Config) (x : Nat) :
    address m cfg x = some (extend x (specification cfg (x.testBit (top cfg)))) := by
  cases cfg
  dsimp only [address]
  rw [ok.2]
  rfl

theorem plain {m : Model} (ok : Valid m) {cfg : Config}
    (a64 : cfg.regime32 = false) (full : cfg.tbi = false)
    {x : Nat} (fits : x < 2^64) : address m cfg x = some x := by
  rw [computed ok]
  simp [extend,specification,top,a64,full,Nat.mod_eq_of_lt fits]

/-- The finite records deliberately track the distinction between BranchTaken
in the old reset block (local), Branchtypetaken (a register), and the
separate Boolean written by BranchTo. -/
inductive Kind where
  | direct | call | ret | reset | unknown
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  kind : Kind
  taken : Bool
  previousValid : Bool
  lastValid : Bool
  deriving DecidableEq

structure Result where
  state : State
  announced : Option Nat
  deriving DecidableEq

def enter (m : Model) (k : Kind) : Kind :=
  if m.reset && (k == .reset) then .unknown else k

inductive Request where
  | branch (target : Nat) (kind : Kind)
  | fall
  deriving DecidableEq

def step (m : Model) (cfg : Config) (s : State) : Request → Option Result
  | .fall => some ⟨{ s with pc := (s.pc+4)%2^64, kind := enter m s.kind, taken := false },none⟩
  | .branch x k => do
    let a ← address m cfg x
    let kind := if m.hint then k else enter m s.kind
    return ⟨⟨a,kind,true,false,if k == .reset then s.lastValid else false⟩,some a⟩

def Visible (s t : State) : Prop :=
  s.pc = t.pc ∧ s.taken = t.taken ∧ s.previousValid = t.previousValid ∧
  s.lastValid = t.lastValid ∧ s.kind ≠ .reset ∧ t.kind ≠ .reset

def Normal : Request → Prop
  | .branch _ k => k ≠ .reset
  | .fall => True

theorem project {a b : Model} (ha : Valid a) (hb : Valid b)
    (cfg : Config) {s t : State} (same : Visible s t) {req : Request} (nr : Normal req) :
    ∃ u v, step a cfg s req = some u ∧ step b cfg t req = some v ∧
      Visible u.state v.state ∧ u.announced = v.announced := by
  obtain ⟨pc,_,prev,last,sa,sb⟩ := same
  cases req with
  | fall =>
    refine ⟨_,_,rfl,rfl,?_,rfl⟩
    simp [Visible,enter,sa,sb,pc,prev,last]
  | branch x k =>
    change k ≠ .reset at nr
    simp only [step,computed ha,computed hb,bind,Option.bind_some,Option.pure_def]
    refine ⟨_,_,rfl,rfl,?_,rfl⟩
    cases a.hint <;> cases b.hint <;> simp [Visible,enter,sa,sb,nr]

def run (m : Model) (cfg : Config) : List Request → State → Option (State × List (Option Nat))
  | [], s => some (s, [])
  | r::rs, s => do
    let u ← step m cfg s r
    let (v,events) ← run m cfg rs u.state
    return (v,u.announced::events)

theorem sequence {a b : Model} (ha : Valid a) (hb : Valid b)
    (cfg : Config) {s t : State} (same : Visible s t) (rs : List Request)
    (normal : ∀ r ∈ rs, Normal r) :
    ∃ u v events, run a cfg rs s = some (u,events) ∧ run b cfg rs t = some (v,events) ∧
      Visible u v := by
  induction rs generalizing s t with
  | nil => exact ⟨s,t,[],rfl,rfl,same⟩
  | cons r rs ih =>
    obtain ⟨x,y,first,second,rel,ev⟩ := project ha hb cfg same (normal r (by simp))
    obtain ⟨u,v,events,left,right,done⟩ := ih rel (fun q h => normal q (by simp [h]))
    refine ⟨u,v,y.announced::events,?_,?_,done⟩ <;>
      simp only [run,first,second,bind,Option.bind_some,left,right,ev,Option.pure_def]

#print axioms computed
#print axioms plain
#print axioms project
#print axioms sequence
end NiuePay.BranchHelper
