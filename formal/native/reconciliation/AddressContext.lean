import EmulatorReadback

/-! Ordered read effects and origins of the translation announcement.
The five regimes include EL30, which takes the default match arm.
Unknown fields denote shared choices at the corresponding undefined
initializers. A caller may give the two ASID widths different values. -/
namespace NiuePay.AddressContext
open AddressFlow AddressInstances EmulatorCallbacks EmulatorReadback
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

inductive Regime where
  | el3 | el2 | el20 | el10 | el30
  deriving DecidableEq

inductive Read where
  | security | host0 | host2 | a32
  | via10 | via20 | via2 | via3 | vmid | select | full | rangeTest | feature
  | load01 | load11 | load02 | read01 | read11 | read02 | read12 | read03
  deriving DecidableEq

inductive Origin where
  | vmid | asid01 | asid11 | asid02 | asid12 | low01 | low11 | low02 | low12
  | cnp01 | cnp11 | cnp02 | cnp12 | cnp03 | zero | unknown
  deriving DecidableEq

structure Selection where
  regime : Regime
  reads : List Read
  deriving DecidableEq

structure Payload where
  vmid : Origin
  asid : Origin
  cnp : Origin
  reads : List Read
  deriving DecidableEq

structure Tables where
  selector : Array Selection
  builder : Array Payload

structure Config where
  level : Fin 4
  a32 : Bool
  host : Bool
  secure : Bool
  higher : Bool
  wide : Bool
  common : Bool
  lower : Bool

def choose (level : Fin 4) (a32 host secure : Bool) : Selection :=
  match level.val with
  | 3 => ⟨if a32 then .el30 else .el3, [.a32]⟩
  | 2 => ⟨if host then .el20 else .el2, [.host2]⟩
  | 1 => ⟨.el10, []⟩
  | _ =>
    if secure && a32 then ⟨.el30, [.security,.a32]⟩
    else ⟨if host then .el20 else .el10,
          [.security] ++ (if secure then [.a32] else []) ++ [.host0]⟩

def context (r : Regime) (higher wide common lower : Bool) : Payload :=
  match r with
  | .el30 => ⟨.unknown,.unknown,.unknown,[]⟩
  | .el3 => ⟨.unknown,.unknown,if common then .cnp03 else .zero,
             [.via3,.feature] ++ if common then [.read03] else []⟩
  | .el2 => ⟨.unknown,.unknown,if common then .cnp02 else .zero,
             [.via2,.feature] ++ if common then [.load02,.read02] else []⟩
  | .el20 =>
    let a := if higher then (if wide then Origin.asid12 else .low12)
             else (if wide then .asid02 else .low02)
    let b := if common then (if lower then Origin.cnp02 else .cnp12) else .zero
    let inputs := if higher then [Read.read12] else [.load02,.read02]
    let storage := if lower then [Read.load02,.read02] else [.read12]
    ⟨.unknown,a,b,[.via20,.select] ++ inputs ++ [.full,.feature] ++
              if common then .rangeTest :: storage else []⟩
  | .el10 =>
    let a := if higher then (if wide then Origin.asid11 else .low11)
             else (if wide then .asid01 else .low01)
    let b := if common then (if lower then Origin.cnp01 else .cnp11) else .zero
    let inputs := if higher then [Read.load11,.read11] else [.load01,.read01]
    let storage := if lower then [Read.load01,.read01] else [.load11,.read11]
    ⟨.vmid,a,b,[.via10,.vmid,.select] ++ inputs ++ [.full,.feature] ++
              if common then .rangeTest :: storage else []⟩

def code : Regime → Nat
  | .el3 => 0
  | .el2 => 1
  | .el20 => 2
  | .el10 => 3
  | .el30 => 4

def first (e : Fin 4) (a b c : Bool) :=
  ((e.val * 2 + a.toNat) * 2 + b.toNat) * 2 + c.toNat

def next (r : Regime) (a b c d : Bool) :=
  (((code r * 2 + a.toNat) * 2 + b.toNat) * 2 + c.toNat) * 2 + d.toNat

def Valid (t : Tables) : Prop :=
  t.selector.size = 32 ∧ t.builder.size = 80 ∧
  (∀ (e : Fin 4) (a b c : Bool), t.selector[first e a b c]? = some (choose e a b c)) ∧
  (∀ (e : Fin 5) (a b c d : Bool),
    let r := #[Regime.el3,.el2,.el20,.el10,.el30][e.val]
    t.builder[next r a b c d]? = some (context r a b c d))

instance (t : Tables) : Decidable (Valid t) := by
  unfold Valid
  infer_instance

variable {t u : Tables}

def describe (t : Tables) (q : Config) : Option (Selection × Payload) := do
  let r ← t.selector[first q.level q.a32 q.host q.secure]?
  let data ← t.builder[next r.regime q.higher q.wide q.common q.lower]?
  return (r,data)

def description (q : Config) : Selection × Payload :=
  let r := choose q.level q.a32 q.host q.secure
  (r,context r.regime q.higher q.wide q.common q.lower)

theorem correct (ok : Valid t) (q : Config) : describe t q = some (description q) := by
  have each (r : Regime) (a b c d : Bool) :
      t.builder[next r a b c d]? = some (context r a b c d) := by
    cases r
    · exact ok.2.2.2 0 a b c d
    · exact ok.2.2.2 1 a b c d
    · exact ok.2.2.2 2 a b c d
    · exact ok.2.2.2 3 a b c d
    · exact ok.2.2.2 4 a b c d
  simp [describe,description,ok.2.2.1,each]

variable {α : Type}

/-- Both sides may fail on a read. This result still holds if a read
updates a monitor or a separate trace. Queries supply the observed
configuration, including the decisions of the register getters. -/
def expand (t : Tables) (q : Config) (read : α → Read → Option α)
    (f : α → Event → Option α) (x : α) (e : Event) : Option α := do
  let (r,p) ← describe t q
  match e with
  | .regime => r.reads.foldlM read x
  | .info => p.reads.foldlM read x
  | _ => f x e

theorem visible (left : Valid t) (right : Valid u) (q : Config)
    (read : α → Read → Option α) (f : α → Event → Option α) (x : α) (a : Query) :
    describe t q = describe u q ∧
    play (invoke pair false (expand t q read f)) x current a =
    play (invoke pair true (expand u q read f)) x output a := by
  have h := (correct left q).trans (correct right q).symm
  refine ⟨h,?_⟩
  have eq : expand t q read f = expand u q read f := by
    funext state e
    simp only [expand,h]
  rw [eq]
  exact callbacks _ _ _

theorem unchanged (right : Valid u) (q : Config) (read : α → Read → Option α)
    (idle : ∀ x r, read x r = some x)
    (f : α → Event → Option α) (x : α) (a : Query) :
    play (invoke pair true (expand u q read f)) x output a = play f x snapshot a := by
  have unchangedReads (s : α) (ops : List Read) : ops.foldlM read s = some s := by
    induction ops with
    | nil => rfl
    | cons h t ih => simp only [List.foldlM_cons,idle,Option.bind_eq_bind,Option.bind_some,ih]
  have ex : play (invoke pair true (expand u q read f)) x output a =
      play (expand u q read f) x snapshot a := by
    apply EmulatorReadback.cross <;> intro s <;>
      simp [expand,correct right,description,unchangedReads]
  rw [ex]
  have stableReads (es : Trace) (s : α) (h : ∀ e ∈ es, added e = false) :
      es.foldlM (expand u q read f) s = es.foldlM f s := by
    induction es generalizing s with
    | nil => rfl
    | cons b bs ih =>
      have hb := h b (by simp)
      have same : expand u q read f s b = f s b := by
        cases b <;> simp_all only [added,Bool.true_eq_false] <;>
          simp [expand,correct right,description]
      rw [List.foldlM_cons,List.foldlM_cons,same]
      exact congrArg (fun k => (f s b).bind k)
        (funext (fun z => ih z (fun e he => h e (List.mem_cons_of_mem _ he))))
  simp only [play,complete snapshotOk,Option.bind_eq_bind,Option.bind_some]
  apply stableReads
  rw [← erase]
  intro e he
  simpa using (List.mem_filter.mp he).2

#print axioms correct
#print axioms visible
#print axioms unchanged
end NiuePay.AddressContext
