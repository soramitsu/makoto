import ArmSecurityEffects

/-! Both address wrappers use the security trees. Their only physical
register parameter is the initial Machine. An optional monitor sees the
physical reads and can fail at any point. The uninstrumented result
agrees with the old address wrapper exactly up to assertion failure. -/
namespace NiuePay.ArmSecurity
open AddressRegisters AddressContext AddressFlow AddressInstances EmulatorCallbacks EmulatorReadback
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
variable {α β : Type}

def service (s : Machine) (a : Answers) (read : α → Fetch → Option α)
    (x : α) (e : Action) : Option α := do
  let y ← (route s a e).foldlM read x
  if failure a e = none then return y else none

def Quiet (s : Machine) (xs : List Action) : Prop :=
  ∀ a ∈ xs, failure (determined s) a = none

theorem status (s : Machine) (a : Action) : failure (determined s) a =
    if a = .ask .security then error s else none := by
  cases a
  case ask d =>
    cases d <;> first | exact errorExact s | rfl
  all_goals rfl

theorem quiet {s : Machine} (ok : fault s = none) :
    Quiet s (profile s).enter ∧ Quiet s (profile s).payload := by
  constructor
  · intro a mem
    rw [status]
    split
    · subst a
      simpa only [fault, (needed s).mp mem, ↓reduceIte] using ok
    · rfl
  · intro a mem
    rw [status]
    split
    · subst a
      exact False.elim (noLater s mem)
    · rfl

theorem normalFold {s : Machine} (read : α → Fetch → Option α)
    (x : α) (es : List Action) (ok : Quiet s es) :
    es.foldlM (service s (determined s) read) x =
    (es.flatMap (route s (determined s))).foldlM read x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    have head := ok e (by simp)
    have tail : Quiet s es := fun a m => ok a (by simp [m])
    simp only [List.foldlM_cons,List.flatMap_cons,List.foldlM_append,service,head,
      ↓reduceIte,Option.bind_eq_bind]
    cases (route s (determined s) e).foldlM read x
    · rfl
    · exact ih _ tail

theorem failureFirst {s : Machine} (bad : fault s ≠ none)
    (read : α → Fetch → Option α) (x : α) :
    (profile s).enter.foldlM (service s (determined s) read) x = none := by
  have level : s.requestedEL = 0 := by
    unfold fault at bad
    split at bad
    · assumption
    · contradiction
  obtain ⟨tail,eq⟩ := first s level
  have fail : error s ≠ none := by simpa only [fault,level,↓reduceIte] using bad
  rw [eq,List.foldlM_cons]
  have nope : service s (determined s) read x (.ask .security) = none := by
    simp only [service,status,↓reduceIte,fail]
    cases (route s (determined s) (.ask .security)).foldlM read x <;> rfl
  rw [nope]
  rfl

def silent (x : α) (_ : β) : Option α := some x

theorem idleFold (x : α) (es : List β) : es.foldlM silent x = some x := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

def start (c : Bool) (p : Inputs) (s : Machine) (read : α → Fetch → Option α)
    (f : α → Event → Option α) (x : α) (a : Query) :=
  let d := derive c p s
  if c then drive true RegisterTables.cProgram ContextTables.target
      (cfg s d) (data s d) (service s d read) f x a
  else drive false RegisterTables.sailProgram ContextTables.source
      (cfg s d) (data s d) (service s d read) f x a

theorem paired {l r : Inputs} (left : Valid l) (right : Valid r)
    (s : Machine) (read : α → Fetch → Option α)
    (f : α → Event → Option α) (x : α) (a : Query) :
    start false l s read f x a = start true r s read f x a := by
  simp only [start,ArmSecurity.exact left,ArmSecurity.exact right]
  exact RegisterTables.paired (config s) (registers s) (service s (determined s) read) f x a

abbrev dispatch (s : Machine) (read : α → Fetch → Option α) (f : α → Event → Option α) :=
  expand ContextTables.target (observed (config s) (registers s))
    (handle standard (config s) (registers s) (service s (determined s) read)) f

theorem noEffects {s : Machine} (ok : fault s = none) (f : α → Event → Option α) :
    dispatch s silent f =
      expand ContextTables.target (observed (config s) (registers s)) silent f := by
  funext x e
  have idle (rs : List Read) (q : Quiet s (rs.flatMap (actions standard (config s) (registers s)))) :
      rs.foldlM (handle standard (config s) (registers s)
        (service s (determined s) silent)) x = rs.foldlM silent x := by
    rw [sequence,normalFold _ _ _ q,idleFold,idleFold]
  let d := description (observed (config s) (registers s))
  have h1 := idle d.1.reads (quiet ok).1
  have h2 := idle d.2.reads (quiet ok).2
  cases e <;> simp only [dispatch,expand,correct ContextTables.targetValid,Option.bind_eq_bind,
    Option.bind_some] <;> first | exact h1 | exact h2 | rfl

theorem abort {s : Machine} (bad : fault s ≠ none) (read : α → Fetch → Option α)
    (f : α → Event → Option α) (x : α) : dispatch s read f x .regime = none := by
  let d := description (observed (config s) (registers s))
  simp only [dispatch,expand,correct ContextTables.targetValid,Option.bind_eq_bind,Option.bind_some]
  change d.1.reads.foldlM (handle standard (config s) (registers s)
    (service s (determined s) read)) x = none
  rw [sequence]
  exact failureFirst bad read x

theorem stop (f : α → Event → Option α) (bad : ∀ y, f y .regime = none)
    (x : α) (es : Trace) (h : Event.regime ∈ es) : es.foldlM f x = none := by
  induction es generalizing x with
  | nil => contradiction
  | cons e rest ih =>
    rw [List.foldlM_cons]
    rcases List.mem_cons.mp h with eq | tail
    · subst e
      rw [bad]
      rfl
    · cases f x e
      · rfl
      · exact ih _ tail

theorem mustEnter (a : Query) : Event.regime ∈ specification true a := by
  have table : ∀ (l : Fin 4) (b c d e : Bool) (u : Fin 3) (v : Bool),
      Event.regime ∈ specification true ⟨l,b,c,d,e,u,v⟩ := by decide +kernel
  exact table _ _ _ _ _ _ _

theorem agreement {r : Inputs} (right : Valid r) (s : Machine)
    (f : α → Event → Option α) (x : α) (a : Query) :
    start true r s silent f x a = if fault s = none then play f x snapshot a else none := by
  simp only [start,ArmSecurity.exact right,↓reduceIte,drive,RegisterTables.targetOk,switches]
  change play (invoke pair true (dispatch s silent f)) x output a = _
  split
  next good =>
    rw [noEffects good]
    exact unchanged ContextTables.targetValid _ _ (fun _ _ => rfl) _ _ _
  next bad =>
    rw [play,complete outputOk]
    exact stop (invoke pair true (dispatch s silent f)) (abort bad silent f) x _ (mustEnter a)

structure View where
  regime : Regime
  vmid : Datum
  asid : Datum
  cnp : Datum
  enter : List Fetch
  payload : List Fetch

def collect (xs : List Fetch) (e : Fetch) := some (xs ++ [e])

theorem collectFold (xs ys : List Fetch) : ys.foldlM collect xs = some (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simp [List.foldlM_nil]
  | cons _ _ ih => simp [List.foldlM_cons,collect,ih]

def view (c : Bool) (p : Inputs) (s : Machine) : Option View := do
  let a := derive c p s
  let r ← (if c then
      AddressRegisters.inspect true RegisterTables.cProgram ContextTables.target (cfg s a) (data s a)
    else
      AddressRegisters.inspect false RegisterTables.sailProgram ContextTables.source (cfg s a) (data s a))
  let before ← r.enter.foldlM (service s a collect) []
  let after ← r.payload.foldlM (service s a collect) []
  return ⟨r.regime,r.vmid,r.asid,r.cnp,before,after⟩

def direct (s : Machine) : View :=
  let r := profile s
  ⟨r.regime,r.vmid,r.asid,r.cnp,r.enter.flatMap (route s (determined s)),
    r.payload.flatMap (route s (determined s))⟩

theorem readback {p : Inputs} (ok : Valid p) (c : Bool) (s : Machine) :
    view c p s = if fault s = none then some (direct s) else none := by
  obtain ⟨a,b⟩ := RegisterTables.decoded (config s) (registers s)
  have hc : cfg s (determined s) = config s := rfl
  have hd : data s (determined s) = registers s := rfl
  have he : expected (config s) (registers s) = profile s := rfl
  simp only [view,ArmSecurity.exact ok,hc,hd,a,b,he,ite_self,Option.bind_eq_bind,
    Option.bind_some]
  split
  next good =>
    have quiet' := quiet good
    simp only [normalFold _ _ _ quiet'.1,normalFold _ _ _ quiet'.2,collectFold,
      List.nil_append,Option.bind_some]
    rfl
  next bad =>
    rw [failureFirst bad]
    rfl

/-- The wrapper also samples HaveRME for granule protection. Specialize
that branch to the same feature map, leaving walk and debug outcomes
and the SPE observations as parameters. -/
structure Scenario where
  access : Fin 4
  before : Bool
  after : Bool
  walkFault : Bool
  debug : Fin 3
  denied : Bool

def query (s : Machine) (a : Scenario) : Query :=
  ⟨a.access,a.before,a.after,s.features 232,a.walkFault,a.debug,a.denied⟩

def hostBit (s : Machine) : Bool :=
  s.features 54 && enabledBit s && (s.bits .hcr).getLsbD 34 &&
  (decide (s.requestedEL ≠ 0) || (s.bits .hcr).getLsbD 27)

def destination (el : Fin 4) (host : Bool) : Regime :=
  match el.val with
  | 3 => .el3
  | 2 => if host then .el20 else .el2
  | 1 => .el10
  | _ => if host then .el20 else .el10

theorem hostValue (s : Machine) : hostOrigin (config s) (registers s) = hostBit s := by
  have m : (config s).a32 = false := rfl
  have n : registers s = store s false := rfl
  have e : (config s).level = s.requestedEL := rfl
  simp [hostOrigin,hostBit,active,enabledBit,genericBit,m,n,e,store]
  rfl

theorem routing (s : Machine) :
    (direct s).regime = destination s.requestedEL (hostBit s) ∧ (direct s).regime ≠ .el30 := by
  have all : ∀ (l : Fin 4) (h sec : Bool),
      (choose l false h sec).regime = destination l h ∧
      (choose l false h sec).regime ≠ .el30 := by decide +kernel
  have t := all s.requestedEL (hostOrigin (config s) (registers s)) (config s).secure
  rw [← hostValue]
  exact t

#print axioms hostValue
#print axioms routing
#print axioms status
#print axioms quiet
#print axioms normalFold
#print axioms failureFirst
#print axioms paired
#print axioms noEffects
#print axioms abort
#print axioms mustEnter
#print axioms agreement
#print axioms readback
end NiuePay.ArmSecurity
