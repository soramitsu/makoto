import DataErasedSwitch
import DataErasedIteration

/-! The proof-only generator keeps the existing symbolic state and
    machine cursor. Claims generated inside a ghost block justify one
    erased executable instruction, including under the call logic. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def leaf (p : Program) (f : Func) (entry : List (Option Term)) (fuel : Nat)
    (x : Stmt) : Nat → List Nat → Sym → Option Out :=
  match x.kind with
  | .Ghost k@(.If ..) | .Ghost k@(.AssertBy ..) | .Ghost k@(.AssertForall ..)
  | .Ghost k@(.Match ..) | .Ghost k@(.Assert ..) | .Ghost k@(.LemmaCall ..) =>
    action p f entry fuel x.site k
  | .Ghost (.Let dst v) => Snapshot.capture p f entry x.site dst v
  | _ => Goal.stmt p f entry x

def iteration (p : Program) (f : Func) (entry : List (Option Term)) (site : Nat)
    (head : ArmWalk) (cond : Operand) (invs : List Clause) (dec : List Spec)
    (body : ArmWalk) (changed : List Nat) (keeps : Nat → Bool) : ArmWalk :=
  fun c vers σ => if σ.low c then
    Goal.loop p f entry site head cond invs dec body changed keeps c vers σ
  else none

mutual
def statement (p : Program) (f : Func) (entry : List (Option Term)) (fuel : Nat) :
    Stmt → ArmWalk
  | ⟨.If c yes no,_,_⟩ => branch f c (block p f entry fuel yes) (block p f entry fuel no)
  | ⟨.Switch o as,_,_⟩ => switchAt p f o (as.map (·.pattern)) (walks p f entry fuel as)
  | ⟨.While head cond invs dec body _,site,_⟩ =>
    iteration p f entry site (block p f entry fuel head) cond invs dec (block p f entry fuel body)
      (modifiesAll head ++ modifiesAll body) (summary (maskOfAll head) (maskOfAll body)).pre.keeps
  | x => leaf p f entry fuel x

def block (p : Program) (f : Func) (entry : List (Option Term)) (fuel : Nat) :
    Block → Nat → List Nat → Sym → Option Out
  | [],_,vers,σ => some ⟨some σ,[],[],0,vers⟩
  | x::xs,n,vers,σ => do
    let a ← statement p f entry fuel x n vers σ
    match a.next with
    | none => guard xs.isEmpty; return a
    | some τ =>
      let b ← block p f entry fuel xs (n+a.used) a.vers τ
      return ⟨b.next,a.exits ++ b.exits,a.goals ++ b.goals,a.used+b.used,b.vers⟩

def walks (p : Program) (f : Func) (entry : List (Option Term)) (fuel : Nat) :
    List SwitchArm → List ArmWalk
  | [] => []
  | ⟨_,body⟩::as => block p f entry fuel body :: walks p f entry fuel as
end

variable {p : Program} {f : Func} {entry : List (Option Term)}
    {site fuel : Nat} {k : GhostKind} {span : Span} {s : Store} {st : Static.St}

theorem erased (f : Func) (s : Store) (k : GhostKind) :
    Full.perform f s (.Ghost k) = .ok {data := s} ∧
    Calls.inside f s (.Ghost k) = .ok {data := s} := ⟨rfl,rfl⟩

theorem staticStep (m : Static.Models p f st s) :
    Static.Safe (Full.perform f s (.Ghost k)) (Static.After p f st) := ⟨rfl,rfl,m⟩

variable [Meaning] {Q : Store → Value → Prop} {L : Logic p f Q} {ini : Nat → Image}
    {x : Stmt} {xs : Block}

theorem loopStep {head body : Block} {test : Operand} {invs : List Clause} {dec : List Spec}
    {hints : Bool} {changed : List Nat} {keeps : Nat → Bool} {header pass : ArmWalk}
    (finite : L.tot = true → f.mayDiverge = false)
    (one : Runs L entry ini head header) (two : Runs L entry ini body pass) :
    Steps L entry ini ⟨.While head test invs dec body hints,site,span⟩
      (iteration p f entry site header test invs dec pass changed keeps) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k start lands
  simp only [iteration] at ok
  split at ok <;> try contradiction
  rename_i old
  exact loopsBy finite one two found old ok good base start lands

theorem erasedStep :
    Steps L entry ini ⟨.Ghost k,site,span⟩ (action p f entry fuel site k) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s stack ⟨ρ,agree,h⟩ lands
  simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,added,seen,rfl⟩ := ok
  have now := add h (checked (valid p f entry fuel) seen good h)
  refine instruct found (fun _ _ _ _ eq => by cases eq) ?_ ?_ ?_
  · intro e bad
    contradiction
  · intro d ran _ _
    cases ran
    exact ⟨.block next::stack,rfl,fun m le =>
      (lands m le).next (added.apply σ) rfl s ⟨ρ,agree,now⟩⟩
  · intro d v ran someValue _
    cases ran
    contradiction

theorem extend (plain : ∀ c yes no, x.kind ≠ .If c yes no)
    (single : ∀ o as, x.kind ≠ .Switch o as)
    (once : ∀ h c i d b flag, x.kind ≠ .While h c i d b flag)
    (ordinary : Steps L entry ini x (Goal.stmt p f entry x)) :
    Steps L entry ini x (statement p f entry fuel x) := by
  obtain ⟨op,site,span⟩ := x
  cases op <;> first | exact ordinary | skip
  case If c yes no => exact (plain c yes no rfl).elim
  case Switch o as => exact (single o as rfl).elim
  case While h c i d b flag => exact (once h c i d b flag rfl).elim
  case Ghost g =>
    cases g <;> first | exact ordinary | exact erasedStep | exact Snapshot.step

theorem sequence (one : Steps L entry ini x (statement p f entry fuel x))
    (rest : Runs L entry ini xs (block p f entry fuel xs)) :
    Runs L entry ini (x::xs) (block p f entry fuel (x::xs)) := by
  intro c vers σ o N ρ0 ℓ ok good base w code n s k h lands
  obtain ⟨next,found,code⟩ := viewed code
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,okA,ok⟩ := ok
  cases eq : a.next with
  | none =>
    rw [eq] at ok
    simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact one c vers σ a N ρ0 okA good base w next found n s k h fun n' le =>
      ⟨fun τ eq' => by rw [eq] at eq'; contradiction,(lands n' le).exits⟩
  | some τ =>
    rw [eq] at ok
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,okB,rfl⟩ := ok
    refine one c vers σ a N ρ0 okA good.left base w next found n s k h fun n' le =>
      ⟨fun τ' eq' s' h' => ?_,fun x inside => ?_⟩
    · rw [eq] at eq'; cases eq'
      exact rest _ _ _ b N ρ0 okB good.right ⟨by have := base.le; omega,base.past⟩ next code n' s' k h' fun n'' le' =>
        ⟨(lands n'' (by omega)).next,fun x inside => (lands n'' (by omega)).exits x (List.mem_append_right _ inside)⟩
    · exact (lands n' le).exits x (List.mem_append_left _ inside)

mutual
theorem stepAt (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (x : Stmt) (within : ∀ i ∈ callees x, L.may i) :
    Steps L entry ini x (statement p f entry fuel x) := by
  have ordinary := Goal.each (entry := entry) finite post falls x within
  obtain ⟨kind,site,span⟩ := x
  cases kind
  case If c yes no =>
    have left := every finite post falls yes fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inl m)
    have right := every finite post falls no fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inr m)
    exact fork left right
  case Switch o as =>
    exact switchArms (allArms finite post falls as within)
  case While head test invs dec body flag =>
    have header := every finite post falls head fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inl m)
    have pass := every finite post falls body fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inr m)
    exact loopStep finite header pass
  all_goals exact extend (by simp) (by simp) (by simp) ordinary
theorem every (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (code : Block) (within : ∀ i ∈ calleesIn code, L.may i) :
    Runs L entry ini code (block p f entry fuel code) := by
  cases code with
  | nil => exact nothing
  | cons x xs =>
    exact sequence (stepAt finite post falls x
        fun i m => within i (by simp only [calleesIn,List.mem_append]; exact .inl m))
      (every finite post falls xs fun i m => within i (by simp only [calleesIn,List.mem_append]; exact .inr m))
theorem allArms (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (as : List SwitchArm) (within : ∀ i ∈ calleesOf as, L.may i) :
    ∀ (i : Nat) arm walk, as[i]? = some arm → (walks p f entry fuel as)[i]? = some walk →
      Runs L entry ini arm.body walk := by
  intro i arm walk hit step
  cases as with
  | nil => simp at hit
  | cons x xs =>
    obtain ⟨pat,body⟩ := x
    cases i with
    | zero =>
      simp only [walks,List.getElem?_cons_zero,Option.some.injEq] at hit step
      cases hit
      cases step
      exact every finite post falls body fun j m => within j (by simp only [calleesOf,List.mem_append]; exact .inl m)
    | succ i =>
      exact allArms finite post falls xs (fun j m => within j
        (by simp only [calleesOf,List.mem_append]; exact .inr m)) i arm walk
        (by simpa using hit) (by simpa [walks] using step)
end

#print axioms allArms
#print axioms erased
#print axioms staticStep
#print axioms loopStep
#print axioms erasedStep
#print axioms every
end Makoto.S1.Raw.Full.Goal.Erased
