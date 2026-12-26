import DataGoalWhile
import DataGoalSwitch
import DataGoalCall

/-! The remaining statements, blocks and the entry of a function. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f : Func} {Q : Store → Value → Prop} {L : Logic p f Q} {entry : List (Option Term)} {ini : Nat → Image}
variable {ρ ρ' ρ0 : Valuation} {σ τ : Sym} {s t : Store} {N n c site d l : Nat} {a : Term} {tot : Bool} {v : Value}
variable {vers vers' : List Nat} {w next : Window} {k : Spine Window} {o : Out} {span : Span} {cs : List Clause}
variable {gs : List Obligation} {xs : List Stmt} {r : Option Term} {x : Stmt} {e : Image} {ty : Ty}

/-! Returns. -/

/-- The terms of the postcondition denote the last values of the exclusive
    loans and the first ones of the other parameters. -/
theorem presents (sim : Sim p f ρ σ.cur s) (below : Below t s) (kept : Kept f t) (past : Past p entry ini ρ) :
    ∀ (l : Nat) a, (present f entry σ)[l]? = some (some a) → a.val p ρ = finals f ini t l := by
  intro l a at'
  simp only [present,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,Nat.zero_add] at at'
  obtain ⟨x,here,eq⟩ := Option.map_eq_some_iff.mp at'
  simp only [Function.comp_apply] at eq
  unfold finals
  split at eq <;> rename_i ex
  · rw [if_pos ex]
    obtain ⟨_,v,_,slot',_,seen⟩ := sim l a eq
    have live := kept l ex
    cases there : t.locals[l]? with
    | none => simp [slot,there,Value.live,Value.every,filled,empty] at live
    | some y =>
      simp only [slot,there,Option.getD_some] at live ⊢
      rw [below l y there (full live)] at slot'; cases slot'
      exact seesImage seen live
  · rw [if_neg ex]; subst eq; exact past l a here

theorem promised (ok : promises p f entry σ site r cs = some gs) (good : Sound p tot gs) (h : Holds p f ℓ ρ σ s)
    (past : Past p entry ini ρ) (now : ∀ (l : Nat) a, (present f entry σ)[l]? = some (some a) → a.val p ρ = finals f ini t l)
    (val : ∀ t, r = some t → t.val p ρ = e) :
    ∀ c ∈ cs, (mean p ⟨finals f ini t,ini,e,fun _ => .unit⟩ c.prop).yes := by
  induction cs generalizing gs with
  | nil => simp
  | cons c cs ih =>
    simp only [promises,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,claim,shown,hs,rest,rfl⟩ := ok
    intro c' inside
    rcases List.mem_cons.mp inside with rfl | inside
    · have yes := good _ (.head _) (.inr (by simp [Sym.raise])) ρ h.fine h.facts
      have right := renders c'.prop (v := ⟨finals f ini t,ini,e,fun _ => .unit⟩)
        ⟨now,fun l t => past l t,val,fun i t eq => by simp at eq⟩ shown
      simp only [Right,if_true] at right
      exact right.mp yes
    · exact ih rest (fun g m => good g (.tail _ m)) c' inside

theorem ofStmt (ok : stmt p f entry x c vers σ = some o) :
    σ.low c = true ∧ action p f entry x.site x.kind c vers σ = some o := by
  obtain ⟨k,site,span⟩ := x
  simp only [stmt] at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

theorem silent {i : StmtKind} {d : Change} (ok : simple p f entry site c vers σ i = some o) (ran : Calls.inside f s i = .ok d) :
    d.result = none := by
  cases i <;> simp only [simple,reduceCtorEq] at ok
  case Let => simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran; obtain ⟨_,_,_,_,rfl⟩ := ran; rfl
  case Assign => simp only [Calls.inside,Calls.write,bindOk,mustOk,pureOk,reqOk,Prod.exists] at ran; obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ran; rfl
  case Drop => simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran; obtain ⟨_,_,rfl⟩ := ran; rfl
  case Ghost => simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran; subst ran; rfl
  case VariantCheck => simp only [Calls.inside,Full.perform,bindOk,mustOk,reqOk,pureOk] at ran; obtain ⟨_,_,_,_,_,_,rfl⟩ := ran; rfl
  case BoundsCheck =>
    simp only [Calls.inside,Full.perform,bindOk,mustOk,reqOk] at ran
    obtain ⟨_,_,_,_,ran⟩ := ran
    split at ran <;> simp only [bindOk,mustOk,reqOk,pureOk,reduceCtorEq] at ran
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ran; rfl

theorem atoms {i : StmtKind} (same : ∀ c vers σ, action p f entry site i c vers σ = simple p f entry site c vers σ i) :
    Steps L entry ini ⟨i,site,span⟩ (stmt p f entry ⟨i,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands
  obtain ⟨old,ok⟩ := ofStmt ok
  rw [same] at ok
  obtain ⟨safe,go⟩ := simples (span := span) ok good old h
  refine instruct found (fun dst j args ghosts eq => by cases eq; simp [simple] at ok) safe (fun d ran _ shape => ?_) (fun d v ran some kept => ?_)
  · obtain ⟨_,_,shape,τ,ρ',eq,more,h'⟩ := go d ran shape
    refine ⟨.block next::k,?_,fun n' le => (lands n' le).next τ eq _ ⟨ρ',agree.trans (more.less base.le),h'⟩⟩
    rw [shape,atom,(calm p ran).2.1]; rfl
  · rw [silent ok ran] at some; contradiction

theorem breaks : Steps L entry ini ⟨.Break d,site,span⟩ (stmt p f entry ⟨.Break d,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k h lands
  obtain ⟨old,ok⟩ := ofStmt ok
  simp only [action,Option.some.injEq] at ok
  subst ok
  refine instruct found (by simp) (fun e bad => by simp [Calls.inside,Full.perform] at bad) (fun d ran _ _ => ?_) (fun d v ran some kept => ?_)
  · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
    subst ran
    obtain ⟨k',out,_⟩ := (lands n (Nat.le_refl _)).exits _ (.head _)
    refine ⟨k',out,fun n' le => ?_⟩
    obtain ⟨k2,out',all⟩ := (lands n' le).exits _ (.head _)
    rw [out] at out'; cases out'
    exact all s h
  · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
    subst ran; contradiction

theorem continues : Steps L entry ini ⟨.Continue d,site,span⟩ (stmt p f entry ⟨.Continue d,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k h lands
  obtain ⟨old,ok⟩ := ofStmt ok
  simp only [action,Option.some.injEq] at ok
  subst ok
  refine instruct found (by simp) (fun e bad => by simp [Calls.inside,Full.perform] at bad) (fun d ran _ _ => ?_) (fun d v ran some kept => ?_)
  · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
    subst ran
    obtain ⟨k',out,_⟩ := (lands n (Nat.le_refl _)).exits _ (.head _)
    refine ⟨k',out,fun n' le => ?_⟩
    obtain ⟨k2,out',all⟩ := (lands n' le).exits _ (.head _)
    rw [out] at out'; cases out'
    exact all s h
  · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
    subst ran; contradiction

theorem unreached : Steps L entry ini ⟨.Unreachable,site,span⟩ (stmt p f entry ⟨.Unreachable,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k ⟨ρ,_,h⟩ lands
  obtain ⟨old,ok⟩ := ofStmt ok
  simp only [action,Option.some.injEq] at ok
  subst ok
  have no : (Term.prop false).holds p ρ := good _ (.head _) (.inr (by simp [Sym.raise])) ρ h.fine h.facts
  simp at no

theorem answers (post : ∀ t v, Post p f ini t v → Q t v) {arg : Option Operand} :
    Steps L entry ini ⟨.Return arg,site,span⟩ (stmt p f entry ⟨.Return arg,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands
  obtain ⟨old,ok⟩ := ofStmt ok
  have past := base.past ρ agree
  refine instruct found (by simp) (fun e bad real => ?_) (fun d ran none _ => ?_) (fun d v ran some kept => post d.data v ?_)
  · cases arg <;> simp only [Calls.inside,Full.perform,bindError,mustError,pureError,reduceCtorEq,and_false,exists_false,or_false] at bad
    exact real.1 bad.2
  · cases arg <;> simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran
    · obtain ⟨_,_,rfl⟩ := ran; contradiction
    · obtain ⟨_,_,rfl⟩ := ran; contradiction
  · cases arg with
    | none =>
      simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨gs,made,rfl⟩ := ok
      simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran
      obtain ⟨⟨u,t⟩,read,rfl⟩ := ran
      cases some; cases read
      exact promised made good h past (presents h.sim .refl kept past) (by simp)
    | some arg =>
      simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨a,known,gs,made,rfl⟩ := ok
      simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran
      obtain ⟨⟨u,t⟩,read,rfl⟩ := ran
      cases some
      obtain ⟨seen,live⟩ := readSees h.sim known .refl read
      exact promised made good h past (presents h.sim (readMoves h.sim read).2 kept past) fun t eq => by cases eq; exact seesImage seen live

/-! Blocks. -/

theorem viewed (at' : machine.rest w = x::xs) : ∃ next, machine.fetch w = some (x,next) ∧ machine.rest next = xs := by
  have view := machine.current w
  rw [at'] at view
  obtain ⟨⟨y,next⟩,found,eq⟩ := Option.map_eq_some_iff.mp view
  cases eq
  exact ⟨next,found,rfl⟩

theorem nothing : Runs L entry ini [] (block p f entry []) := by
  intro c vers σ o N ρ0 ℓ ok good base w code n s k h lands c0 top
  simp only [block,Option.some.injEq] at ok
  subst ok
  have found : machine.fetch w = none := by
    have view := machine.current w
    rw [code] at view
    exact Option.map_eq_none_iff.mp view
  have eff : effect p f s c0.live.stack = .ok {data := s} := by simp only [effect,effectAt,top,found]
  refine L.move (fun w' r x next at' found' => by rw [top] at at'; cases at'; rw [found] at found'; cases found')
    (fun e bad => by rw [eff] at bad; contradiction) (fun d ran _ _ => ?_) (fun d v ran some kept => ?_)
  · rw [eff] at ran; cases ran
    exact ⟨k,ends top found,fun n' c' step at' => (lands n' step.le).next σ rfl s h c' at'⟩
  · rw [eff] at ran; cases ran; contradiction

theorem sequence (one : Steps L entry ini x (stmt p f entry x)) (rest : Runs L entry ini xs (block p f entry xs)) :
    Runs L entry ini (x::xs) (block p f entry (x::xs)) := by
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
    refine one c vers σ a N ρ0 okA good.left base w next found n s k h fun n' le => ⟨fun τ' eq' s' h' => ?_,fun x inside => ?_⟩
    · rw [eq] at eq'; cases eq'
      exact rest _ _ _ b N ρ0 okB good.right ⟨by have := base.le; omega,base.past⟩ next code n' s' k h' fun n'' le' =>
        ⟨(lands n'' (by omega)).next,fun x inside => (lands n'' (by omega)).exits x (List.mem_append_right _ inside)⟩
    · exact (lands n' le).exits x (List.mem_append_left _ inside)

/-! The functions that code may call. -/

mutual
def callees : Stmt → List Nat
  | ⟨.Call _ (.Fn i) _ _,_,_⟩ => [i]
  | ⟨.If _ yes no,_,_⟩ => calleesIn yes ++ calleesIn no
  | ⟨.While head _ _ _ body _,_,_⟩ => calleesIn head ++ calleesIn body
  | ⟨.Switch _ as,_,_⟩ => calleesOf as
  | _ => []
def calleesIn : List Stmt → List Nat
  | [] => []
  | x::xs => callees x ++ calleesIn xs
def calleesOf : List SwitchArm → List Nat
  | [] => []
  | ⟨_,body⟩::as => calleesIn body ++ calleesOf as
end

mutual
theorem each (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs) :
    ∀ x : Stmt, (∀ i ∈ callees x, L.may i) → Steps L entry ini x (stmt p f entry x)
  | ⟨.If cond yes no,_,_⟩,within =>
    branches (every finite post falls yes fun i m => within i (by simp only [callees,List.mem_append]; exact .inl m))
      (every finite post falls no fun i m => within i (by simp only [callees,List.mem_append]; exact .inr m))
  | ⟨.While head cond invs dec body hints,_,_⟩,within => by
    have head' := every finite post falls head fun i m => within i (by simp only [callees,List.mem_append]; exact .inl m)
    have body' := every finite post falls body fun i m => within i (by simp only [callees,List.mem_append]; exact .inr m)
    intro c vers σ o N ρ0 ℓ ok good base w next found n s k h lands
    obtain ⟨old,ok⟩ := ofStmt ok
    simp only [action] at ok
    exact loops finite head' body' found old ok good base h lands
  | ⟨.Switch _ as,_,_⟩,within => switches L entry ini (all finite post falls as fun i m => within i (by simp only [callees]; exact m))
  | ⟨.Break _,_,_⟩,_ => breaks
  | ⟨.Continue _,_,_⟩,_ => continues
  | ⟨.Unreachable,_,_⟩,_ => unreached
  | ⟨.Return _,_,_⟩,_ => answers post
  | ⟨.Call _ (.Fn i) _ _,_,_⟩,within => called finite falls (within i (by simp [callees]))
  | ⟨.Let ..,_,_⟩,_ | ⟨.Assign ..,_,_⟩,_ | ⟨.Ghost ..,_,_⟩,_ | ⟨.Drop ..,_,_⟩,_ | ⟨.BoundsCheck ..,_,_⟩,_ | ⟨.RangeCheck ..,_,_⟩,_
  | ⟨.VariantCheck ..,_,_⟩,_ | ⟨.Spawn ..,_,_⟩,_ | ⟨.WithLock ..,_,_⟩,_ =>
    atoms fun _ _ _ => by simp only [action]
theorem every (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs) :
    ∀ code : List Stmt, (∀ i ∈ calleesIn code, L.may i) → Runs L entry ini code (block p f entry code)
  | [],_ => nothing
  | x::xs,within => sequence (each finite post falls x fun i m => within i (by simp only [calleesIn,List.mem_append]; exact .inl m))
    (every finite post falls xs fun i m => within i (by simp only [calleesIn,List.mem_append]; exact .inr m))
theorem all (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs) :
    ∀ as : List SwitchArm, (∀ i ∈ calleesOf as, L.may i) → ∀ arm ∈ as, Runs L entry ini arm.body (block p f entry arm.body)
  | [],_,_,inside => nomatch inside
  | ⟨_,body⟩::as,within,_,inside => match List.mem_cons.mp inside with
    | .inl eq => eq ▸ every finite post falls body fun i m => within i (by simp only [calleesOf,List.mem_append]; exact .inl m)
    | .inr more => all finite post falls as (fun i m => within i (by simp only [calleesOf,List.mem_append]; exact .inr m)) _ more
end

#print axioms every
end Makoto.S1.Raw.Full.Goal
