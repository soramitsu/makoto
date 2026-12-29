import DataGhostSound
import DataGoalLoop

/-! Every statement of the fragment. From a store that its state describes, a
    run goes on to a store of the next state or to the target of an exit. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f : Func} {Q : Store → Value → Prop} (L : Logic p f Q) (entry : List (Option Term)) (ini : Nat → Image)
variable {ρ ρ' ρ0 ρ1 : Valuation} {σ τ : Sym} {s t : Store} {N n m c site : Nat} {a : Term} {v : Value} {q : Bool}
variable {vers vers' : List Nat} {w next : Window} {x : Stmt} {k k' : Spine Window} {o : Out} {cond : Operand} {span : Span}
variable {d : Change} {e : Fault}

/-- Where the continuation `k` takes the outcomes of a statement. -/
structure Lands (L : Logic p f Q) (ℓ : Nat → Nat) (N : Nat) (ρ0 : Valuation) (n : Nat) (o : Out) (k : Spine Window) : Prop where
  next : ∀ σ, o.next = some σ → ∀ s, Models p f ℓ N ρ0 σ s → L.Go n k s
  exits : ∀ x ∈ o.exits, ∃ k', unwind x.leave x.depth k = .ok k' ∧ ∀ s, Models p f ℓ N ρ0 x.sym s → L.Go n k' s

/-- The valuation `ρ0` fixes the first `N` variables, among them the parameters. -/
structure Base (p : Program) (entry : List (Option Term)) (ini : Nat → Image) (N : Nat) (ρ0 : Valuation) (c : Nat) : Prop where
  le : N ≤ c
  past : ∀ ρ, Agree N ρ0 ρ → Past p entry ini ρ

def Runs (code : List Stmt) (g : Nat → List Nat → Sym → Option Out) : Prop :=
  ∀ c vers σ o N ρ0 {ℓ}, g c vers σ = some o → Sound p L.tot o.goals → Base p entry ini N ρ0 c →
    ∀ w, machine.rest w = code → ∀ n s k, Models p f ℓ N ρ0 σ s → (∀ n' ≤ n, Lands L ℓ N ρ0 n' o k) →
      L.Go n (.block w::k) s

def Steps (x : Stmt) (g : Nat → List Nat → Sym → Option Out) : Prop :=
  ∀ c vers σ o N ρ0 {ℓ}, g c vers σ = some o → Sound p L.tot o.goals → Base p entry ini N ρ0 c →
    ∀ w next, machine.fetch w = some (x,next) → ∀ n s k, Models p f ℓ N ρ0 σ s →
      (∀ n' ≤ n, Lands L ℓ N ρ0 n' o (.block next::k)) → L.Go n (.block w::k) s

variable {L entry ini}

theorem Base.move (b : Base p entry ini N ρ0 c) (agree : Agree N ρ0 ρ) (le : c ≤ m) : Base p entry ini m ρ m :=
  ⟨Nat.le_refl _,fun _ same => b.past _ (agree.trans (same.less (Nat.le_trans b.le le)))⟩

theorem Models.lift (agree : Agree N ρ0 ρ) (le : N ≤ c) (h : Models p f ℓ c ρ σ s) : Models p f ℓ N ρ0 σ s := by
  obtain ⟨ρ',same,h⟩ := h
  exact ⟨ρ',agree.trans (same.less le),h⟩

theorem Holds.learn (h : Holds p f ℓ ρ σ s) (yes : a.holds p ρ) : Holds p f ℓ ρ (σ.assume a) s where
  fine := h.fine
  facts g inside := by
    rcases List.mem_append.mp inside with inside | inside
    · exact h.facts g inside
    · rw [List.mem_singleton] at inside; subst inside; exact yes
  sim := h.sim
  shape := h.shape
  long := h.long

theorem factsMove (old : σ.low n = true) (same : Agree n ρ ρ') (all : ∀ g ∈ σ.facts, g.holds p ρ) :
    ∀ g ∈ σ.facts, g.holds p ρ' := fun g inside =>
  (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 g inside) same).mp (all g inside)

/-! One instruction. -/

/-- Only an assignment differs from the machine of one frame. -/
theorem unwritten {i : StmtKind} (no : ∀ q o, i ≠ .Assign q o) : Calls.inside f s i = Full.perform f s i := by
  cases i <;> first | rfl | exact absurd rfl (no _ _)

theorem calm (p : Program) {i : StmtKind} (ok : Calls.inside f s i = .ok d) :
    d.advice.moreTasks = false ∧ d.advice.failed = false ∧ d.advice.valid = true := by
  cases i
  case Assign =>
    simp only [Calls.inside,Calls.write,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok
    exact ⟨rfl,rfl,rfl⟩
  all_goals
    have := lawful.lists p f s _ d ((unwritten (by simp)).symm.trans ok)
    obtain ⟨_,this⟩ := this <;> first | (rw [this]; exact ⟨rfl,rfl,rfl⟩) | (rw [this.2]; exact ⟨rfl,rfl,rfl⟩)

theorem instruct (found : machine.fetch w = some (x,next)) (quiet : ∀ dst i args ghosts, x.kind ≠ .Call dst i args ghosts)
    (safe : ∀ e, Calls.inside f s x.kind = .error e → ¬Static.Named e)
    (step : ∀ d, Calls.inside f s x.kind = .ok d → d.result = none → typed p f d.data = true →
      ∃ k', after next k (plan p d.advice x) k' ∧ ∀ n' ≤ n, L.Go n' k' d.data)
    (ret : ∀ d v, Calls.inside f s x.kind = .ok d → d.result = some v → Kept f d.data → Q d.data v) : L.Go n (.block w::k) s := by
  intro c top
  have eff : effect p f s c.live.stack = Calls.inside f s x.kind := by
    simp only [effect,effectAt,top,found]; rfl
  refine L.move (fun w' r y next' at' found' => by
      rw [top] at at'; cases at'; rw [found] at found'; cases found'; exact quiet) (fun e bad => safe e (eff ▸ bad)) (fun d ok none shape => ?_) (fun d v ok => ret d v (eff ▸ ok))
  obtain ⟨k',go,all⟩ := step d (eff ▸ ok) none shape
  exact ⟨k',moves top found (calm p (eff ▸ ok)).1 go,fun n' c' next at' => all n' next.le c' at'⟩

/-! Simple statements. -/

theorem claimClass {rv : Rvalue} {claims : List (Class × Term)} {os : List Operand} {dst : Ty}
    (known : rvalue p f σ dst rv = some (claims,a,os)) : ∀ c ∈ claims, c.1 ≠ .termination := by
  have none : claims = [] → ∀ c ∈ claims, c.1 ≠ .termination := by rintro rfl; simp
  cases rv <;> simp only [rvalue,literalTerm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,reduceCtorEq] at known
  case Use | Load | Repeat | Some | Unbox => obtain ⟨_,_,rfl,_⟩ := known; exact none rfl
  case Tag => obtain ⟨_,_,_,_,rfl,_⟩ := known; exact none rfl
  case Len => obtain ⟨_,_,_,_,rfl,_⟩ := known; exact none rfl
  case None => split at known <;> cases known; exact none rfl
  case Unpack | Struct | Variant =>
    split at known <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨_,_,rfl,_⟩ := known; exact none rfl
  case Array =>
    split at known <;> simp only [if_true,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨_,_,rfl,_⟩ := known; exact none rfl
  case Unary uop o =>
    obtain ⟨_,_,known⟩ := known
    cases uop <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at known
    · obtain ⟨_,_,rfl,_⟩ := known; simp
    · obtain ⟨rfl,_⟩ := known; simp
    · obtain ⟨_,_,rfl,_⟩ := known; simp
  case Binary op l r =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := known
    cases op <;> simp [infixTerm]
  case Cast o to wrapping =>
    obtain ⟨_,_,known⟩ := known
    cases wrapping <;> simp only [Bool.false_eq_true,if_false,if_true,Option.some.injEq,Prod.mk.injEq] at known <;>
      (obtain ⟨rfl,_⟩ := known; simp)

/-- A statement that starts at a place with parts starts in a complete label. -/
theorem started {root : Nat} {acc pi : List Nat} {q : List Proj} {v x : Value} (go : Static.Walk s root acc v q pi x)
    (some : q ≠ []) : v.kind ≠ .hole := by
  cases go with
  | here => exact (some rfl).elim
  | step opens =>
    rcases opening opens with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,row,_⟩ | ⟨_,_,rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,_,row,_⟩ <;>
      first | exact Static.rowKind row | simp [Value.kind]

theorem projectLow {ty : Ty} {q : List Proj} {r : Ty × Term} (old : σ.low n = true) (low : a.low n = true)
    (ok : project p σ ty a q = some r) : r.2.low n = true := by
  induction ty, a, q using project.induct generalizing r with
  | case1 => simp only [project,Option.some.injEq] at ok; subst ok; exact low
  | case2 i a j rest ih | case3 t a rest ih | case6 ty a k j rest ih =>
    simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    first
    | exact ih low ok
    | (obtain ⟨_,_,ok⟩ := ok; exact ih _ (by simpa [Term.low] using low) ok)
    | (obtain ⟨_,_,_,_,ok⟩ := ok; exact ih _ (by simpa [Term.low] using low) ok)
  | case4 t _ a l rest ih | case5 t a l rest ih =>
    simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,at',ok⟩ := ok
    exact ih _ (by simp only [Term.low,Bool.and_eq_true]; exact ⟨low,Sym.lowAt old at'⟩) ok
  | case7 => simp [project] at ok

theorem placeLow {q : Place} {r : Ty × Term} (old : σ.low n = true) (ok : place p f σ q = some r) : r.2.low n = true := by
  simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨c,_,b,at',ok⟩ := ok
  exact projectLow old (Sym.lowAt old at') ok

theorem indexSees {j : Nat} {u : Image} (seen : Sees u v) (which : tagOf v = some j) : u.index = some j := by
  unfold tagOf at which
  split at which <;> simp only [Option.some.injEq,reduceCtorEq] at which <;> subst which <;>
    (obtain ⟨_,rfl,_⟩ := seesNode rfl seen; rfl)

theorem stands {root : Nat} {acc pi : List Nat} {v x : Value} (go : Static.Walk s root acc v [] pi x) : pi = [] ∧ x = v := by
  generalize same : ([] : List Proj) = q at go
  cases go with
  | here => exact ⟨rfl,rfl⟩
  | step opens =>
    have empty := (List.append_eq_nil_iff.mp same.symm).1
    subst empty
    rcases opening opens with ⟨_,_,no⟩ | ⟨_,_,_,no,_⟩ | ⟨_,_,no,_⟩ | ⟨_,_,_,no⟩ | ⟨_,_,no,_⟩ | ⟨_,_,_,no⟩ <;> cases no

theorem stayed {v : Value} (copy : stays cond = true) (read : readOperand s cond = some (v,t)) : t = s := by
  cases cond with
  | Move l => contradiction
  | Const | Copy =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    first
    | obtain ⟨_,_,eq⟩ := read; cases eq; rfl
    | obtain ⟨_,_,_,_,eq⟩ := read; cases eq; rfl

/-- The outcome of a statement with one successor. -/
def Moved (p : Program) (f : Func) (c : Nat) (ρ : Valuation) (i : StmtKind) (o : Out) (d : Change) : Prop :=
  d.result = none ∧ o.exits = [] ∧ (∀ (site : Nat) (span : Span), plan p d.advice ⟨i,site,span⟩ = atom d.advice) ∧
    ∃ τ ρ', o.next = some τ ∧ Agree c ρ ρ' ∧ Holds p f ℓ ρ' τ d.data

section
variable {goals : List Obligation} {q : Place} {u : Store}

theorem writes {src : Operand} (ok : simple p f entry site c vers σ (.Assign q src) = some o) (old : σ.low c = true)
    (h : Holds p f ℓ ρ σ s) (read : readOperand s src = some (v,t)) (put : assign t q v = some u) (shape : typed p f u = true) :
    o.exits = [] ∧ ∃ τ ρ', o.next = some τ ∧ Agree c ρ ρ' ∧ Holds p f ℓ ρ' τ u := by
  obtain ⟨l,q⟩ := q
  have facts : ∀ g ∈ (σ.moved [src]).facts, g.holds p ρ := by rw [movedFacts]; exact h.facts
  obtain ⟨sim,below⟩ := readMoves h.sim read
  cases q with
  | nil =>
    simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    simp only [Static.guarded,Option.any_eq_true] at ok
    obtain ⟨_,⟨c0,decl0,plain⟩,a,known,⟨τ,vers1⟩,made,rfl⟩ := ok
    have plain : ∀ c, f.locals[l]? = some c → stored c.ty = true := fun c decl => by rw [decl0] at decl; cases decl; exact plain
    obtain ⟨live,put⟩ := assignSlot put
    have seen := (readSees h.sim known .refl read).1
    obtain ⟨d,decl,fit⟩ := entersFit made seen live put shape plain
    obtain ⟨ρ',agree,holds⟩ := defines made (movedLow old) h.fine facts sim decl fit seen put shape (movedLong h.long)
      (fun ty eq => by have := plain d decl; rw [eq] at this; cases this) (by simp)
    exact ⟨rfl,τ,ρ',rfl,agree,holds⟩
  | cons z q =>
    simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Static.guarded] at ok
    obtain ⟨a,known,d,decl,root,at',⟨ty,b⟩,path,_,type,new,made',⟨τ,vers1⟩,made,rfl⟩ := ok
    simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def] at put
    obtain ⟨r,found,_,_,w,write,put⟩ := put
    obtain ⟨slot,walk⟩ := located found
    have there := below l r.1 slot (started walk (by simp))
    obtain ⟨d',r',decl',slot',fit,seen⟩ := h.sim l root at'
    rw [decl] at decl'; cases decl'
    rw [there] at slot'; cases slot'
    have := rebuilt h.sim below walk path fit seen (slotHas h.shape there decl) made'
      (readFit h.sim known type read) (readSees h.sim known .refl read).1 write
    obtain ⟨ρ',agree,holds⟩ := defines made (movedLow old) h.fine facts sim decl this.1 this.2 put shape (movedLong h.long)
      (fun ty eq => by rw [eq] at made'; rw [rebuiltLength made']; exact h.long l root d ty at' decl eq) (by simp)
    exact ⟨rfl,τ,ρ',rfl,agree,holds⟩

theorem drops (ok : simple p f entry site c vers σ (.Drop q) = some o) (h : Holds p f ℓ ρ σ s) (gone : dropAt s q = some u)
    (shape : typed p f u = true) : o.exits = [] ∧ ∃ τ ρ', o.next = some τ ∧ Agree c ρ ρ' ∧ Holds p f ℓ ρ' τ u := by
  obtain ⟨l,q⟩ := q
  simp only [simple,Option.some.injEq] at ok
  subst ok
  refine ⟨rfl,_,ρ,rfl,.refl,?_⟩
  cases q with
  | nil =>
    simp only [dropAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at gone
    obtain ⟨⟨root,at0,x0⟩,found,_,_,next,write,t,put,rfl⟩ := gone
    obtain ⟨here,_⟩ := stands (located found).2
    dsimp only at here write
    subst here
    cases write
    refine ⟨h.fine,h.facts,(show Sim p f ρ _ t from emptiedSim h.sim put),shape,h.long.less fun j a at' => ?_⟩
    exact (atUnset at').2
  | cons z q =>
    rw [dropTakes] at gone
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at gone
    obtain ⟨⟨_,t⟩,gone,rfl⟩ := gone
    have change : ∃ root next, s.locals[l]? = some root ∧ s.replace l next = some t ∧ ∀ d, Sees d root → Sees d next := by
      unfold take at gone
      split at gone <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at gone
      · obtain ⟨w,found,_,_,next,write,_,put,_,rfl⟩ := gone
        obtain ⟨slot,here,row,le,inside⟩ := rowed found
        exact ⟨_,next,slot,put,fun d seen => refit seen here (fun _ => holes row le inside) write⟩
      · obtain ⟨⟨root,_,_⟩,found,_,_,next,write,_,put,_,rfl⟩ := gone
        obtain ⟨slot,here⟩ := atPlace found
        exact ⟨root,next,slot,put,fun d seen => holed seen here write⟩
    obtain ⟨root,next,slot,put,keep⟩ := change
    refine ⟨h.fine,h.facts,?_,shape,h.long⟩
    intro k a at'
    show Real p f t k _
    obtain ⟨d,x,decl,here,fit,seen⟩ := h.sim k a at'
    by_cases same : k = l
    · subst same
      rw [slot] at here; cases here
      exact ⟨d,_,decl,Static.slotEq put,fit,keep _ seen⟩
    · exact ⟨d,x,decl,by rw [Static.slotNe put same]; exact here,fit,seen⟩
end

theorem simples {total : Bool} {i : StmtKind} (ok : simple p f entry site c vers σ i = some o) (good : Sound p total o.goals)
    (old : σ.low c = true) (h : Holds p f ℓ ρ σ s) : (∀ e, Calls.inside f s i = .error e → ¬Static.Named e) ∧
    ∀ d, Calls.inside f s i = .ok d → typed p f d.data = true → d.result = none ∧ o.exits = [] ∧
      plan p d.advice ⟨i,site,span⟩ = atom d.advice ∧
      ∃ τ ρ', o.next = some τ ∧ Agree c ρ ρ' ∧ Holds p f ℓ ρ' τ d.data := by
  have claim : ∀ {cls : Class} {t : Term}, σ.raise site cls t ∈ o.goals → cls ≠ .termination → t.holds p ρ :=
    fun {cls t} inside kind => good (σ.raise site cls t) inside (.inr kind) ρ h.fine h.facts
  cases i <;> try (simp only [simple,reduceCtorEq] at ok; done)
  case Let dst rv =>
    simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    simp only [Static.guarded] at ok
    obtain ⟨d0,decl0,_,plain,⟨claims,a,os⟩,known,lim,limit,⟨τ,vers1⟩,made,rfl⟩ := ok
    have plain : ∀ c, f.locals[dst]? = some c → stored c.ty = true := fun c decl => by rw [decl0] at decl; cases decl; exact plain
    obtain ⟨faults,values⟩ := rights h.sim h.shape known
    refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
    · have bad := (performBreaks real.1).mp ((unwritten (by simp)).symm.trans bad)
      obtain ⟨c',inside,no⟩ := faults e ((computeRaises real.1).mpr bad) real
      exact no (claim (List.mem_map_of_mem (f := fun c : Class × Term => σ.raise site c.1 c.2) inside)
        (claimClass known c' inside))
    · simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran
      obtain ⟨⟨v,t⟩,ran,u,put,rfl⟩ := ran
      obtain ⟨seen,sim,bound⟩ := values v t ran
      obtain ⟨live,put⟩ := assignSlot put
      obtain ⟨d,decl,fit⟩ := entersFit made seen live put shape plain
      obtain ⟨ρ',agree,holds⟩ := defines made (movedLow old) h.fine (by rw [movedFacts]; exact h.facts) sim decl fit seen
        put shape (movedLong h.long) (fun ty eq => by have := plain d decl; rw [eq] at this; cases this) (fun ρ' _ val g inside => by
          cases lim with
          | none => simp [below] at inside
          | some k =>
            obtain ⟨j,rfl,lt⟩ := bound k limit
            simp only [below,List.mem_singleton] at inside
            subst inside
            simp only [Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valInt,Term.valVar,val,seesNumber seen,Image.numInt]
            omega)
      exact ⟨rfl,rfl,rfl,τ,ρ',rfl,agree,holds⟩
  case Assign q o' =>
    refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
    · simp only [Calls.inside,Calls.write,bindError,pureError,mustError,reqError,and_false,exists_false,or_false,Prod.exists] at bad
      rcases bad with ⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩⟩ <;> exact real.1 rfl
    simp only [Calls.inside,Calls.write,bindOk,mustOk,pureOk,reqOk] at ran
    obtain ⟨_,_,⟨v,t⟩,read,u,put,rfl⟩ := ran
    obtain ⟨none,rest⟩ := writes ok old h read put shape
    exact ⟨rfl,none,rfl,rest⟩
  case Drop q =>
    refine ⟨fun e bad real => (performBreaks real.1).mp ((unwritten (by simp)).symm.trans bad),fun d ran shape => ?_⟩
    simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ran
    obtain ⟨u,gone,rfl⟩ := ran
    obtain ⟨none,rest⟩ := drops ok h gone shape
    exact ⟨rfl,none,rfl,rest⟩
  case BoundsCheck dst operand q =>
    simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨i,known,⟨ty,b⟩,ok',ok⟩ := ok
    simp only [Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,Static.guarded,Bool.and_eq_true,
      decide_eq_true_eq,Option.any_eq_true] at ok
    obtain ⟨m,long,_,⟨⟨copy,kind⟩,c0,decl0,plain⟩,⟨τ,vers1⟩,made,rfl⟩ := ok
    have plain : ∀ c, f.locals[dst]? = some c → stored c.ty = true := fun c decl => by rw [decl0] at decl; cases decl; exact plain
    have less : (i.lt m).holds p ρ := claim (.head _) (by simp)
    have sees : ∀ {t root w}, readOperand s operand = some (number root .Usize,t) → rowAt t q = some w →
        t = s ∧ i.val p ρ = .int root ∧ 0 ≤ root ∧ w.hi - w.lo = w.elems.length ∧
          m.val p ρ = .int w.elems.length ∧ root < (w.elems.length : Int) := by
      intro t root w read found
      cases stayed copy read
      have num := seesNumber (readSees h.sim known .refl read).1
      have range := (readNumber h.shape .refl kind read).2
      obtain ⟨root',path,k,xs,lo,hi⟩ := w
      obtain ⟨_,seen,_,row,low,high⟩ := placedRow h.sim h.shape ok' found
      dsimp only at seen row low high ⊢
      subst low high
      have size : m.val p ρ = .int xs.length := lengthVal long row seen
      rw [Term.holdsLt,num,size] at less
      rw [Static.inType] at range
      exact ⟨rfl,num,by simpa [Fits,Data.signed] using range.1,rfl,size,by simpa using less⟩
    refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
    · obtain ⟨_,_,r,t,w,read,found,out⟩ := (performBreaks real.1).mp ((unwritten (by simp)).symm.trans bad)
      obtain ⟨_,_,pos,all,_,lt⟩ := sees read found
      exact out ⟨pos,by rw [all]; exact lt⟩
    · simp only [Calls.inside,Full.perform,bindOk,mustOk] at ran
      obtain ⟨_,_,⟨x,t⟩,read,ran⟩ := ran
      split at ran <;> try contradiction
      rename_i r t' eq
      cases eq
      simp only [bindOk,mustOk,pureOk] at ran
      obtain ⟨w,found,_,_,u,put,rfl⟩ := ran
      obtain ⟨rfl,num,pos,_,size,lt⟩ := sees read found
      obtain ⟨live,put⟩ := assignSlot put
      have seen := (readSees h.sim known .refl read).1
      have shape' : typed p f u = true := shape
      obtain ⟨d,decl,fit⟩ := entersFit made seen live put shape' plain
      have low := lengthLow long (placeLow old ok')
      obtain ⟨ρ',agree,holds⟩ := defines made old h.fine h.facts h.sim decl fit seen put shape' h.long
        (fun ty eq => by have := plain d decl; rw [eq] at this; cases this) (fun ρ' same val g inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        have keep : m.val p ρ' = .int w.elems.length := by rw [← Term.sameVal (p := p) low same,size]
        rw [Term.holdsLt,Term.valVar,val,num,keep]
        simpa [Image.numInt] using lt)
      exact ⟨rfl,rfl,rfl,τ,ρ',rfl,agree,holds.fine,holds.facts,holds.sim,holds.shape,holds.long⟩
  case VariantCheck q k =>
    simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨ty,b⟩,ok',t,test,rfl⟩ := ok
    have yes : t.holds p ρ := claim (.head _) (by simp)
    refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
    · obtain ⟨_,root,path,x,j,found,tag,ne⟩ := (performBreaks real.1).mp ((unwritten (by simp)).symm.trans bad)
      obtain ⟨fit,seen,typed⟩ := placed h.sim h.shape ok' found
      rw [variantRight test fit,indexSees seen tag] at yes
      cases yes; exact ne rfl
    · simp only [Calls.inside,Full.perform,bindOk,mustOk,reqOk,pureOk] at ran
      obtain ⟨_,_,_,_,_,_,rfl⟩ := ran
      exact ⟨rfl,rfl,rfl,_,ρ,rfl,.refl,h.learn yes⟩
  case Ghost g =>
    cases g <;> try (simp only [simple,reduceCtorEq] at ok; done)
    case Let l value =>
      simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨x,ws⟩,bound,rfl⟩ := ok
      obtain ⟨ρ',agree,holds⟩ := Ghost.sound bound old h
      refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
      · simp only [Calls.inside,Full.perform,reduceCtorEq] at bad
      · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
        subst ran
        exact ⟨rfl,rfl,rfl,_,ρ',rfl,agree,holds⟩
    case LemmaCall i args =>
      simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨checks,facts⟩,_,rfl⟩ := ok
      refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
      · simp only [Calls.inside,Full.perform,reduceCtorEq] at bad
      · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
        subst ran
        refine ⟨rfl,rfl,rfl,_,ρ,rfl,.refl,h.fine,?_,h.sim,h.shape,h.long⟩
        intro t ht
        rcases List.mem_append.mp ht with prior | fresh
        · exact h.facts _ prior
        · exact claim (List.mem_append_right _ (List.mem_map_of_mem (f := σ.raise site .lemmaLaw) fresh)) (by simp)
    case If cond yes no =>
      simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨j,prop⟩,_,guardDs,_,test,_,ds,_,goal,_,rfl⟩ := ok
      have split : (Term.bin .or test test.not).holds p ρ := by
        rw [Term.holdsOr,Term.holdsNot]
        exact Classical.em _
      have guarded : (test.imp goal).holds p ρ := by
        rw [Term.imp,Term.holdsImp]
        intro yes
        have branch := h.learn yes
        exact good ((σ.assume test).raise j .assertion goal)
          (List.mem_append_right _ (.head _)) (.inr (by simp [Sym.raise])) ρ branch.fine branch.facts
      refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
      · simp only [Calls.inside,Full.perform,reduceCtorEq] at bad
      · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
        subst ran
        exact ⟨rfl,rfl,rfl,_,ρ,rfl,.refl,(h.learn split).learn guarded⟩
    case Assert =>
      simp only [simple,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨ds,_,t,_,rfl⟩ := ok
      have yes : t.holds p ρ := claim (List.mem_append_right _ (.head _)) (by simp)
      refine ⟨fun e bad real => ?_,fun d ran shape => ?_⟩
      · simp only [Calls.inside,Full.perform,reduceCtorEq] at bad
      · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
        subst ran
        exact ⟨rfl,rfl,rfl,_,ρ,rfl,.refl,h.learn yes⟩

/-! Conditions. -/

theorem operandLow (old : σ.low n = true) (known : operand σ cond = some a) : a.low n = true := by
  cases cond with
  | Const c =>
    cases c <;> simp only [operand,literalOf,Option.map_eq_some_iff,Option.some.injEq,reduceCtorEq] at known
    · subst known; rfl
    · subst known; split <;> rfl
    · obtain ⟨_,_,rfl⟩ := known; rfl
  | Copy l | Move l => exact Sym.lowAt old known

theorem branched (h : Sim p f ρ σ.cur s) (known : operand σ cond = some a) (copy : stays cond = true)
    (ok : branch s cond = .ok d) : ∃ q, d = {data := s, advice := {condition := q}} ∧ a.val p ρ = .bool q := by
  simp only [branch,bindOk,mustOk] at ok
  obtain ⟨⟨v,t⟩,read,rest⟩ := ok
  split at rest <;> try contradiction
  rename_i q t' eq
  cases eq
  rw [pureOk] at rest
  subst rest
  have same : t = s := by
    cases cond with
    | Move l => contradiction
    | Const | Copy =>
      simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
      first
      | obtain ⟨_,_,eq⟩ := read; cases eq; rfl
      | obtain ⟨_,_,_,_,eq⟩ := read; cases eq; rfl
  subst same
  exact ⟨q,rfl,seesBit (readSees h known .refl read).1⟩

theorem arrive {arms : List Arm} {arm : Arm} {next : Option Sym} {i : Nat} (ok : joined f n vers σ arms = some (next,i,vers'))
    (inside : arm ∈ arms) (h : Holds p f ℓ ρ arm.sym s) (before : ∀ h ∈ σ.facts, h.holds p ρ) (yes : arm.test.holds p ρ)
    (only : ∀ b ∈ arms, b.test.holds p ρ → b = arm) : ∃ τ ρ', next = some τ ∧ Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ s := by
  unfold joined at ok
  split at ok
  · rename_i none; cases List.isEmpty_iff.mp none; simp at inside
  · obtain ⟨⟨τ,j,vers1⟩,done,eq⟩ := Option.map_eq_some_iff.mp ok
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,_,_⟩ := eq
    obtain ⟨ρ',agree,holds⟩ := joins done inside h before yes only
    exact ⟨τ,ρ',rfl,agree,holds⟩

theorem yesHolds : (a.eq .yes).holds p ρ ↔ a.val p ρ = .bool true := Iff.rfl
theorem noHolds : (a.eq .no).holds p ρ ↔ a.val p ρ = .bool false := Iff.rfl

theorem branches {yes no : List Stmt} (one : Runs L entry ini yes (block p f entry yes))
    (two : Runs L entry ini no (block p f entry no)) :
    Steps L entry ini ⟨.If cond yes no,site,span⟩ (stmt p f entry ⟨.If cond yes no,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands
  simp only [stmt] at ok
  split at ok <;> try contradiction
  rename_i old
  simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨t,known,_,copy,a,okA,b,okB,⟨next',j,vers1⟩,meet,rfl⟩ := ok
  have low := operandLow old known
  have goodA : Sound p L.tot a.goals := good.left
  have goodB : Sound p L.tot b.goals := good.right
  refine instruct found (by simp) (fun e bad real => real.1 (branchInvalid bad)) (fun d ran _ _ => ?_) (fun d v ran some => ?_)
  · obtain ⟨q,rfl,val⟩ := branched h.sim known copy ran
    refine ⟨_,rfl,fun n' le => ?_⟩
    have only : ∀ ρ1, Agree c ρ ρ1 → ∀ q', (t.eq (if q' then .yes else .no)).holds p ρ1 → q' = q := by
      intro ρ1 same q' yes
      have := Term.sameVal (p := p) low same
      cases q' <;> simp only [if_true,if_false,Bool.false_eq_true,Term.holdsEq,yesVal,noVal,← this,val,
        Image.node.injEq,Label.bool.injEq,and_true] at yes <;> exact yes.symm
    have arm : ∀ ρ1, Agree c ρ ρ1 → ∀ (mark : Nat) (τ : Sym), ∀ b' ∈ (a.next.toList.map (Arm.mk (t.eq .yes) mark) ++
        b.next.toList.map (Arm.mk (t.eq .no) mark)), b'.test.holds p ρ1 →
          (if q then a.next else b.next) = some τ → b' = Arm.mk (t.eq (if q then .yes else .no)) mark τ := by
      intro ρ1 same mark τ b' member yes at'
      rcases List.mem_append.mp member with member | member <;>
        simp only [List.mem_map,Option.mem_toList] at member <;> obtain ⟨σ',eq,rfl⟩ := member
      · have := only ρ1 same true yes
        subst this
        simp only [if_true] at at' ⊢
        rw [eq] at at'; cases at'; rfl
      · have := only ρ1 same false yes
        subst this
        simp only [if_false,Bool.false_eq_true] at at' ⊢
        rw [eq] at at'; cases at'; rfl
    have join : ∀ n'' ≤ n', ∀ τ, (if q then a.next else b.next) = some τ → ∀ s', Models p f ℓ c ρ τ s' →
        L.Go n'' (.block next::k) s' := by
      rintro n'' le' τ at' s' ⟨ρ1,same,h'⟩
      have low' : t.holds p ρ1 = t.holds p ρ1 := rfl
      obtain ⟨τ',ρ2,rfl,more,h2⟩ := arrive meet (arm := Arm.mk (t.eq (if q then .yes else .no)) _ τ)
        (by
          refine List.mem_append.mpr ?_
          cases q
          · right; simp only [if_false,Bool.false_eq_true] at at' ⊢; simp [at']
          · left; simp only [if_true] at at' ⊢; simp [at'])
        h' (factsMove old same h.facts)
        (by rw [Term.holdsEq,← Term.sameVal low same,val]; cases q <;> rfl)
        (fun b' member yes => arm ρ1 same _ τ b' member yes at')
      exact (lands n'' (by omega)).next τ' rfl s' ⟨ρ2,agree.trans ((same.trans (more.less (by omega))).less base.le),h2⟩
    have exits : ∀ n'' ≤ n', ∀ x ∈ (if q then a.exits else b.exits), ∃ k', unwind x.leave x.depth (.block next::k) = .ok k' ∧
        ∀ s', Models p f ℓ c ρ x.sym s' → L.Go n'' k' s' := by
      intro n'' le' x inside
      obtain ⟨k',out,all⟩ := (lands n'' (by omega)).exits x (by
        cases q
        · exact List.mem_append_right _ inside
        · exact List.mem_append_left _ inside)
      exact ⟨k',out,fun s' m => all s' (m.lift agree base.le)⟩
    cases q
    · exact two _ _ _ _ _ _ okB goodB ⟨by omega,(base.move agree (Nat.le_refl c)).past⟩ (machine.start no) (machine.init no) n' s _
        ⟨ρ,.refl,h.learn (noHolds.mpr val)⟩ fun n'' le' => ⟨join n'' le',exits n'' le'⟩
    · exact one _ _ _ _ _ _ okA goodA (base.move agree (Nat.le_refl c)) (machine.start yes) (machine.init yes) n' s _
        ⟨ρ,.refl,h.learn (yesHolds.mpr val)⟩ fun n'' le' => ⟨join n'' le',exits n'' le'⟩
  · obtain ⟨q,rfl,_⟩ := branched h.sim known copy ran
    contradiction

#print axioms simples
#print axioms branches
end Makoto.S1.Raw.Full.Goal
