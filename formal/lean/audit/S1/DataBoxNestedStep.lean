import DataBoxNested

/-! Local progress at every depth in the same one-frame oracle engine.
    Ordinary statements use Static's primitive proofs. The branch proof
    follows DataStaticFlow, with the extended checker on continuations.
    Each completed effect uses at most one fresh name. -/
namespace Makoto.S1.Raw.Full.BoxOracle.Nested
open Schema
open Static hiding stmt action block arm arms Flows Again reenter inside dest unwound looped splitBlock Inv Ends continues statement advance
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {f : Func} {st u : St} {s : Store} {k : Spine Window}
  {b : Budget} {c : Config Window} {oracle : Oracle} {r : State}

private theorem ordinary (ty : Closed p f) (alone : c.saved = []) (m : Models p f st s) {w next : Window} {x : Stmt}
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next)) (room : c.ticks < b.steps)
    (other : select x.kind = none) {o : Out} (ok : stmt p f x st = some o) (fine : Fine p f o (dest p f (.block next::k))) :
    Safe (Full.perform f s x.kind) (Ends p f b c) := by
  obtain ⟨kind,site,span⟩ := x
  simp only [stmt] at ok
  have atom : ∀ u, atomic p f st kind = some u → o = ⟨some u,[]⟩ →
      (∀ adv, adv = {} → plan p adv ⟨kind,site,span⟩ = .next) → Safe (Full.perform f s kind) (Ends p f b c) := by
    intro u made eq plain
    subst eq
    refine (atomicOk m made).weaken fun d ⟨adv,empty,m⟩ => ?_
    refine continues ty alone (k' := .block next::k) (n := c.ticks+1) (w := false) ?_ empty m (fine.1 u rfl)
    rw [fetched' top found room (by rw [adv]),plain _ adv]
    exact ⟨rfl,rfl⟩
  cases kind
  case Let | Assign | Drop | BoundsCheck | RangeCheck | VariantCheck | Ghost =>
    simp only [action,Static.action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    exact atom u ok rfl (by rintro _ rfl; rfl)
  case Call => simp [action,call,other] at ok
  case Spawn | WithLock => simp [action,Static.action,atomic] at ok
  case Return arg =>
    simp only [action] at ok
    refine (Static.returns ty alone m top found room ok).weaken fun d post => ?_
    obtain ⟨typed,⟨running,_,_⟩ | done⟩ := post
    · simp only [step,top,dispatch,found,fetch,locking,Bool.false_and,Bool.false_eq_true,if_false] at running
      split at running
      · contradiction
      · simp only [plan] at running
        split at running <;> simp [act,alone,stop] at running
    · exact ⟨typed,.inr done⟩
  all_goals try simp only [action,Static.action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  case If cond yes no =>
    obtain ⟨t,u,read,_,rfl,a,one,b',two,rfl⟩ := ok
    obtain ⟨q,r,eq,m⟩ := branchOk m read
    simp only [Full.perform,eq]
    refine continues ty alone (k' := .block (machine.start (if q then yes else no))::.block next::k)
      (n := c.ticks+1) (w := false) ?_ rfl m (.self ?_)
    · rw [fetched' top found room rfl]; exact ⟨rfl,rfl⟩
    · have side : ∀ {code : Block} {z : Out}, block p f code u = some z →
          (∀ e, z.next = some e → e ∈ a.next.toList ++ b'.next.toList) → (∀ x ∈ z.exits, x ∈ a.exits ++ b'.exits) →
          Flows p f (machine.rest (machine.start code)) u (dest p f (.block next::k)) := by
        intro code z ok here there
        rw [machine.init]
        refine ⟨z,ok,fun e eq => ?_,fun x inside => fine.2 x (there x inside)⟩
        obtain ⟨y,eq,sub⟩ := met (p := p) (f := f) (here e eq)
        exact (fine.1 y eq).after sub
      cases q
      · exact side two (fun e eq => by simp [eq]) (fun x inside => by simp [inside])
      · exact side one (fun e eq => by simp [eq]) (fun x inside => by simp [inside])
  case Switch scrutinee as =>
    obtain ⟨t,u,read,_,total,all,ok,rfl⟩ := ok
    have each : ∀ {as : List SwitchArm} {moved : Bool} {all : List Out}, arms p f as moved t u = some all →
        ∀ (i : Nat) (y : SwitchArm), as[i]? = some y → ∃ w z, arrive p f moved t u y.pattern = some w ∧
          block p f y.body w = some z ∧ z ∈ all := by
      intro as moved
      induction as with
      | nil => simp
      | cons y as ih =>
        intro all ok i y' at'
        simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨z,one,zs,rest,rfl⟩ := ok
        cases i with
        | zero =>
          simp at at'; subst at'
          obtain ⟨pat,code⟩ := y
          simp only [arm,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
          obtain ⟨w,start,body⟩ := one
          exact ⟨w,z,start,body,by simp⟩
        | succ i =>
          obtain ⟨w,z',start,body,inside⟩ := ih rest i y' (by simpa using at')
          exact ⟨w,z',start,body,by simp [inside]⟩
    obtain ⟨i,pat,w',t',eq,at',start,m⟩ := selectOk m read total fun i pat at' => by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at at'
      obtain ⟨y,at',rfl⟩ := at'
      obtain ⟨w,_,start,_⟩ := each ok i y at'
      exact ⟨w,start⟩
    simp only [List.getElem?_map,Option.map_eq_some_iff] at at'
    obtain ⟨y,at',rfl⟩ := at'
    obtain ⟨w2,z,start',body,inside⟩ := each ok i y at'
    rw [start] at start'; cases start'
    simp only [Full.perform,eq]
    refine continues ty alone (k' := .block (machine.start y.body)::.block next::k)
      (n := c.ticks+1) (w := false) ?_ rfl m (.self ?_)
    · rw [fetched' top found room rfl]
      simp only [plan,at',act,moving,Config.set]
      exact ⟨rfl,rfl⟩
    · show Flows p f (machine.rest (machine.start y.body)) w' (dest p f (.block next::k))
      rw [machine.init]
      refine ⟨z,body,fun e eq => ?_,fun x here => fine.2 x (List.mem_flatMap.mpr ⟨z,inside,here⟩)⟩
      obtain ⟨y',eq',sub⟩ := met (p := p) (f := f) (List.mem_filterMap.mpr ⟨z,inside,eq⟩)
      exact (fine.1 y' eq').after sub
  case While head cond invs decs body unroll =>
    obtain ⟨r,ok,rfl⟩ := ok
    obtain ⟨inv,sub,pass,back⟩ := settled (p := p) (f := f) ok
    refine continues ty alone (k' := .loop ⟨site,head,cond,invs,decs,body⟩ .top true::.block next::k)
      (n := c.ticks+1) (w := false) ?_ rfl m ?_
    · rw [fetched' top found room rfl]; exact ⟨rfl,rfl⟩
    · refine .self ⟨inv,sub,r,pass,back,fun e inside => ?_,fine.2⟩
      obtain ⟨y,eq,sub⟩ := met (p := p) (f := f) inside
      exact (fine.1 y eq).after sub
  case Break depth =>
    subst ok
    obtain ⟨st',sub,out⟩ := fine.2 (true,depth,st) (by simp)
    obtain ⟨k',eq,go⟩ := unwound (k := .block next::k) out
    refine continues ty alone (k' := k') (n := c.ticks+1) (w := false) ?_ rfl m (go.after sub)
    rw [fetched' top found room rfl]
    simp only [plan,act,eq,moving,Config.set]
    trivial
  case Continue depth =>
    subst ok
    obtain ⟨st',sub,out⟩ := fine.2 (false,depth,st) (by simp)
    obtain ⟨k',eq,go⟩ := unwound (k := .block next::k) out
    refine continues ty alone (k' := k') (n := c.ticks+1) (w := false) ?_ rfl m (go.after sub)
    rw [fetched' top found room rfl]
    simp only [plan,act,eq,moving,Config.set]
    trivial
  case Unreachable => exact ⟨by simp,by simp,by simp⟩

def Next (p : Program) (f : Func) (b : Budget) (c : Config Window)
    (r : State) (d : Change) : Prop :=
  Ends p f b c ⟨d.data.store,d.advice,d.result⟩ ∧ r.stock.length ≤ d.data.stock.length+1

private theorem lifted {e : X Full.Change} (ok : Safe e (Ends p f b c)) :
    Safe (liftX r e) (Next p f b c r) := by
  cases e with
  | error => exact ok
  | ok d => exact ⟨ok,Nat.le_succ _⟩

private theorem statement (ty : Closed p f) (alone : c.saved = []) (m : Models p f st r.store)
    {w next : Window} {x : Stmt} (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (x,next)) (room : c.ticks < b.steps)
    {o : Out} (ok : stmt p f x st = some o) (fine : Fine p f o (dest p f (.block next::k)))
    (enoughNames : 0 < r.stock.length) (distinct : ((engine oracle).books r).Nodup) :
    Safe (perform oracle p f r x.kind) (Next p f b c r) := by
  cases pick : select x.kind with
  | none =>
    rw [perform,pick]
    exact lifted (ordinary ty alone m top found room pick ok fine)
  | some choice =>
    obtain ⟨l,i,o'⟩ := choice
    obtain ⟨kind,site,span⟩ := x
    have eq : kind = _ := listed pick
    subst kind
    simp only [stmt,action,call,select,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨u,check',rfl⟩ := ok
    cases stock : r.stock with
    | nil => simp [stock] at enoughNames
    | cons a rest =>
      obtain ⟨t,ran,go,where',_,models,response⟩ :=
        progresses ty m stock check' top found room distinct
      rw [top,effectAt,found] at ran
      change perform oracle p f r (.Call (some l) (.Fn i) [.Value o'] []) = .ok {data := t} at ran
      rw [ran]
      exact ⟨continues ty alone ⟨go,where'⟩ rfl models (fine.1 _ rfl),enough response⟩

/-- From an invariant, the effect at the next instruction and the control
    step that follows it stay inside the invariant, return, or name a fault. -/
theorem advance (ty : Closed p f) (inv : Inv p f c r.store) (room : spent machine b c = false)
    (enoughNames : 0 < r.stock.length) (distinct : ((engine oracle).books r).Nodup) :
    Safe (effectAt machine (engine oracle) p f r c.live.stack) (Next p f b c r) := by
  obtain ⟨alone,st,m,ok⟩ := inv
  match top : c.live.stack with
  | [] => rw [top] at ok; exact ok.elim
  | .block w::k =>
    rw [top] at ok
    have view := machine.current w
    simp only [effectAt]
    cases found : machine.fetch w with
    | none =>
      rw [found] at view
      have empty : machine.rest w = [] := by cases h : machine.rest w <;> simp_all [uncons]
      obtain ⟨o,code,fine⟩ := ok
      rw [empty] at code
      simp only [block,Option.some.injEq] at code
      subst code
      refine ⟨?_,Nat.le_succ _⟩
      refine continues ty alone (k' := k) (n := c.ticks) (w := c.live.waited) ?_ rfl m (fine.1 st rfl)
      simp only [step,top,dispatch,found,fetch,moving,Config.set]
      trivial
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at view
      have code : machine.rest w = x :: machine.rest next := by
        cases h : machine.rest w <;> simp_all [uncons]
      have go : Flows p f (x :: machine.rest next) st (dest p f k) := by rw [← code]; exact ok
      obtain ⟨o,ok,fine⟩ := splitBlock go
      have left : c.ticks < b.steps := by
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
        omega
      exact statement ty alone m top found left ok fine enoughNames distinct
  | .loop l q first::k =>
    rw [top] at ok
    cases q with
    | top =>
      have left : ¬ c.ticks + 1 > b.steps := by
        simp only [spent,top,decide_eq_false_iff_not] at room
        omega
      obtain ⟨e,sub,again⟩ := ok
      refine ⟨?_,Nat.le_succ _⟩
      refine continues ty alone (k' := .block (machine.start l.head)::.loop l .head false::k)
        (n := c.ticks+1) (w := c.live.waited) ?_ rfl m ⟨e,sub,?_⟩
      · simp only [step,top,dispatch,phaseStep,left,if_false,moving,Config.set]
        trivial
      · show Flows p f (machine.rest (machine.start l.head)) e _
        rw [machine.init]
        exact looped again
    | head =>
      obtain ⟨u,read,leave,body⟩ := ok
      obtain ⟨q,t,eq,m⟩ := branchOk m read
      show Safe (liftX r (Full.branch r.store l.cond)) _
      apply lifted
      rw [eq]
      cases q with
      | true =>
        refine continues ty alone (k' := .block (machine.start l.body)::.loop l .body false::k)
          (n := c.ticks) (w := c.live.waited) ?_ rfl m (.self ?_)
        · simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,if_true,moving,Config.set]
          trivial
        · show Flows p f (machine.rest (machine.start l.body)) u _
          rw [machine.init]
          exact body
      | false =>
        refine continues ty alone (k' := k) (n := c.ticks) (w := c.live.waited) ?_ rfl m leave
        simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,moving,Config.set]
        trivial
    | body =>
      refine ⟨?_,Nat.le_succ _⟩
      refine continues ty alone (k' := .loop l .top false::k) (n := c.ticks) (w := c.live.waited) ?_ rfl m
        (.self ok)
      simp only [step,top,dispatch,phaseStep,moving,Config.set]
      trivial

#print axioms advance
end Makoto.S1.Raw.Full.BoxOracle.Nested
