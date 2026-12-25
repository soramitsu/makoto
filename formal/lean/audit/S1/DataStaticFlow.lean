import DataStaticStep

/-! Control flow. `dest` reads, from a continuation of the control machine,
    which static states it accepts as its next state and at each loop exit.
    One step of a checked configuration ends in a checked configuration, in
    a correct return, or in a language fault. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (p : Program) (f : Func)

/-- `e` promises at least a state in `P`. -/
def Meets (e : St) (P : St → Prop) : Prop := ∃ e', Sub p f e e' ∧ P e'

structure Dest where
  next : St → Prop
  exit : Bool → Nat → St → Prop

def Fine (o : Out) (D : Dest) : Prop := (∀ e, o.next = some e → Meets p f e D.next) ∧
  ∀ x ∈ o.exits, Meets p f x.2.2 (D.exit x.1 x.2.1)

def Flows (code : Block) (st : St) (D : Dest) : Prop := ∃ o, block p f code st = some o ∧ Fine p f o D

/-- `inv` is an invariant at the top of the loop. -/
def Again (l : Loop) (D : Dest) (inv : St) : Prop :=
  ∃ r, round p f (block p f l.head) l.cond (block p f l.body) inv = some r ∧
    (∀ e ∈ r.back, Sub p f e inv) ∧ (∀ e ∈ r.leave, Meets p f e D.next) ∧
    ∀ x ∈ r.outs, Meets p f x.2.2 (D.exit x.1 x.2.1)

def reenter (l : Loop) (D : Dest) (e : St) : Prop := Meets p f e (Again p f l D)

def inside (l : Loop) (D : Dest) : Dest where
  next := reenter p f l D
  exit leave d := match d with
    | 0 => if leave then D.next else reenter p f l D
    | d+1 => D.exit leave d

def dest : Spine Window → Dest
  | [] => ⟨fun _ => False,fun _ _ _ => False⟩
  | .block c::k => ⟨fun st => Flows p f (machine.rest c) st (dest k),(dest k).exit⟩
  | .loop l .head _::k =>
    { next := fun a => ∃ u, operand p f a l.cond = some (.Bool,u) ∧ Meets p f u (dest k).next ∧
        Flows p f l.body u (inside p f l (dest k))
      exit := fun leave d => match d with
        | 0 => fun _ => False
        | d+1 => (dest k).exit leave d }
  | .loop l _ _::k => inside p f l (dest k)

variable {p f} {st u a e : St} {s t : Store} {D : Dest} {P : St → Prop} {k : Spine Window} {l : Loop}

theorem Meets.self (h : P e) : Meets p f e P := ⟨e,.refl,h⟩
theorem Meets.after (one : Sub p f a e) (two : Meets p f e P) : Meets p f a P := by
  obtain ⟨x,sub,h⟩ := two
  exact ⟨x,one.trans sub,h⟩

theorem unwound {leave : Bool} {d : Nat} (ok : (dest p f k).exit leave d e) :
    ∃ out, unwind leave d k = .ok out ∧ Meets p f e (dest p f out).next := by
  induction k generalizing d with
  | nil => exact ok.elim
  | cons x k ih =>
    cases x with
    | block c => simpa [unwind] using ih ok
    | loop l q first =>
      cases d with
      | succ d => cases q <;> simpa [unwind] using ih ok
      | zero =>
        cases q
        case head => exact ok.elim
        all_goals
          cases leave
          · exact ⟨.loop l .top false::k,rfl,.self ok⟩
          · exact ⟨k,rfl,.self ok⟩

theorem settled {pass : St → Option Round} {n : Nat} {r : Round} (ok : settle pass n st = some r) :
    ∃ inv, Sub p f st inv ∧ pass inv = some r ∧ ∀ e ∈ r.back, Sub p f e inv := by
  induction n generalizing st with
  | zero => contradiction
  | succ n ih =>
    simp only [settle,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨r',one,ok⟩ := ok
    split at ok
    · rename_i same
      cases ok
      exact ⟨st,.refl,one,fun e inside => by have := (folded (p := p) (f := f) (a := st)).2 e inside; rwa [same] at this⟩
    · obtain ⟨inv,sub,rest⟩ := ih ok
      exact ⟨inv,folded.1.trans sub,rest⟩

theorem ofOuter {xs : List (Bool × Nat × St)} {b : Bool} {d : Nat}
    (inside : (b,d+1,e) ∈ xs) : (b,d,e) ∈ outer xs := List.mem_filterMap.mpr ⟨_,inside,rfl⟩

theorem ofHere {xs : List (Bool × Nat × St)} {b : Bool} (inside : (b,0,e) ∈ xs) : e ∈ here b xs :=
  List.mem_filterMap.mpr ⟨_,inside,by simp⟩

/-- The head of a loop runs from its invariant. -/
theorem looped (ok : Again p f l (dest p f k) e) {first : Bool} :
    Flows p f l.head e (dest p f (.loop l .head first::k)) := by
  have whole := ok
  obtain ⟨r,pass,back,leave,outs⟩ := ok
  simp only [round,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at pass
  obtain ⟨h,head,_,deep,pass⟩ := pass
  refine ⟨h,head,?_⟩
  have exits : ∀ x ∈ h.exits, (∀ b d e, (b,d,e) ∈ outer h.exits → Meets p f e ((dest p f k).exit b d)) →
      Meets p f x.2.2 ((dest p f (.loop l .head first::k)).exit x.1 x.2.1) := by
    rintro ⟨b,d,e⟩ inside out
    cases d with
    | zero => simpa using List.all_eq_true.mp deep _ inside
    | succ d => exact out b d e (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)
  split at pass
  · rename_i a next
    simp only [Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,Prod.exists] at pass
    obtain ⟨t,u,cond,_,rfl,b,body,rfl⟩ := pass
    refine ⟨?_,fun x inside => exits x inside fun b d e o => outs (b,d,e) (List.mem_append.mpr (.inl o))⟩
    intro e eq
    rw [next] at eq; cases eq
    refine .self ⟨u,cond,leave u (by simp),b,body,?_,?_⟩
    · intro e eq
      exact .self ⟨_,back e (by simp [eq]),whole⟩
    · rintro ⟨b',d,e⟩ inside
      cases d with
      | succ d => exact outs (b',d,e) (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)))
      | zero =>
        cases b'
        · exact .self ⟨_,back e (List.mem_append.mpr (.inr (ofHere inside))),whole⟩
        · exact leave e (List.mem_cons_of_mem _ (ofHere inside))
  · rename_i next
    simp only [Option.pure_def,Option.some.injEq] at pass
    subst pass
    exact ⟨fun e eq => (next e eq).elim,
      fun x inside => exits x inside fun b d e o => outs (b,d,e) o⟩

theorem splitBlock {x : Stmt} {xs : Block} (ok : Flows p f (x::xs) st D) :
    ∃ a, stmt p f x st = some a ∧ Fine p f a ⟨fun e => Flows p f xs e D,D.exit⟩ := by
  obtain ⟨o,ok,next,exits⟩ := ok
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,one,ok⟩ := ok
  refine ⟨a,one,?_⟩
  split at ok
  · rename_i eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨fun e h => by rw [eq] at h; contradiction,exits⟩
  · rename_i u eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,rest,rfl⟩ := ok
    refine ⟨fun e h => ?_,fun x inside => exits x (List.mem_append.mpr (.inl inside))⟩
    rw [eq] at h; cases h
    exact .self ⟨b,rest,next,fun x inside => exits x (List.mem_append.mpr (.inr inside))⟩

/-! One step. -/

/-- A configuration whose continuation accepts a state that describes the
    store. -/
def Inv (p : Program) (f : Func) (c : Config Window) (s : Store) : Prop :=
  c.saved = [] ∧ ∃ st, Models p f st s ∧ (dest p f c.live.stack).next st

structure Closed (p : Program) (f : Func) : Prop where
  locals : ∀ (l : Nat) d, f.locals[l]? = some d → bounded p 64 d.ty = true
  ret : bounded p 64 f.ret = true

theorem shaped (ty : Closed p f) (m : Models p f st s) : typed p f s = true := by
  simp only [Full.typed,Bool.and_eq_true,beq_iff_eq,zipAll]
  exact ⟨m.size,fun k v d a b => hasFits (ty.locals k d b) (m.typed k v d a b)⟩

theorem finished {v : Value} (ty : Closed p f) (m : Models p f st s) (none : closed p f st = true)
    (good : Has p false f.ret v) : finish p f s v = true := by
  simp only [finish,Bool.and_eq_true,List.isEmpty_iff]
  refine ⟨⟨List.flatMap_eq_nil_iff.mpr fun x inside => ?_,hasLive good⟩,hasFits ty.ret good⟩
  obtain ⟨l,at'⟩ := List.mem_iff_getElem?.mp inside
  have lt : l < f.locals.length := by rw [← m.size]; exact (List.getElem?_eq_some_iff.mp at').choose
  have decl := List.getElem?_eq_getElem lt
  simp only [closed,List.all_eq_true] at none
  have := none (f.locals[l],l) (List.mem_zipIdx_iff_getElem?.mpr (by simp [decl]))
  simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at this
  exact this.elim (m.none l x · at') fun plain => freeOwners plain (m.typed l x _ at' decl)

variable {b : Budget} {c : Config Window} {d : Change}

def Ends (p : Program) (f : Func) (b : Budget) (c : Config Window) (d : Change) : Prop :=
  typed p f d.data = true ∧
  (((step machine p b d.advice c).status = .running ∧ d.result = none ∧
      Inv p f (step machine p b d.advice c).state d.data) ∨
    ((step machine p b d.advice c).status = .returned ∧ ∃ v, d.result = some v ∧ finish p f d.data v = true))

theorem continues (ty : Closed p f) (alone : c.saved = [])
    {k' : Spine Window} {n : Nat} {w : Bool}
    (eq : (step machine p b d.advice c).status = .running ∧
      (step machine p b d.advice c).state = {c with live := {c.live with stack := k', waited := w}, ticks := n})
    (none : d.result = none) (m : Models p f u d.data) (ok : Meets p f u (dest p f k').next) : Ends p f b c d := by
  obtain ⟨st,sub,ok⟩ := ok
  refine ⟨shaped ty m,.inl ⟨eq.1,none,?_⟩⟩
  rw [eq.2]
  exact ⟨alone,st,sub _ m,ok⟩

/-- The control step of a statement within the budget. -/
theorem fetched' {w next : Window} {x : Stmt} {adv : Advice} (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (x,next)) (room : c.ticks < b.steps) (one : adv.moreTasks = false) :
    step machine p b adv c = act machine b
      {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1} (plan p adv x) := by
  have : ¬ c.ticks + 1 > b.steps := by omega
  simp [step,top,dispatch,found,fetch,one,this]

theorem returns (ty : Closed p f) (alone : c.saved = []) (m : Models p f st s) {w next : Window} {arg : Option Operand}
    {site : Nat} {span : Span} (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (⟨.Return arg,site,span⟩,next)) (room : c.ticks < b.steps)
    {o : Out} (ok : action p f (.Return arg) st = some o) : Safe (perform f s (.Return arg)) (Ends p f b c) := by
  have stops : (step machine p b {} c).status = .returned := by
    rw [fetched' top found room rfl]
    simp [plan,act,alone]
  match arg,ok with
  | none,ok =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def] at ok
    obtain ⟨_,⟨unit',free⟩,_⟩ := ok
    exact ⟨shaped ty m,.inr ⟨stops,unit,rfl,finished ty m free (by rw [unit']; exact .unit)⟩⟩
  | some o',ok =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Prod.exists] at ok
    obtain ⟨t,u,read,_,⟨rfl,_,free⟩,_⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m read
    simp only [perform,read,must]
    exact ⟨shaped ty m,.inr ⟨stops,v,rfl,finished ty m free good⟩⟩

theorem statement (ty : Closed p f) (alone : c.saved = []) (m : Models p f st s) {w next : Window} {x : Stmt}
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next)) (room : c.ticks < b.steps)
    {o : Out} (ok : stmt p f x st = some o) (fine : Fine p f o (dest p f (.block next::k))) :
    Safe (perform f s x.kind) (Ends p f b c) := by
  obtain ⟨kind,site,span⟩ := x
  simp only [stmt] at ok
  have atom : ∀ u, atomic p f st kind = some u → o = ⟨some u,[]⟩ →
      (∀ adv, adv = {} → plan p adv ⟨kind,site,span⟩ = .next) → Safe (perform f s kind) (Ends p f b c) := by
    intro u made eq plain
    subst eq
    refine (atomicOk m made).weaken fun d ⟨adv,empty,m⟩ => ?_
    refine continues ty alone (k' := .block next::k) (n := c.ticks+1) (w := false) ?_ empty m (fine.1 u rfl)
    rw [fetched' top found room (by rw [adv]),plain _ adv]
    exact ⟨rfl,rfl⟩
  cases kind
  case Let | Assign | Drop | BoundsCheck | RangeCheck | VariantCheck | Ghost =>
    simp only [action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    exact atom u ok rfl (by rintro _ rfl; rfl)
  case Call | Spawn | WithLock => simp [action,atomic] at ok
  all_goals try simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  case If cond yes no =>
    obtain ⟨t,u,read,_,rfl,a,one,b',two,rfl⟩ := ok
    obtain ⟨q,r,eq,m⟩ := branchOk m read
    simp only [perform,eq]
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
    simp only [perform,eq]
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
  case Return arg => exact returns ty alone m top found room ok

end Makoto.S1.Raw.Full.Static
