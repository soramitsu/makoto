import DataGoalGen

/-! Two ways to follow a run. The first allows it to stop only for lack of
    fuel or steps. The second finds a step budget from which it returns. Both
    are closed under one step of the driver, which is all that the soundness
    proof of the generator uses. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

variable {p : Program} {f : Func} {Q : Store → Value → Prop} {b : Budget} {c c' : Config Window} {s : Store}
variable {k k' : Spine Window} {n n' : Nat} {adv : Advice} {w next : Window} {x : Stmt}

/-- The machine of one activation. It may also write its exclusive parameters. -/
def lone : Engine Store Value Fault := {engine with perform := fun _ => Calls.inside}

abbrev effect (p : Program) (f : Func) (s : Store) (k : Spine Window) : X Change := effectAt machine lone p f s k

theorem plainWrite (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut) {i : StmtKind} : Calls.inside f s i = Full.perform f s i := by
  cases i <;> try rfl
  case Assign q o =>
    simp only [Calls.inside,Calls.write,Full.perform,Calls.writable]
    cases at' : f.params[q.localId]? with
    | some q' =>
      have no := plain q' (List.mem_of_getElem? at')
      have lt := (List.getElem?_eq_some_iff.mp at').choose
      cases f.locals[q.localId]? <;> simp [no,require,must,Nat.not_le.mpr lt] <;> rfl
    | none =>
      have far := List.getElem?_eq_none_iff.mp at'
      cases f.locals[q.localId]? <;> simp [require,must,far] <;> rfl

/-- Without exclusive parameters it is the machine of one frame. -/
theorem alike (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut) {k : Spine Window} :
    effectAt machine engine p f s k = effect p f s k := by
  simp only [effect,effectAt]
  split
  · split
    · exact (plainWrite plain).symm
    · rfl
  · rfl
  · rfl
  · rfl

/-! Contracts on the values of a call. -/

/-- The values of the arguments, as the contracts see them. -/
def inputs (args : List Value) (l : Nat) : Image := ((args[l]?).map image).getD .unit

/-- No slice among the arguments is longer than the goals assume. -/
def Within (p : Program) (f : Func) (args : List Value) : Prop :=
  ∀ (k : Nat) v d ty, args[k]? = some v → f.locals[k]? = some d → d.ty = .Slice ty → v.children.length ≤ most p ty

/-- The arguments satisfy every `requires` clause, and slices have a length
    within the limit. -/
def Requires (p : Program) (f : Func) (args : List Value) : Prop :=
  Within p f args ∧ ∀ c ∈ f.requires, (mean p ⟨inputs args,inputs args,.unit,fun _ => .unit⟩ c.prop).yes

/-- The value in the slot of a local. -/
def slot (t : Store) (l : Nat) : Value := (t.locals[l]?).getD empty

/-- What a postcondition calls the values of the parameters now. Those of
    exclusive loans are in the last store `t`. -/
def finals (f : Func) (ini : Nat → Image) (t : Store) (l : Nat) : Image :=
  if exclusive f l then image (slot t l) else ini l

/-- The postcondition. `ini` holds the values of the arguments, and `t` is the
    store at the return. -/
def Post (p : Program) (f : Func) (ini : Nat → Image) (t : Store) (v : Value) : Prop :=
  ∀ c ∈ f.ensures, (mean p ⟨finals f ini t,ini,image v,fun _ => .unit⟩ c.prop).yes

/-- A returned value and the last store satisfy every `ensures` clause. -/
def Promises (p : Program) (f : Func) (args : List Value) (t : Store) (v : Value) : Prop := Post p f (inputs args) t v

/-- The exclusive parameters are complete. -/
def Kept (f : Func) (t : Store) : Prop := ∀ l, exclusive f l = true → (slot t l).live = true

/-- They are, and have their types. -/
def Complete (p : Program) (f : Func) (t : Store) : Prop :=
  ∀ l d, exclusive f l = true → f.locals[l]? = some d → Static.Has p false d.ty (slot t l)

/-- An exclusive slice has as many elements as the one that was lent. -/
def Spans (p : Program) (f : Func) (args : List Value) (t : Store) : Prop :=
  ∀ (k : Nat) v d, exclusive f k = true → args[k]? = some v → f.locals[k]? = some d → Static.sliced p d.ty = true →
    (slot t k).children.length = v.children.length

/-- The store `u` of a caller after a call came back to the store `s`. The
    callee left the store `r` and the value `v`. -/
def Delivered (back : Calls.Targets) (s r : Store) (dst : Option Nat) (v : Value) (u : Store) : Prop :=
  ∃ views w, Calls.restore views (back.map fun x => (x.2,slot r x.1)) s = some w ∧
    match dst with
    | none => u.locals = w.locals
    | some l => ∃ z, w.replace l v = some z ∧ u.locals = z.locals

/-- The control step after `adv` runs on, and its continuation is `k'`. The
    budget has no influence on the state while it lasts. -/
def Moves (p : Program) (c : Config Window) (adv : Advice) (k' : Spine Window) : Prop :=
  ∃ c', c'.live.stack = k' ∧ c'.saved = c.saved ∧ c'.ticks ≤ c.ticks+1 ∧
    ∀ b, spent machine b c = false → (step machine p b adv c).status = .running ∧ (step machine p b adv c).state = c'

/-- The index of the next step. Without a termination argument it is the
    remaining fuel. -/
def Next (tot : Bool) (n' n : Nat) : Prop := if tot then n' = n else n' < n

/-- No call runs next. -/
def Quiet (k : Spine Window) : Prop := ∀ w r x next, k = .block w::r → machine.fetch w = some (x,next) →
  ∀ dst i args ghosts, x.kind ≠ .Call dst i args ghosts

/-- One way to follow a run. If `tot` holds, the run has to end. `may` has the
    functions that it can call, and `low` the arguments that a function may
    give to itself. -/
structure Logic (p : Program) (f : Func) (Q : Store → Value → Prop) where
  tot : Bool
  may : Nat → Prop
  low : List Value → Prop
  G : Nat → Config Window → Store → Prop
  move : ∀ {n c s}, Quiet c.live.stack → (∀ e, effect p f s c.live.stack = .error e → ¬Static.Named e) →
    (∀ d, effect p f s c.live.stack = .ok d → d.result = none → typed p f d.data = true → ∃ k', Moves p c d.advice k' ∧
      ∀ n' c', Next tot n' n → c'.live.stack = k' → G n' c' d.data) →
    (∀ d v, effect p f s c.live.stack = .ok d → d.result = some v → Kept f d.data → Q d.data v) → G n c s
  print : ∀ {n c s w next k dst i site span args ghosts out}, c.live.stack = .block w::k →
    machine.fetch w = some (⟨.Call dst (.Fn i) args ghosts,site,span⟩,next) →
    Calls.printSite p dst i args ghosts = some out →
    (∀ n' c', Next tot n' n → c'.live.stack = .block next::k → G n' c' s) → G n c s
  input : ∀ {n c s w next k l i site span}, c.live.stack = .block w::k →
    machine.fetch w = some (⟨.Call (some l) (.Fn i) [] [],site,span⟩,next) →
    Calls.readSite p (some l) i [] [] = true →
    (∀ (b : Option UInt8) t, Static.Has p false Calls.byteType (Calls.byteValue b) → s.replace l (Calls.byteValue b) = some t → typed p f t = true →
      ∀ n' c', Next tot n' n → c'.live.stack = .block next::k → G n' c' t) → G n c s
  call : ∀ {n c s w next k dst i site span g} {args : List Arg}, c.live.stack = .block w::k →
    machine.fetch w = some (⟨.Call dst (.Fn i) args [],site,span⟩,next) → p.fns[i]? = some g → g.body.isSome = true → may i →
    (∀ vs looks back t, Calls.lend p (Calls.elems p g) s 0 g.params args = some (vs,looks,back,t) → Requires p g vs ∧
      (tot = true → g.mayDiverge = false ∧ (g = f → low vs)) ∧ ∀ v r u, Static.Has p false g.ret v → Complete p g r → Spans p g vs r → Promises p g vs r v →
        Delivered back t r dst v u → typed p f u = true → ∀ n' c', Next tot n' n → c'.live.stack = .block next::k → G n' c' u) → G n c s

def Logic.Go (L : Logic p f Q) (n : Nat) (k : Spine Window) (s : Store) : Prop :=
  ∀ c : Config Window, c.live.stack = k → L.G n c s

theorem Next.le {tot : Bool} (h : Next tot n' n) : n' ≤ n := by
  unfold Next at h; split at h <;> omega

theorem room (enough : c.ticks + 1 ≤ b.steps) : spent machine b c = false := by
  unfold spent
  split <;> simp <;> omega

/-- The result of a run that stops only for lack of fuel or steps. -/
def Clean (Q : Store → Value → Prop) : Result → Prop
  | .success out => Q out.memory out.value
  | .rejected why _ _ => why = .limit

theorem noKept (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut) {t : Store} : Kept f t := by
  intro l yes
  obtain ⟨q,at',mode⟩ := (Option.any_eq_true ..).mp yes
  exact absurd (of_decide_eq_true mode) (plain q (List.mem_of_getElem? at'))

/-- The static check refuses calls, so in its invariant none runs next. -/
theorem noCall (ty : Static.Closed p f) (inv : Static.Inv p f c s) {dst : Option Nat} {i : Nat} {args : List Arg}
    {ghosts : List Spec} {site : Nat} {span : Span} (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (⟨.Call dst (.Fn i) args ghosts,site,span⟩,next)) : False := by
  have sample := Static.advance (b := ⟨c.ticks+1,0⟩) ty inv (room (Nat.le_refl _))
  have eq : effectAt machine engine p f s c.live.stack = .error .invalid := by simp only [effectAt,top,found]; rfl
  rw [eq] at sample
  exact sample.1 rfl

def partly (ty : Static.Closed p f) (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut) (Q : Store → Value → Prop) (b : Budget) : Logic p f Q where
  tot := false
  may _ := True
  low _ := True
  G n c s := Static.Inv p f c s → Clean Q (drive machine engine p f b n c s)
  print := fun top found _ _ inv => (noCall ty inv top found).elim
  input := fun top found _ _ inv => (noCall ty inv top found).elim
  call := fun top found _ _ _ _ inv => (noCall ty inv top found).elim
  move := by
    intro n c s _ sane next done inv
    cases n with
    | zero => rfl
    | succ n =>
      rw [drive]
      dsimp only
      cases room : spent machine b c with
      | true => rfl
      | false =>
        have safe := Static.advance ty inv room
        cases eq : effect p f s c.live.stack with
        | error e =>
          change effect p f s c.live.stack = _ at eq; rw [← alike plain] at eq
          rw [eq] at safe; exact (sane e (alike plain ▸ eq) safe).elim
        | ok d =>
          change effect p f s c.live.stack = _ at eq; rw [← alike plain] at eq
          rw [eq] at safe
          obtain ⟨shape,rest⟩ := safe
          have shape : engine.shape p f d.data = true := shape
          simp only [eq,Bool.false_eq_true,if_false,shape,if_true]
          rcases rest with ⟨go,none,inv⟩ | ⟨stop,v,some,ends⟩
          · obtain ⟨k',⟨c',stack,_,_,all⟩,more⟩ := next d (alike plain ▸ eq) none shape
            obtain ⟨_,state⟩ := all b room
            simp only [go,none]
            have := more n c' (by simp [Next]) stack
            rw [← state] at this
            have := this inv
            revert this
            cases drive machine engine p f b n (step machine p b d.advice c).state d.data <;> exact id
          · have ends : engine.finish p f d.data v = true := ends
            simp only [stop,some,ends,if_true]
            exact done d v (alike plain ▸ eq) some (noKept plain)

/-- From this store every run with enough steps and fuel returns. -/
def Halts (p : Program) (f : Func) (Q : Store → Value → Prop) (c : Config Window) (s : Store) : Prop :=
  ∃ m, ∀ b : Budget, c.ticks + m ≤ b.steps → ∀ n, rank b c < n →
    ∃ out, drive machine engine p f b n c s = .success out ∧ Q out.memory out.value

def wholly (ty : Static.Closed p f) (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut) (Q : Store → Value → Prop) : Logic p f Q where
  tot := true
  may _ := True
  low _ := True
  G _ c s := Static.Inv p f c s → Halts p f Q c s
  print := fun top found _ _ inv => (noCall ty inv top found).elim
  input := fun top found _ _ inv => (noCall ty inv top found).elim
  call := fun top found _ _ _ _ inv => (noCall ty inv top found).elim
  move := by
    intro n c s _ sane next done inv
    have sample := Static.advance (b := ⟨c.ticks+1,0⟩) ty inv (room (Nat.le_refl _))
    cases eq : effect p f s c.live.stack with
    | error e =>
      change effect p f s c.live.stack = _ at eq; rw [← alike plain] at eq
      rw [eq] at sample; exact (sane e (alike plain ▸ eq) sample).elim
    | ok d =>
      change effect p f s c.live.stack = _ at eq; rw [← alike plain] at eq
      rw [eq] at sample
      obtain ⟨shape,rest⟩ := sample
      have shape : engine.shape p f d.data = true := shape
      have same : ∀ {n : Nat} {b : Budget}, c.ticks + 1 ≤ b.steps → drive machine engine p f b (n+1) c s =
          match (step machine p b d.advice c).status,d.result with
          | .running,none => (drive machine engine p f b n (step machine p b d.advice c).state d.data).before d
          | .returned,some v => if engine.finish p f d.data v
            then .success ⟨(step machine p b d.advice c).state,d.data,v,[d.advice],[d.data]⟩
            else .rejected engine.invalid (Full.place machine c.live.stack) (c.ticks+1)
          | _,_ => .rejected engine.stuck (Full.place machine c.live.stack) (c.ticks+1) := by
        intro n b enough
        have eq : effectAt machine engine p f s c.live.stack = .ok d := alike plain ▸ eq
        rw [drive]
        simp only [room enough,eq,shape,if_true,Bool.false_eq_true,if_false]
        cases (step machine p b d.advice c).status <;> cases d.result <;> rfl
      rcases rest with ⟨go,none,later⟩ | ⟨_,v,some,ends⟩
      · obtain ⟨k',⟨c',stack,_,tick,all⟩,more⟩ := next d (alike plain ▸ eq) none shape
        have at' := all ⟨c.ticks+1,0⟩ (room (Nat.le_refl _))
        rw [at'.2] at later
        obtain ⟨m,halts⟩ := more n c' (by simp [Next]) stack later
        refine ⟨m+1,fun b enough n more => ?_⟩
        obtain ⟨run,state⟩ := all b (room (by omega))
        have smaller := decreases machine p b d.advice c (by rw [run]; rfl)
        rw [state] at smaller
        cases n with
        | zero => omega
        | succ n =>
          obtain ⟨out,ok,post⟩ := halts b (by omega) n (by omega)
          rw [same (by omega)]
          simp only [run,none,state,ok]
          exact ⟨_,rfl,post⟩
      · refine ⟨1,fun b enough n more => ?_⟩
        have safe := Static.advance ty inv (room enough)
        have eq' : effectAt machine engine p f s c.live.stack = .ok d := eq
        rw [eq'] at safe
        have ends : engine.finish p f d.data v = true := ends
        cases n with
        | zero => omega
        | succ n =>
          rw [same enough]
          rcases safe.2 with ⟨_,none,_⟩ | ⟨stop,_⟩
          · rw [some] at none; contradiction
          · simp only [stop,some,ends,if_true]
            exact ⟨_,rfl,done d v (alike plain ▸ eq) some (noKept plain)⟩

/-! The control step of each instruction. -/

/-- The continuation after an instruction, before which `k` was the rest. -/
def after (next : Window) (k : Spine Window) : Raw.Op → Spine Window → Prop
  | .next,k' => k' = .block next::k
  | .enter code,k' => k' = .block (machine.start code)::.block next::k
  | .loop l,k' => k' = .loop l .top true::.block next::k
  | .jump d leave,k' => unwind leave d (.block next::k) = .ok k'
  | _,_ => False

theorem moves (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next)) (alone : adv.moreTasks = false)
    (go : after next k (plan p adv x) k') : Moves p c adv k' := by
  have base : ∀ b, spent machine b c = false → c.ticks < b.steps := by
    intro b room
    simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
    omega
  refine ⟨{c with live := {c.live with stack := k', waited := false}, ticks := c.ticks+1},rfl,rfl,Nat.le_refl _,?_⟩
  intro b room
  rw [Static.fetched' top found (base b room) alone]
  cases eq : plan p adv x <;> rw [eq] at go <;> try exact go.elim
  case jump => simp only [after] at go; simp only [act,go,moving,Config.set]; trivial
  all_goals cases go; exact ⟨rfl,rfl⟩

theorem ends (top : c.live.stack = .block w::k) (found : machine.fetch w = none) : Moves p c adv k := by
  refine ⟨{c with live := {c.live with stack := k}},rfl,rfl,by simp,fun b _ => ?_⟩
  simp only [step,top,dispatch,found,fetch,moving,Config.set]
  trivial

variable {l : Loop} {first : Bool}

theorem opens (top : c.live.stack = .loop l .top first::k) :
    Moves p c adv (.block (machine.start l.head)::.loop l .head false::k) := by
  refine ⟨{c with live := {c.live with stack := .block (machine.start l.head)::.loop l .head false::k}, ticks := c.ticks+1},
    rfl,rfl,Nat.le_refl _,fun b room => ?_⟩
  have left : ¬ c.ticks + 1 > b.steps := by
    simp only [spent,top,decide_eq_false_iff_not] at room
    omega
  simp only [step,top,dispatch,phaseStep,left,if_false,moving,Config.set]
  trivial

theorem tests {q : Bool} (top : c.live.stack = .loop l .head first::k) :
    Moves p c {condition := q} (if q then .block (machine.start l.body)::.loop l .body false::k else k) := by
  refine ⟨{c with live := {c.live with stack := if q then .block (machine.start l.body)::.loop l .body false::k else k}},
    rfl,rfl,by simp,fun b _ => ?_⟩
  cases q <;> simp only [step,top,dispatch,phaseStep,Bool.false_eq_true,if_false,if_true,moving,Config.set] <;> trivial

theorem closes (top : c.live.stack = .loop l .body first::k) : Moves p c adv (.loop l .top false::k) := by
  refine ⟨{c with live := {c.live with stack := .loop l .top false::k}},rfl,rfl,by simp,fun b _ => ?_⟩
  simp only [step,top,dispatch,phaseStep,moving,Config.set]
  trivial

#print axioms partly
#print axioms wholly
#print axioms moves
end Makoto.S1.Raw.Full.Goal
