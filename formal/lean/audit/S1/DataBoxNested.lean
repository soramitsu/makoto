import DataBoxOracleOwners

/-! The single-frame checker with an extra atomic operation at any
    depth. Reuse Static's transfer, meet, exit, settle and return checks.
    The recursive positions from DataStaticCheck and DataStaticFlow visit
    the extended block checker in both arms, in every switch case and at
    each iteration of loop analysis. -/
namespace Makoto.S1.Raw.Full.BoxOracle.Nested
open Schema
open Static hiding stmt action block arm arms Flows Again reenter inside dest unwound looped splitBlock Inv Ends continues statement advance
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (p : Program) (f : Func)

def call (k : StmtKind) (st : St) : Option Out := do
  let (l,i,o) ← select k
  let u ← check p f st l i o
  return ⟨some u,[]⟩

mutual
def stmt : Stmt → St → Option Out
  | ⟨k,_,_⟩,st => action k st
def action : StmtKind → St → Option Out
  | .If c yes no,st => do
    let (t,u) ← operand p f st c
    guard (t = .Bool)
    let a ← block yes u
    let b ← block no u
    return ⟨meet (a.next.toList ++ b.next.toList),a.exits ++ b.exits⟩
  | .Switch o as,st => do
    let (t,u) ← operand p f st o
    guard (exhaustive p t (as.map (·.pattern)))
    let moved := match o with | .Move _ => true | _ => false
    let all ← arms as moved t u
    return ⟨meet (all.filterMap (·.next)),all.flatMap (·.exits)⟩
  | .While head cond _ _ body _,st => do
    let r ← settle (round p f (block head) cond (block body)) (patience f) st
    return ⟨meet r.leave,r.outs⟩
  | k@(.Call ..),st => call p f k st
  | k,st => Static.action p f k st
def block : List Stmt → St → Option Out
  | [],st => some ⟨some st,[]⟩
  | x::xs,st => do
    let a ← stmt x st
    match a.next with
    | none => guard xs.isEmpty; return a
    | some u =>
      let b ← block xs u
      return ⟨b.next,a.exits ++ b.exits⟩
def arms : List SwitchArm → Bool → Ty → St → Option (List Out)
  | [],_,_,_ => some []
  | x::xs,moved,t,st => do
    let a ← arm x moved t st
    let r ← arms xs moved t st
    return a::r
def arm : SwitchArm → Bool → Ty → St → Option Out
  | ⟨pat,body⟩,moved,t,st => do
    let u ← arrive p f moved t st pat
    block body u
end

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

def Inv (p : Program) (f : Func) (c : Config Window) (s : Store) : Prop :=
  c.saved = [] ∧ ∃ st, Models p f st s ∧ (dest p f c.live.stack).next st

variable {b : Budget} {c : Config Window} {d : Full.Change}

def Ends (p : Program) (f : Func) (b : Budget) (c : Config Window) (d : Full.Change) : Prop :=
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


end Makoto.S1.Raw.Full.BoxOracle.Nested
