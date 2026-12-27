import StatsCounterAssertion

/-! Generate one explicit row for each exclusive counter update and pair
    assertion in a nullary test. No other commands can be skipped. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Counter
open Schema
open StatsRefinement (Layout maximum)
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Row where
  index : Nat
  callSite : Nat
  assertSite : Nat
  received : Int
  sent : Int
  high : Int
  low : Int
  deriving DecidableEq

def distinct (g f : Func) : Bool :=
  decide ((g.name.modName,g.name.name) ≠ (f.name.modName,f.name.name))

def update (p : Program) (f : Func) (l : Layout) (i : Nat) (r s : Int)
    (j site check : Nat) (u z : IntTy) (m n : String) (e : Spec) : Option Row := do
  let g ← p.fns[j]?
  guard (distinct g f && declared l i g)
  guard (u = l.word ∧ z = l.word)
  let a ← StatsConstructor.literal l.word m
  let b ← StatsConstructor.literal l.word n
  let x := increased l r a
  let y := min (s+b) x
  guard (assertion l i 1 e = some (x,y))
  return ⟨j,site,check,a,b,x,y⟩

def sweep (p : Program) (f : Func) (l : Layout) (i : Nat) : Int → Int → Block → Option (List Row)
  | _,_,[⟨.Return none,_,_⟩] => some []
  | r,s,⟨.Call none (.Fn j) [.Mut ⟨1,[]⟩,.Value (.Const (.Int m u)),.Value (.Const (.Int n z))] [],site,_⟩ ::
        ⟨.Ghost (.Assert e .Auto),check,_⟩ :: rest => do
    let step ← update p f l i r s j site check u z m n e
    let tail ← sweep p f l i step.high step.low rest
    return step :: tail
  | _,_,_ => none

def generate (p : Program) (f : Func) : Option (List Row) := do
  let h ← Consumer.inspect p f
  guard (StatsConstructor.verdict p h.target = some true)
  guard (f.ret = .Unit ∧ f.requires.isEmpty ∧ f.ensures.isEmpty ∧ f.effects.isEmpty ∧
    f.decreases.isEmpty ∧ f.mayDiverge = false)
  let rows ← sweep p f h.build.layout h.build.refined h.build.first h.build.second h.rest
  guard (!rows.isEmpty)
  return rows

variable [Meaning] {p : Program} {f : Func} {i : Nat} {l : Layout} {r s : Int}
variable {code : Block} {rows : List Row}

/-- Every parsed pair of commands must carry a checked contract and a
    proof of the source assertion at the exact returned object. -/
inductive Trace (p : Program) (f : Func) (l : Layout) (i : Nat) : Int → Int → Block → List Row → Prop where
  | done {r s site sp} : Trace p f l i r s [⟨.Return none,site,sp⟩] []
  | more {r s a b j site check m n sp sq e rest g tail} :
      p.fns[j]? = some g → g ≠ f → declared l i g = true →
      StatsConstructor.literal l.word m = some a → StatsConstructor.literal l.word n = some b →
      (∀ w : View, w.cur 1 = image (updated l r s a b) → (mean p w e).yes) →
      Trace p f l i (increased l r a) (min (s+b) (increased l r a)) rest tail →
      Trace p f l i r s
        (⟨.Call none (.Fn j) (actual l 1 m n) [],site,sp⟩ :: ⟨.Ghost (.Assert e .Auto),check,sq⟩ :: rest)
        (⟨j,site,check,a,b,increased l r a,min (s+b) (increased l r a)⟩ :: tail)

theorem trace (ok : sweep p f l i r s code = some rows) : Trace p f l i r s code rows := by
  induction r,s,code using sweep.induct generalizing rows with
  | case1 =>
    rw [sweep] at ok
    cases ok
    exact .done
  | case2 _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [sweep] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨step,single,tail,next,rfl⟩ := ok
    have later := ih step next
    unfold update at single
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Static.guarded,Bool.and_eq_true] at single
    obtain ⟨g,idx,_,⟨ne,decl⟩,_,⟨rfl,rfl⟩,a,left,b,right,_,claim,rfl⟩ := single
    refine .more idx ?_ decl left right ?_ ?_
    · intro eq; simp [distinct,eq] at ne
    · intro w atSlot
      exact (assertion_iff claim atSlot).mpr ⟨rfl,rfl⟩
    · exact later
  | case3 =>
    rw [sweep] at ok <;> first | contradiction | assumption

/-- In particular all call labels and assertion sites are tied to the
    parsed test body, including any repeated saturation checks. -/
theorem generated (ok : generate p f = some rows) :
    ∃ h, Consumer.inspect p f = some h ∧
      StatsConstructor.AllValid p h.build.questions ∧ f.ensures = [] ∧ rows ≠ [] ∧
      Trace p f h.build.layout h.build.refined h.build.first h.build.second h.rest rows := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,List.isEmpty_iff,Bool.not_eq_true'] at ok
  obtain ⟨h,read,_,verdict,_,⟨_,_,post,_⟩,rows,made,_,nonempty,rfl⟩ := ok
  have ck := Consumer.checked read
  exact ⟨h,read,(StatsConstructor.verdict_iff (by simp [StatsConstructor.goals,ck.read])).mp verdict,
    post,by simpa using nonempty,trace made⟩

end Makoto.S1.Raw.Full.Goal.Package.Counter
