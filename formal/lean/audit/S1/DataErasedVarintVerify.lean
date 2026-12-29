import DataErasedVarintEntry

/-! Validate the actual call-side rows, including the three lemma
    applications. Success leaves only the other five bodies to prove.
    No generated caller row is assumed. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192
attribute [local instance] wire

def dependencies := [7,8,23,30,31]
def keep (i : Nat) := i == 47 || dependencies.contains i
def level (i : Nat) := if i == 47 then 2 else if i == 23 || i == 8 then 1 else 0
def project (p : Program) := Table.table (Table.retain p keep)

def caller (rows : Table.Rows) : Bool :=
  rows.all fun item => dependencies.contains item.1 || item.2.all admits

def check (bs : List UInt8) (fuel : Nat) : Option (Program × Func × Block × List Obligation × Table.Rows) := do
  let (p,f,gs) ← Erased.generate bs 47 fuel
  let code ← f.body
  guard (definitions p && entry (project p) (Table.layout f) && gs.all admits)
  let rows ← Table.inspect Calls.sure (Table.retain p keep) level fuel
  guard (caller rows)
  return (p,f,code,gs,rows)

def Remaining (p : Program) (rows : Table.Rows) : Prop :=
  ∀ item ∈ rows, item.1 ∈ dependencies → ∀ g ∈ item.2, g.Valid (project p)

variable {bs : List UInt8} {fuel k : Nat} {p : Program} {f : Func} {code : Block}
    {gs : List Obligation} {rows : Table.Rows} {v : UInt64}

theorem callerChecked (ok : check bs fuel = some (p,f,code,gs,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[47]? = some f ∧ f.body = some code ∧
    (∀ i ∈ used, Equation p i) ∧ Erased.goals p f fuel = some gs ∧
    (∀ g ∈ gs, g.Valid p) ∧
    (∀ item ∈ rows, item.1 = 47 → ∀ g ∈ item.2, g.Valid (project p)) := by
  simp only [check,Erased.generate,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,gs⟩,⟨_,read,_,index,_,generated,rfl,rfl,rfl⟩,code,body,_,⟨⟨defs,_⟩,proof⟩,
    rows,_,_,all,rfl,rfl,rfl,rfl,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,index,body,equations defs,generated,fun g mem =>
    valid (List.all_eq_true.mp proof g mem),fun item member eq g mem => ?_⟩
  have h := List.all_eq_true.mp all item member
  rw [eq] at h
  exact valid (List.all_eq_true.mp (show item.2.all admits = true from h) g mem)

theorem allRows (ok : caller rows = true) (others : Remaining p rows) :
    Table.All (project p) rows := by
  intro item mem g inside
  rcases (Bool.or_eq_true ..).mp (List.all_eq_true.mp ok item mem) with body|ours
  · exact others item mem (List.contains_iff_mem.mp body) g inside
  exact valid (List.all_eq_true.mp ours g inside)

theorem fromBytes (ok : check bs fuel = some (p,f,code,gs,rows))
    (others : Remaining p rows) (range : 1 ≤ k ∧ k ≤ 536870911) :
    Table.TrueEntry bs p f code 47 (arguments k v) := by
  have unique := (callerChecked ok).1
  simp only [check,Erased.generate,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,gs⟩,⟨_,read,_,index,_,_,rfl,rfl,rfl⟩,code,body,_,⟨⟨_,decl⟩,_⟩,
    rows,checked,_,all,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨good,pre⟩ := prepared (v := v) decl range
  simp only [entry,Bool.and_eq_true,decide_eq_true_eq] at decl
  obtain ⟨⟨⟨⟨⟨_,ret,finite,_⟩,_⟩,_⟩,yes⟩,allYes⟩ := decl
  obtain ⟨d,t,ready⟩ := Table.totalTable Calls.sureLend checked (allRows all others)
    (Table.selected index (by decide)) body finite good pre Calls.noInput
  refine ⟨unique,index,body,d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,run,post⟩ := ready b depth steps n rank'
  have done := Calls.Extend.enter (Table.retained p keep) run
  have sound := Calls.ensured done
  obtain ⟨result,promise⟩ := Table.transfer index ret yes allYes post sound
  exact ⟨out,by rw [Calls.entryRead read];exact done,result,promise,sound⟩

#print axioms callerChecked
#print axioms allRows
#print axioms fromBytes
end Makoto.S1.Raw.Full.Goal.Erased.Varint
