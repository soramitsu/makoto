import DataErasedAlternative

/-! Generate a stricter proof script. Every assumption in a proof
    tree becomes an assertion at the original site, including proof
    trees inside conditionals, switches, and loops. The additional
    goal uses only the facts available before that statement. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Demand
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

mutual
def strengthen : GhostKind → GhostKind
  | .Assume a => .Assert a .Auto
  | .If c yes no => .If c (steps yes) (steps no)
  | .AssertBy a inside => .AssertBy a (steps inside)
  | .AssertForall bs g a inside => .AssertForall bs g a (steps inside)
  | .Match subject choices => .Match subject (arms choices)
  | k => k
def steps : List GhostStmt → List GhostStmt
  | [] => []
  | ⟨k,j,s⟩::rest => ⟨strengthen k,j,s⟩::steps rest
def arms : List GhostArm → List GhostArm
  | [] => []
  | ⟨pat,inside⟩::rest => ⟨pat,steps inside⟩::arms rest
end

mutual
def checkAt : Stmt → Stmt
  | ⟨.If c left right,j,s⟩ => ⟨.If c (checkAll left) (checkAll right),j,s⟩
  | ⟨.While h c inv dec b flag,j,s⟩ =>
    ⟨.While (checkAll h) c inv dec (checkAll b) flag,j,s⟩
  | ⟨.Switch o as,j,s⟩ => ⟨.Switch o (checkCases as),j,s⟩
  | ⟨.Ghost k,j,s⟩ => ⟨.Ghost (strengthen k),j,s⟩
  | x => x
def checkAll : List Stmt → List Stmt
  | [] => []
  | x::xs => checkAt x :: checkAll xs
def checkCases : List SwitchArm → List SwitchArm
  | [] => []
  | ⟨pat,body⟩::as => ⟨pat,checkAll body⟩ :: checkCases as
end

def body (f : Func) : Func := {f with body := f.body.map (·.map checkAt)}

def program (p : Program) : Program := {p with fns := p.fns.map body}

mutual
theorem slot (x : Stmt) : slotOf (checkAt x) = slotOf x := by
  obtain ⟨kind,j,s⟩ := x
  cases kind <;> first | rfl | skip
  case If c left right =>
    simp only [checkAt,slotOf,allSlots left,allSlots right]
  case While h c inv dec b flag => simp only [checkAt,slotOf,allSlots h,allSlots b]
  case Switch o as => simp only [checkAt,slotOf,allCases as]
  case Ghost k => cases k <;> simp only [checkAt,strengthen] <;> rfl

theorem allSlots (xs : List Stmt) : slotsOf (checkAll xs) = slotsOf xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [checkAll,slotsOf,slot x,allSlots xs]
theorem allCases (as : List SwitchArm) : slotArms (checkCases as) = slotArms as := by
  cases as with
  | nil => rfl
  | cons a as =>
    obtain ⟨pat,body⟩ := a
    simp only [checkCases,slotArms,allSlots body,allCases as]
end

theorem project (p : Program) : table (program p) = table p := by
  have eq : layout ∘ body = layout := by
    funext f
    simp [Function.comp_def,layout,body,List.map_map,Option.map_map,slot]
  simp only [table,program,List.map_map,eq]

def inspectAt (bs : List UInt8) (level : Nat → Nat) (fuel : Nat) :
    Option (Program × Rows) := do
  let p ← Erased.read bs
  guard (wide p = wide (table p))
  return (p,← inspect (Calls.sureWith true) (program p) level fuel)

def verify (bs : List UInt8) (level : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let (p,rows) ← inspectAt bs level fuel
  guard (Universal.complete rows)
  return (p,rows)

variable [Meaning] {p : Program} {bs : List UInt8} {level : Nat → Nat} {fuel : Nat} {rows : Rows}

theorem checked (ok : inspectAt bs level fuel = some (p,rows)) (valid : All p rows) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [inspectAt,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,same,_,made,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,alternative (Calls.sureWithLend true) made (project _) same valid⟩

theorem verified (ok : verify bs level fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,valid,rfl,rfl⟩ := ok
  exact checked made (Universal.allRows valid)

#print axioms slot
#print axioms allSlots
#print axioms allCases
#print axioms project
#print axioms checked
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Demand
