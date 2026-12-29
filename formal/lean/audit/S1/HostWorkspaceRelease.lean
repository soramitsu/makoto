import HostDeclarationRecipes
import HostWorkspace
import HostWorkspaceExamples

/-! All workspace body, specification and example questions for every
    interpretation of the recognized definitions, with an explicit model. -/
namespace Makoto.S1.HostReserve.VC.Package.Workspace
open Schema Raw Full Raw.Full.Goal WorkspaceRows WorkspaceModel ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 2500000

private abbrev Evidence := DeclarationRows.Recipe WorkspaceModel.recognized
private def sum8 (x y : Term) : Term := .bin .mod (.bin .add x y) (.int 256)
private def octet (x : Term) : Term :=
  .bin .and (.bin .le (.int 0) x) (.bin .le x (.int 255))
private def bound (x : Term) : Term :=
  .bin .and (.bin .le (.int 0) x) (.bin .lt x (.len (v 0 byteSlice)))
private def pre : Term := .bin .and (bound (v 1 mint)) (.bin .lt (v 1 mint) (.int 8))
private def inc : Term := sum8 (v 1 mint) (.int 1)
private def prev : Term := .bin .sub (v 1 mint) (.int 1)
private def fresh : Term := .set false (v 0 byteSlice) (v 1 mint) inc
private def call (j : Nat) (x y : Term) : Term := .app j (.cons x (.cons y .nil))
private def answer : Term :=
  .ite (.bin .eq (v 1 mint) (.int 0))
    (sum8 (.get u8 (v 0 byteSlice) (.int 0)) (.int 1))
    (call 0 (call 0 (.get u8 (v 0 byteSlice) (v 1 mint)) (call 1 fresh prev)) inc)

private theorem replaced (xs : List Image) (i : Int) (x : Image) :
    (replace xs i x).length = xs.length := by
  unfold replace
  split <;> simp

attribute [local simp] v numeric pre bound inc prev fresh sum8 octet call replaced

def recipes : List Evidence := [
  ⟨false,[],octet (sum8 (v 0 u8) (v 1 u8)),by
    intro _ p ρ _ _ _ _
    simp
    omega⟩,
  ⟨false,[pre],bound (.int 0),by
    intro _ p ρ _ _ _ h
    simp at *
    omega⟩,
  ⟨false,[pre],bound (v 1 mint),by
    intro _ p ρ _ _ _ h
    simp at *
    omega⟩,
  ⟨false,[pre],octet (v 1 mint),by
    intro _ p ρ _ _ _ h
    simp at *
    omega⟩,
  ⟨true,[pre,.not (.bin .eq (v 1 mint) (.int 0))],
    .bin .and (.bin .and (.bin .le (.int 0) prev) (.bin .lt prev (.len fresh)))
      (.bin .lt prev (.int 8)),by
    intro _ p ρ _ _ index h
    obtain ⟨i,eq⟩ := index rfl
    have ne : i ≠ 0 := by
      intro z
      apply (givenCons.mp (givenCons.mp h).2).1
      change ρ (.free 1 .MathInt) = Image.int 0
      rw [eq,z]
    simp [eq,mint] at *
    omega⟩,
  ⟨false,[pre],.bin .and (.bin .le (.int 0) (v 1 mint)) (.bin .lt prev (v 1 mint)),by
    intro _ p ρ _ _ _ h
    simp at *
    omega⟩,
  ⟨false,[],octet answer,by
    intro _ p ρ eqs seen _ _
    have laws := Body.equations seen eqs
    simp [answer,Term.valIte,Term.valApp,laws.add,add8]
    split <;> simp <;> omega⟩]

def declarations := DeclarationRows.declarations recipes WorkspaceExamples.declarations
abbrev Declarations [Meaning] := DeclarationRows.Declarations

theorem proved [m : Meaning] {p : Schema.Program} (eqs : Follows p m)
    (ok : declarations p = true) : Declarations p :=
  DeclarationRows.proved eqs (WorkspaceExamples.verified eqs) ok

def complete (bytes : List UInt8) : Option Schema.Program := do
  let p ← WorkspaceRows.verify bytes WorkspaceRows.rows
  guard (declarations p)
  return p

theorem certified {bytes : List UInt8} {p : Schema.Program} (ok : complete bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Declarations m p ∧
      ∀ next, @AllGoals m p next ∧ @Correct m p next := by
  simp only [complete,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,accepted,rfl⟩ := ok
  obtain ⟨unique,model,core⟩ := WorkspaceRows.certified read
  exact ⟨unique,⟨_,model⟩,fun _ eqs => ⟨proved eqs accepted,core _ eqs⟩⟩

#print axioms certified
end Makoto.S1.HostReserve.VC.Package.Workspace
