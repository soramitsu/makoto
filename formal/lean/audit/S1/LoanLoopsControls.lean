import LoanLoopsReleases

/-! Statement annotations have no effect on the earlier operational
decoder. A well-typed but constant-on-the-loop rank must now fail. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def lifted (j : Nat) : Schema.Spec :=
  ⟨.Lift ⟨.Local j,.Int .U8,blank⟩,.MathInt,blank⟩

def alter (p : Schema.Program) (change : Schema.Stmt → Schema.Stmt) :=
  Recognize.edit p 9 fun f =>
    {f with body := f.body.map fun code => code.modify 3 change}

def wrongRank (p : Schema.Program) :=
  alter p fun s => match s.kind with
  | .While h c inv _ b flag => {s with kind := .While h c inv [lifted 0] b flag}
  | _ => s

theorem typed_but_wrong : rankRead template (lifted 0) = some (.localVar 0) := by core_refl

theorem previous_passes : Recognize.recognize (wrongRank program) = some first := by
  apply (Recognize.recognize_iff _ _).mpr
  exact ⟨Recognize.first,(Recognize.connected_iff _).mp (by core_refl),by core_refl,by core_refl⟩

theorem now_refused : verify (wrongRank program) = none := by
  have rejected : inspect (wrongRank program) first = none := by core_refl
  simp [verify,previous_passes,rejected]

theorem refuses {p : Schema.Program} {a : Recognize.Shape}
    (prior : Recognize.recognize p = some a)
    (bad : inspect p a = none) : verify p = none := by
  simp [verify,prior,bad]

theorem unmarked (f : Fragment) : verify (witness f) = none := by
  apply refuses (Recognize.all f)
  simp only [inspect,present,replace,bind,Option.bind_some,Recognize.Shape.fuel,
    Canonical.source,probe,collect,form]
  simp

#print axioms typed_but_wrong
#print axioms previous_passes
#print axioms now_refused
#print axioms unmarked
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
