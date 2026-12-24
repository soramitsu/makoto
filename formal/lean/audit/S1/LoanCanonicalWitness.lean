import LoanCanonicalTyped

/-! Every finite fragment has an actual witness to the layout,
decoder and interface hypotheses. The witnesses are operational Core
syntax. Their synthetic statement sites do not identify Ukehi goals. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def extra (i : Nat) : Nat → List Schema.LocalDecl
  | 0 => []
  | n+1 => ⟨.Temp i,.Bool,false,false,⟨0,0,0⟩⟩ :: extra (i+1) n

theorem fresh_slots (n i : Nat) :
    (extra i n).map (·.ty) = List.replicate n Schema.Ty.Bool ∧
      (extra i n).all (fun t => !t.ghost) = true := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨slots,live⟩ := ih (i+1)
    simp [extra,List.replicate_succ,slots,live]

def template : Schema.Func := (program.fns[9]?).get (by core_refl)

def replace (f : Fragment) : Schema.Func :=
  {template with body := some (source f),locals := template.locals.take 7 ++ extra 3 (width f)}

def witness (f : Fragment) : Schema.Program :=
  {program with fns := program.fns.set 9 (replace f)}

theorem present (f : Fragment) : (witness f).fns[9]? = some (replace f) := by
  rfl

theorem layout_ok (f : Fragment) : layout (witness f) 9 = some (extent (width f)) := by
  have base : (template.locals.take 7).map (·.ty) = locals.slots := by core_refl
  have flags : (template.locals.take 7).all (fun t => !t.ghost) = true := by core_refl
  have result : template.ret = .Int .U16 := by core_refl
  obtain ⟨slots,live⟩ := fresh_slots (width f) 3
  simp only [layout,present,bind,Option.bind_some,replace,List.all_append,flags,live,
    List.map_append,base,slots,result]
  rfl

theorem services_ok (f : Fragment) : Interface (witness f) := by
  exact ⟨rfl,rfl⟩

theorem parsed (f : Fragment) :
    decode (witness f) 9 (depth f+8) = some (counter f) := by
  simp only [decode,present,bind,Option.bind_some,replace]
  exact decoded f _ (Nat.le_refl _)

theorem realizable (f : Fragment) {n : Nat} (fit : n ≤ 255) (r : Steps.Input)
    (o : Nat → Choice) :
    Good (witness f) 9 (depth f+8) (argument n r.value) (contract n r.write.value) o :=
  arbitrary_body (services_ok f)
    (valid (layout_ok f) (Nat.le_refl _) (parsed f)
      (previous Sequence.Certificates.NestedReceipt.arithmetic) fit r) rfl o

theorem earlier : decode program 9 13 = some (counter .innerLoop) := Nested.parsed

#print axioms layout_ok
#print axioms services_ok
#print axioms parsed
#print axioms realizable
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
