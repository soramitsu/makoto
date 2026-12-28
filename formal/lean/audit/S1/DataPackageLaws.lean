import DataPackage
import DataLawRoutes

/-! Checking a table against the package's own specification definitions.
    The original receipt row accounts for each production question. Call
    laws are additional obligations with their own checked derivations. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Defined
open Schema
set_option autoImplicit false

structure Derivation where
  check : Program → Obligation → Bool
  sound : ∀ [m : Meaning] {p : Program} {g : Obligation}, Follows p m → check p g = true → g.Valid p

def derivations : Derivation := ⟨Laws.accepts,fun eqs ok => Laws.valid eqs ok⟩

variable {α : Type} (r : Replay α) (d : Derivation)

def function (p : Program) (f : Func) (as : List α) : Bool :=
  if f.body.isSome then
    match goals p f with
    | some gs =>
      let (laws,regular) := gs.partition fun g => g.cls == .lemmaLaw
      laws.all (d.check p) && row r as regular
    | none => false
  else as.isEmpty

def table (p : Program) (rows : List (List α)) : Bool :=
  decide (rows.length = p.fns.length) && p.fns.zipIdx.all fun (f,i) =>
    (rows[i]?).any (function r d p f)

/-- The level assignment is untrusted. Every specification body and each
    call edge is checked before using the interpretation it determines. -/
def verifyAt (level : Nat → Nat) (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (Laws.modeled p level && Calls.accepts handed p && layered p && table r d p rows)
  return p

variable {p : Program} {r d} {f : Func} {as : List α} {rows : List (List α)}
  {bytes : List UInt8} {level : Nat → Nat} {fuel : Nat}

theorem generated [m : Meaning] (eqs : Follows p m) (body : f.body.isSome = true)
    (ok : function r d p f as = true) : ∃ gs, goals p f = some gs ∧ ∀ g ∈ gs, g.Valid p := by
  simp only [function,body,ite_true] at ok
  cases made : goals p f with
  | none => simp [made] at ok
  | some gs =>
    simp only [made,List.partition_eq_filter_filter,Bool.and_eq_true] at ok
    refine ⟨gs,rfl,fun g mem => ?_⟩
    by_cases yes : g.cls = .lemmaLaw
    · exact d.sound eqs (List.all_eq_true.mp ok.1 g (List.mem_filter.mpr ⟨mem,by simp [yes]⟩))
    · exact Package.valid ok.2 g (List.mem_filter.mpr ⟨mem,by simp [yes]⟩)

theorem complete [m : Meaning] (eqs : Follows p m) (ok : table r d p rows = true) : Settled p := by
  intro i f index body
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr index
  simp only [table,Bool.and_eq_true] at ok
  have yes := List.all_eq_true.mp ok.2 (f,i) mem
  change (rows[i]?).any (function r d p f) = true at yes
  cases found : rows[i]? with
  | none => simp [found] at yes
  | some as => exact generated eqs body (by simpa [found] using yes : function r d p f as = true)

/-- Includes existence. The conclusion cannot be vacuously true because
    there is no interpretation satisfying the source definitions. -/
theorem correct (ok : verifyAt r d level fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    (∃ m, Follows p m) ∧ ∀ m, Follows p m → @Correct m p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨ground,accepted,levels,verified⟩ := passed
  refine ⟨uniqueAt read,Laws.existsMeaning ground,fun m eqs => ?_⟩
  exact @correctOfSettled m _ accepted levels (@complete _ _ _ _ _ m eqs verified)

#print axioms derivations
#print axioms complete
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Package.Defined
