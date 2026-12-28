import HostLedgerSum
import HostFiniteDerived

/-! Groups of claims share the same checked premises. A group can
    prove any member, independently of other claims in the group. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


abbrev word := Schema.Ty.Int .U64
def z (k : Nat) := Term.var (.free k (.Int .Usize))
def w (k : Nat) := Term.var (.free k word)
def b (k : Nat) := Term.var (.free k .Bool)
def a (k : Nat) := Term.var (.free k (.Slice word))
def arr (n k : Nat) := Term.var (.free k (.Array word n))
def get (xs i : Term) := Term.get word xs i
def put (xs i v : Term) := Term.set false xs i v
def add (x y : Term) := Term.bin .add x y
def sub (x y : Term) := Term.bin .sub x y
def top := Term.int 18446744073709551615
def okIndex (xs i : Term) := ((Term.int 0).le i).and (i.lt (.len xs))
def requires (xs i j : Term) := ((i.lt (.len xs)).and (j.lt (.len xs))).and (i.ne j)
def enough (xs i j amount : Term) :=
  (Term.bin .ge (get xs i) amount).and ((add (get xs j) amount).le top)
def unchanged (xs ys i j : Term) : Term :=
  let k := Term.var (.bound 1)
  .all 1 .MathInt ((okIndex ys k).imp (((k.ne i).and (k.ne j)).imp ((get ys k).eq (get xs k))))

structure Group where
  indices : List Nat
  facts : List Term
  claims : List Term

def Group.check (u : Group) (g : Obligation) : Bool :=
  (u.indices.all fun j => g.binders.any fun v => decide
    (v.ty = .Int .Usize ∧ v.name = .free j (.Int .Usize))) &&
  (u.facts.all fun h => decide (h ∈ g.hyps)) && decide (g.claim ∈ u.claims)

variable {p : Schema.Program} {ρ : Valuation} {u : Group} {g : Obligation} [Meaning]

def All (p : Schema.Program) (ρ : Valuation) (xs : List Term) : Prop :=
  ∀ x ∈ xs, x.holds p ρ

theorem cons {x xs} : All p ρ (x::xs) ↔ x.holds p ρ ∧ All p ρ xs := by simp [All]
theorem nil : All p ρ [] ↔ True := by simp [All]
theorem append {xs ys} : All p ρ (xs ++ ys) ↔ All p ρ xs ∧ All p ρ ys := by
  simp [All,or_imp,forall_and]

def Group.Valid (p : Schema.Program) (u : Group) : Prop :=
  ∀ ρ : Valuation, (∀ j ∈ u.indices, ∃ i, ρ (.free j (.Int .Usize)) = .int i) →
  All p ρ u.facts → All p ρ u.claims

theorem Group.sound (ok : u.check g = true) (valid : u.Valid p) : g.Valid p := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨indices,prior⟩,goal⟩ := ok
  intro ρ fit facts
  refine valid ρ ?_ (fun h mem => facts _ (prior h mem)) _ goal
  intro j mem
  obtain ⟨v,inside,ty,name⟩ := indices j mem
  have known := fit v inside
  rw [ty,name] at known
  generalize ρ (.free j (.Int .Usize)) = x at known ⊢
  cases known
  exact ⟨_,rfl⟩

omit [Meaning] in
theorem testTrue {P : Prop} : judged P = .bool true ↔ P := judgedYes

omit [Meaning] in
theorem testFalse {P : Prop} : judged P = .bool false ↔ ¬P := by simp [judged,Image.bool]

omit [Meaning] in
theorem sameInt {x y : Int} : Image.int x = .int y ↔ x = y := by simp [Image.int]

omit [Meaning] in
theorem sameSize {v : Image} {xs : List Image} {i : Int} :
    (replace xs i v).length = xs.length := by unfold replace; split <;> simp

omit [Meaning] in
theorem readWrite {xs : List Image} {i j : Int} (x d : Image)
    (lo : 0 ≤ i) (hi : i < xs.length) (other : 0 ≤ j) :
    nth d (replace xs i x) j = if j = i then x else nth d xs j := by
  simp only [nth,replace,lo,other,if_true,List.getElem?_set]
  by_cases h : j = i
  · subst j
    simp [show i.toNat < xs.length by omega]
  · rw [if_neg (show i.toNat ≠ j.toNat by omega),if_neg h]

#print axioms Group.sound
end Makoto.S1.HostReserve.VC.Package.Ledger
