import HostHeapApartEntry

/-! Count one move per statement and one per block pop. Include the
    maximum cost of the actual branch blocks or direct callee. A cycle
    or an exhausted scan cannot establish a finite bound. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def blocks (p : Schema.Program) : StmtKind → List Block
  | .If _ yes no => [yes,no]
  | .Switch _ arms => arms.map (·.body)
  | .Call _ (.Fn i) _ _ | .WithLock _ _ i _ => (p.fns[i]?.bind (·.body)).toList
  | _ => []

def forward : StmtKind → Bool
  | .While .. | .Break .. | .Continue .. => false
  | _ => true

inductive Rated (p : Schema.Program) : Block → Nat → Prop where
  | stop {n} (pos : 0 < n) : Rated p [] n
  | cons {x : Stmt} {tail : Block} {n k m}
      (ok : forward x.kind = true) (rest : Rated p tail k)
      (inner : ∀ child ∈ blocks p x.kind, Rated p child m)
      (enough : k + m < n) : Rated p (x::tail) n

def cost (p : Schema.Program) : Nat → Block → Option Nat
  | _,[] => some 1
  | 0,_::_ => none
  | d+1,x::xs => do
    guard (forward x.kind)
    let k ← cost p d xs
    let ns ← (blocks p x.kind).mapM (cost p d)
    return k + ns.foldr max 0 + 1

variable {p : Schema.Program} {n k d : Nat} {xs : Block}

theorem Rated.grow (ok : Rated p xs n) (le : n ≤ k) : Rated p xs k := by
  cases ok with
  | stop pos => exact .stop (by omega)
  | cons adv rest inner cap => exact .cons adv rest inner (by omega)

private theorem upper {ns : List Nat} (mem : n ∈ ns) : n ≤ ns.foldr max 0 := by
  induction ns with
  | nil => contradiction
  | cons a ns ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

theorem rated (ok : cost p d xs = some n) : Rated p xs n := by
  induction d generalizing xs n with
  | zero =>
    cases xs <;> cases ok
    exact .stop (by decide)
  | succ d ih =>
    cases xs with
    | nil => cases ok; exact .stop (by decide)
    | cons x tail =>
      simp only [cost,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
        Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,adv,k,rest,ns,sub,rfl⟩ := ok
      refine .cons adv (ih rest) (m := ns.foldr max 0) ?_ (Nat.lt_succ_self _)
      intro code at'
      obtain ⟨q,mem,checked⟩ := Static.mapped sub code at'
      exact (ih checked).grow (upper mem)

def Allowed (p : Schema.Program) (n : Nat) : Raw.Op → Prop
  | .loop .. | .jump .. => False
  | .enter body | .call _ _ _ body => Rated p body n
  | _ => True

private theorem invoke {i : Nat} {lock : Bool}
    (inner : ∀ code ∈ (p.fns[i]?.bind (·.body)).toList, Rated p code n)
    (a : Advice) : Allowed p n (Raw.invoke p a i lock) := by
  unfold Raw.invoke
  split
  · trivial
  cases fn : p.fns[i]? with
  | none => trivial
  | some f =>
    simp only
    cases body : f.body with
    | none => cases a.switches <;> simp [Allowed]
    | some ys => exact inner ys (by simp [fn,body])

theorem planned {x : Stmt} (ok : forward x.kind = true)
    (inner : ∀ code ∈ blocks p x.kind, Rated p code n) (a : Advice) :
    Allowed p n (Raw.plan p a x) := by
  obtain ⟨kind,site,loc⟩ := x
  cases kind <;> try contradiction
  case Call dst who args gs =>
    cases who
    exact invoke inner a
  case WithLock => exact invoke inner a
  case If c yes no =>
    simp only [Raw.plan]
    split
    · trivial
    split
    · exact inner yes (by simp [blocks])
    · exact inner no (by simp [blocks])
  case Switch o arms =>
    simp only [Raw.plan]
    split
    · trivial
    split
    · rename_i arm found
      exact inner arm.body (List.mem_map.mpr ⟨arm,List.mem_of_getElem? found,rfl⟩)
    trivial
  all_goals simp only [Raw.plan,Raw.atom] <;> (repeat' split) <;> trivial

#print axioms Rated.grow
#print axioms rated
#print axioms planned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
