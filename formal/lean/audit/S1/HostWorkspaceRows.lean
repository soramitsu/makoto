import HostArrayRecipe
import HostWorkspaceEq

/-! Replay with the two workspace specification equations. A row that needs
    a carrier fact must name an actual binder in the regenerated obligation.
    All hypotheses and the claim refer to the original terms. -/
namespace Makoto.S1.Raw.Full.Goal.WorkspaceRows
open Schema HostLive WorkspaceModel
set_option autoImplicit false

def IntegerAt (ρ : Valuation) (atIndex : Bool) : Prop :=
  atIndex = true → ∃ n : Int, ρ (.free 1 (.Int .Usize)) = .int n

structure Recipe where
  atIndex : Bool
  hyps : List Term
  claim : Term
  proof : ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Equations → IntegerAt ρ atIndex →
    ArrayRecipe.Given p ρ hyps → claim.holds p ρ

def check (r : Recipe) (g : Obligation) : Bool :=
  (!r.atIndex || g.binders.any fun x => decide (x.id = 1 ∧ x.ty = .Int .Usize)) &&
    decide (r.claim = g.claim) && r.hyps.all fun h => decide (h ∈ g.hyps)

def row : List Recipe → List Obligation → Bool
  | [], [] => true
  | r::rs, g::gs => check r g && row rs gs
  | _, _ => false

def function (p : Schema.Program) (f : Func) (as : List Recipe) : Bool :=
  if f.body.isSome then (goals p f).any (row as) else as.isEmpty

def table (p : Schema.Program) (rows : List (List Recipe)) : Bool :=
  decide (rows.length = p.fns.length) && p.fns.zipIdx.all fun (f,i) =>
    (rows[i]?).any (function p f)

def verify (bs : Cert.Bytes) (rows : List (List Recipe)) : Option Schema.Program := do
  let fuel := bs.length + 1
  let tree ← jsonAt fuel bs
  guard (Windows.CoreBytes.encode fuel tree = some (packQuick bs))
  let p ← Schema.decode tree
  guard (Calls.accepts handed p && layered p && table p rows)
  guard (Machine.VC.NoHostBodies p && HostReserve.Bridge.declarations p && recognized p)
  return p

variable {p : Schema.Program} {g : Obligation} {r : Recipe} {rows : List (List Recipe)}

theorem valid [Meaning] (eqs : Equations) (ok : check r g = true) : g.Valid p := by
  intro ρ fit hs
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨index,same⟩,mem⟩ := ok
  rw [← same]
  apply r.proof p ρ eqs
  · intro needed
    simp only [needed,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at index
    obtain ⟨⟨i,t,z⟩,inside,rfl,rfl⟩ := index
    have has := fit _ inside
    change Fit p false (.Int .Usize) (ρ (.free 1 (.Int .Usize))) at has
    generalize ρ (.free 1 (.Int .Usize)) = d at has ⊢
    cases has
    exact ⟨_,rfl⟩
  · exact fun h hIn => hs h (of_decide_eq_true (List.all_eq_true.mp mem h hIn))

theorem all [Meaning] (eqs : Equations) {rs : List Recipe} {gs : List Obligation}
    (ok : row rs gs = true) : ∀ q ∈ gs, q.Valid p := by
  induction gs generalizing rs with
  | nil => simp
  | cons g gs ih =>
    cases rs with
    | nil => cases ok
    | cons a rs =>
      simp only [row,Bool.and_eq_true] at ok
      intro x inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact valid eqs ok.1
      · exact ih ok.2 x inside

theorem settled [Meaning] (eqs : Equations) (ok : table p rows = true) : Settled p := by
  intro i f index body
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr index
  simp only [table,Bool.and_eq_true] at ok
  have yes := List.all_eq_true.mp ok.2 (f,i) mem
  change (rows[i]?).any (function p f) = true at yes
  cases found : rows[i]? with
  | none => simp [found] at yes
  | some rs =>
    simp only [found,Option.any_some,function,body,ite_true] at yes
    cases made : goals p f with
    | none => simp [made] at yes
    | some gs => exact ⟨gs,rfl,all eqs (by simpa [made] using yes : row rs gs = true)⟩

theorem certified {bs : Cert.Bytes} (ok : verify bs rows = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Follows p model ∧
      ∀ m, Follows p m → ∀ next, @HostReserve.VC.Package.AllGoals m p next ∧
        @HostReserve.VC.Package.Correct m p next := by
  have eq : verify bs rows = do
      let q ← decodeAt (bs.length+1) bs
      guard (Calls.accepts handed q && layered q && table q rows)
      guard (Machine.VC.NoHostBodies q && HostReserve.Bridge.declarations q && recognized q)
      return q := by simp only [verify,decodeAt,packQuickEq,bind_assoc]
  rw [eq] at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨q,read,_,⟨⟨accept,levels⟩,tested⟩,_,⟨⟨hosts,heap⟩,recog⟩,rfl⟩ := ok
  refine ⟨uniqueAt read,WorkspaceModel.follows recog,?_⟩
  intro m eqs next
  letI := m
  have correct := Package.correctOfSettled accept levels (settled (Body.equations recog eqs) tested)
  have goals := Machine.VC.Finite.generated hosts correct
  exact ⟨HostReserve.VC.Package.finite heap goals,
    HostReserve.VC.Package.equivalent.mp (HostReserve.VC.Package.finite heap goals)⟩

end Makoto.S1.Raw.Full.Goal.WorkspaceRows
