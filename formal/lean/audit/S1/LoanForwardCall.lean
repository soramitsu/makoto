import LoanForwardSegment

/-! A sole, whole-root reference permits static discharge of the argument
and restoration checks. A callee can write the root before returning. -/
namespace Makoto.S1.Loans.Nested.Borrow.Forward
open Sequence Lengths
set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev Scripts := Nat → Script

def post (d : Env) (scripts : Scripts) : Summary.Spec := fun i f s t =>
  Valid d.types f.slots t ∧ Returns f.formals s t ∧ t 0 = effect (scripts i) (s 0)

def root : Loan := ⟨0,⟨0,[]⟩,true,false⟩
def plan (id : Nat) : Mixed.Plan := ⟨id,none,[],[root],[]⟩

def childId : Mixed.Plan → Option Nat
  | ⟨id,none,[],[⟨0,⟨0,[]⟩,true,false⟩],[]⟩ => some id
  | _ => none

theorem parsedPlan {p : Mixed.Plan} {id : Nat} (ok : childId p = some id) :
    p = plan id := by
  unfold childId at ok
  split at ok <;> cases ok
  rfl

def feasible (d : Env) (i : Nat) (f child : Proc) (id : Nat) (live : Domain) :=
  live 0 && (localTy f.slots 0).isSome && decide (d.rank id < d.rank i) &&
  reference (ctx d.toWorld f child) root &&
  protects f.formals (plan id) && matchesFormals [root] child.formals &&
  decide (child.parameters = [0] ∧ child.positive = [])

variable {s t out : Frame} {i id : Nat} {f child : Proc} {live : Domain}
  {d : Env} {scripts : Scripts}

theorem passed (ok : feasible d i f child id live = true)
    (typed : Valid d.types f.slots s) (domain : occupied s = live) :
    acceptsCall d i f child (plan id) s = true ∧ arguments (plan id) s 0 = s 0 ∧
      ∃ x, s 0 = some x := by
  subst live
  simp only [feasible,occupied,Bool.and_eq_true,Option.isSome_iff_exists,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨x,seen⟩,⟨ty,decl⟩⟩,ranked⟩,ref⟩,safe⟩,forms⟩,params,pos⟩ := ok
  have input : Loans.read s root = some x := by
    have read := readable (typed _ _ _ decl seen)
    simp [Loans.read,readView,view,root,seen,descend,read,guard]
  have actual : arguments (plan id) s 0 = some x := input
  refine ⟨?_,actual.trans seen.symm,_,seen⟩
  simp only [acceptsCall,targets,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true ranked,?target⟩,safe⟩,forms⟩,?params⟩,?enough⟩
  case params => rw [params]; rfl
  case enough => simp [available,params,pos,actual]
  case target =>
    refine ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,?_⟩,rfl⟩,rfl⟩,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨ref,rfl⟩
    · change ((Loans.read s root).isSome && true) = true
      rw [input]
      rfl

theorem resume (ok : acceptsCall d i f child (plan id) s = true)
    (typed : Valid d.types f.slots s) (actual : arguments (plan id) s 0 = s 0)
    (live : ∃ x, s 0 = some x)
    (spec : post d scripts id child (arguments (plan id) s) out)
    (back : Return (plan id) s out t) :
    Valid d.types f.slots t ∧ Returns f.formals s t ∧
      occupied t = occupied s ∧ t 0 = effect (scripts id) (s 0) := by
  obtain ⟨valid,kept,update⟩ := spec
  obtain ⟨_,bindings,protect,forms,_⟩ := prepared typed ok
  have returned := kept.reindex forms
  obtain ⟨_,after,preserved,other⟩ := respond bindings typed protect valid returned
  cases Option.some.inj ((other.orders _ (.refl _)).symm.trans (back.orders _ (.refl _)))
  refine ⟨after,preserved,?_⟩
  obtain ⟨x,seen⟩ := live
  obtain ⟨y,written,_⟩ := returned.shape root List.mem_cons_self x (actual.trans seen)
  change out 0 = some y at written
  have eq : t = setSlot s 0 (some y) := by
    have same := back.completed.actions.restores
    change ((out 0).bind fun v => some (setSlot s 0 (some v))) = some t at same
    rw [written] at same
    exact Option.some.inj same.symm
  rw [eq,← actual,← update]
  constructor
  · funext j
    by_cases zero : j = 0 <;> simp [occupied,setSlot,zero,seen]
  · exact written.symm

end Makoto.S1.Loans.Nested.Borrow.Forward
