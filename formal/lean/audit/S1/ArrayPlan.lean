import ArraySyntax
import MixedAdapter

/-! Reconstruct the ordered loans and interleaved copies and moves of the
array caller. Compare them with the ordinary Core adapter on the actual
call, including all formal and temporary IDs and the callee index. -/
namespace Makoto.S1.ArrayCall

def Shape.plan (q : Shape) : Mixed.Plan where
  id := 5
  dst := none
  values := q.args.zipIdx.filterMap fun
    | ((_,.byte i),k) => some (k,.copy i)
    | ((_,.box i),k) => some (k,.move i)
    | _ => none
  loans := q.args.zipIdx.filterMap fun
    | ((_,.elem ex i),k) => some ⟨k,⟨0,[.index i]⟩,ex,false⟩
    | ((_,.slice ex i),k) => some ⟨k,⟨0,[.range i (i+1)]⟩,ex,true⟩
    | _ => none

def isCopy : Operand → Bool
  | .copy _ => true
  | _ => false

def Shape.Wired (q : Shape) :=
  q.plan.dst = none ∧ q.plan.check (fun _ => none) = true ∧
  q.plan.moved 0 = false ∧ Loans.stable q.plan.loans = true

instance (q : Shape) : Decidable q.Wired := by unfold Shape.Wired; infer_instance

theorem Shape.root_unchanged {q : Shape} {s : Frame} (wire : q.Wired) :
    Mixed.caller s q.plan 0 = s 0 := by simp [Mixed.caller,wire.2.2.1]

theorem Shape.prepared {q : Shape} {s : Frame} (wire : q.Wired)
    (vals : ∀ b ∈ q.plan.values, ∃ x t, operand s b.2 = some (x,t))
    (apart : Loans.pairs (Mixed.caller s q.plan) q.plan.loans = true)
    (reads : ∀ l ∈ q.plan.loans, ∃ x, Loans.read (Mixed.caller s q.plan) l = some x) :
    ∃ entry, Mixed.prepare s q.plan = some (Mixed.caller s q.plan,entry) ∧ Mixed.Bound s q.plan entry := by
  have ready : Mixed.Ready s q.plan := ⟨wire.2.1,vals,apart,wire.2.2.2,reads⟩
  exact ready.prepare

def Shape.site (p : Schema.Program) (q : Shape) : Option Schema.Stmt := do
  let fill ← p.fns[6]?
  let body ← fill.body
  let stmt ← body[q.steps.length]?
  guard (stmt.site == q.steps.length)
  return stmt

local instance : DecidableEq Value := fun a b =>
  if eq : a.same b = true then isTrue ((Value.same_iff a b).mp eq)
  else isFalse (fun h => eq ((Value.same_iff a b).mpr h))

deriving instance DecidableEq for Operand, Proj, Place, Loans.Loan, Mixed.Plan

def Shape.connected (p : Schema.Program) (q : Shape) :=
  decide ((Shape.site p q >>= fun stmt => Mixed.atCall p stmt) = some q.plan)

theorem Shape.connected_iff {p : Schema.Program} {q : Shape} :
    Shape.connected p q = true ↔
      ∃ stmt, Shape.site p q = some stmt ∧ Mixed.atCall p stmt = some q.plan := by
  rw [connected,decide_eq_true_eq]
  exact Option.bind_eq_some_iff

end Makoto.S1.ArrayCall
