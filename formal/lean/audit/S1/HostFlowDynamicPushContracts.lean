import HostFlowDynamicPushLeaves

/-! Require every clause and check both children even when the first
    alternative is true. Running out of formula depth rejects the tree. -/
namespace Makoto.S1.HostReserve.VC.PushAudit
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def formula (f : Func) (args : List Full.Value) (t : Schema.Ty) (xs : List Full.Value) :
    Nat → Schema.Spec → Option Bool
  | 0,_ => none
  | k+1,s => match s with
    | ⟨.Binary .Or l r,.Bool,_⟩ => do
      let a ← formula f args t xs k l
      let b ← formula f args t xs k r
      return a || b
    | ⟨.Binary .And l r,.Bool,_⟩ => do
      let a ← formula f args t xs k l
      let b ← formula f args t xs k r
      return a && b
    | s => leaf f args t xs s

def postcondition (p : Schema.Program) (f : Func) (args : List Full.Value) (k : Nat)
    (v : Full.Value) : Bool :=
  match f.ret,v with
  | .Vec t,.node (.vec _ _) xs =>
    f.params.all (fun q => decide (q.mode ≠ .RefMut)) && fits p false 64 f.ret v &&
      f.ensures.all (fun c => formula f args t xs k c.prop == some true)
  | _,_ => false

variable [Meaning] {p : Schema.Program} {f : Func} {args xs : List Full.Value}
  {t : Schema.Ty} {s : Schema.Spec} {k : Nat} {v : Full.Value}

theorem formulaTrue (id : Option Nat) (cap : Nat)
    (ok : formula f args t xs k s = some true) :
    (mean p (original args (.node (.vec id cap) xs)) s).yes := by
  induction k generalizing s with
  | zero => contradiction
  | succ n ih =>
    unfold formula at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Bool.or_eq_true] at ok
      obtain ⟨_,left,_,right,yes⟩ := ok
      rw [mean,meanBinary,judgedYes]
      rcases yes with rfl|rfl
      · exact .inl (ih left)
      exact .inr (ih right)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Bool.and_eq_true] at ok
      obtain ⟨_,left,_,right,rfl,rfl⟩ := ok
      rw [mean,meanBinary,judgedYes]
      exact ⟨ih left,ih right⟩
    exact leafTrue id cap ok

theorem source (store : Store) (ok : postcondition p f args k v = true) :
    Promises p f args store v := by
  unfold postcondition at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  unfold Promises Goal.Post
  rw [finalsPlain ok.1.1]
  intro c mem
  exact formulaTrue _ _ (ok.2 c mem)

#print axioms source
end Makoto.S1.HostReserve.VC.PushAudit
