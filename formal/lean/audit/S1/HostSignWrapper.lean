import HostSignRows
import HostBorrowFlow

/-! A wrapper can refer to both the original arguments and the final
    value of a mutable slice. When its clauses use only the operations
    checked here, their interpretation is independent of host symbols. -/
namespace Makoto.S1.HostLive.StaticFlow.SignRows
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {args : List Full.Value}
  {h : Wrapper.Head} {qs : List Obligation} {s : Store} {v : Full.Value}
  {M N : Meaning}

def direct : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩ | ⟨.Bool _,_,_⟩ => true
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ => direct a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ => direct a && direct b
  | _ => false

def directContract (f : Func) : Bool :=
  f.requires.all (fun c => direct c.prop) && f.ensures.all (fun c => direct c.prop)

theorem independent (e : Spec) (z : Goal.View) (ok : direct e = true) :
    @Goal.mean M p z e = @Goal.mean N p z e := by
  induction e using direct.induct generalizing z <;> simp only [direct,Bool.and_eq_true] at ok
  all_goals first
    | contradiction
    | rfl
    | rename_i ih; simp only [Goal.mean,ih _ ok]
    | rename_i ih₁ ih₂; simp only [Goal.mean,ih₁ _ ok.1,ih₂ _ ok.2]

theorem requires (plain : directContract f = true)
    (pre : @Goal.Requires M p f args) : @Goal.Requires N p f args := by
  refine ⟨pre.1,?_⟩
  intro c mem
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 c mem
  rw [independent (M := N) (N := M) c.prop _ ok]
  exact pre.2 c mem

theorem post (plain : directContract f = true)
    (result : @Goal.Promises M p f args s v) : @Goal.Promises N p f args s v := by
  intro c mem
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).2 c mem
  rw [independent (M := N) (N := M) c.prop _ ok]
  exact result c mem

theorem wrapper (selected : selection p [6,7] = true) (leaf : Leaf p f h qs)
    (good : Static.Admissible p f args) (base : Meaning) (obs : Machine.Obs)
    (pre : @Goal.Requires (HostQuestions.Fixed.extend p obs base) p f args)
    (input : Calls.Oracle) (w : Effects.World) (b : Raw.Budget) (positive : 0 < b.depth)
    (limit : Bool) (n : Nat) (time : limit = false → 2 ≤ b.steps ∧ 24 ≤ n) :
    Machine.VC.satisfies p 7 args input obs w b n limit
      (@Wrapper.source (HostQuestions.Fixed.extend p obs base) args) := by
  letI := HostQuestions.Fixed.extend p obs base
  obtain ⟨_,tag,scan⟩ := Wrapper.parts leaf.recognized
  have ready : Machine.VC.satisfies p 7 args input obs w b n limit
      (Wrapper.contract h args obs w) := by
    apply functionIff.mp
    apply condition selected (by simp) leaf.fn leaf.body good positive
      (Wrapper.checks selected leaf.fn tag)
    intro total
    exact ⟨⟨1,larger (Nat.zero_le _) scan⟩,time total⟩
  apply Wrapper.consequence leaf.fn ready
  rintro c m u v ⟨ticks,t,⟨s,a,initial,prepared,dst,_,result,safe,_⟩,rfl⟩
  exact ⟨ticks,Wrapper.walked leaf.walk leaf.body leaf.valid
    (fun _ => HostQuestions.Fixed.extendAgrees p obs base)
    good pre initial prepared result safe.store dst⟩

theorem uniformWrapper [m : Meaning] (selected : selection p [6,7] = true)
    (leaf : Leaf p f h qs) (plain : directContract f = true)
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args) :
    ∀ input obs w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (n : Nat),
      (limit = false → 2 ≤ b.steps ∧ 24 ≤ n) →
      Machine.VC.satisfies p 7 args input obs w b n limit (Sequence.promises args) := by
  intro input obs w b positive limit n time
  have done := wrapper selected leaf good m obs (requires plain pre) input w b positive limit n time
  apply Wrapper.consequence leaf.fn done
  exact fun _ _ _ _ result => post plain result.2

end Makoto.S1.HostLive.StaticFlow.SignRows
