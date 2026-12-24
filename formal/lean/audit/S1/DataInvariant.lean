import DataBridge

/-! A local invariant rule. This rule quantifies over a symbolic state
    predicate and a postcondition. It does not ask for successful traces. -/
namespace Makoto.S1.Raw.Data.Invariant
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

abbrev PC := Config Window
abbrev Region := PC → Store → Prop
abbrev Post := Value → Store → Prop

def Rule (p : Program) (f : Func) (b : Budget) (I : Region) (Q : Post) :=
  ∀ c s, I c s → ∃ d, effect f s c.live.stack = .ok d ∧ typed p f d.data = true ∧
    let e := step machine p b (answer d) c
    (e.status = .running ∧ d.result = none ∧ I e.state d.data) ∨
    (e.status = .returned ∧ ∃ v, d.result = some v ∧ closed p f d.data v ∧ Q v d.data)

variable {p : Program} {f : Func} {b : Budget} {I : Region} {Q : Post}
variable {c : PC} {s : Store} {n : Nat}

/-- Raw.rank pays for control bookkeeping as well as charged loop iterations.
    Only local validity, exit and invariant obligations remain. -/
theorem total (proof : Rule p f b I Q) (start : I c s) (enough : rank b c < n) :
    ∃ out, drive p f b n c s = .success out ∧ Q out.value out.memory := by
  induction n generalizing c s with
  | zero => omega
  | succ n ih =>
    obtain ⟨d,ok,typed,dispatch⟩ := proof c s start
    dsimp only at dispatch
    rw [drive]
    simp only [ok,typed,if_true]
    rcases dispatch with ⟨running,none,next⟩|⟨done,x,some,closed,post⟩
    · have smaller := decreases machine p b (answer d) c (by rw [running]; rfl)
      obtain ⟨out,result,valid⟩ := ih next (by omega)
      rw [running,none]
      simp only [result,Outcome.before]
      exact ⟨_,rfl,valid⟩
    · rw [done,some]
      simp only [closed,if_true]
      exact ⟨_,rfl,post⟩

theorem contract (proof : Rule p f b I Q) (start : I c s) (distinct : s.inventory.Nodup)
    (enough : rank b c < n) : ∃ out, drive p f b n c s = .success out ∧
    Q out.value out.memory ∧ Correct p f b c s out ∧
    out.memory.retired.Perm s.inventory ∧ out.memory.retired.Nodup := by
  obtain ⟨out,ok,post⟩ := total proof start enough
  have all := correct distinct ok
  obtain ⟨_,perm,unique,_⟩ := all.2.2.2.2.2 _ all.2.2.2.2.1
  have ids : out.memory.inventory = out.memory.retired := by
    simp [Store.inventory,all.2.2.2.1.1]
  rw [ids] at perm unique
  exact ⟨out,ok,post,all,perm,unique⟩

theorem forInputs {bytes : List UInt8} {fid : Nat} (read : decode bytes = some p)
    (index : p.fns[fid]? = some f) (begins : beginAt machine p fid = some c)
    (depth : 0 < b.depth) (enough : rank b c < n)
    (P : List Value → Prop) (R : List Value → Post)
    (inv : List Value → Region)
    (initial : ∀ args, P args → ∃ memory, init p f args = some memory ∧ inv args c memory)
    (localRules : ∀ args, P args → Rule p f b (inv args) (R args)) :
    ∀ args, P args → ∃ out, entry bytes fid args b n = .success out ∧
      R args out.value out.memory ∧ (∀ q, Represents bytes q ↔ q = p) ∧
      Ensures p fid args b n out := by
  intro args admissible
  obtain ⟨mem,ready,start⟩ := initial args admissible
  obtain ⟨out,done,post⟩ := total (localRules args admissible) start enough
  have success : entry bytes fid args b n = .success out := by
    simp [entry,read,enter,Nat.ne_of_gt depth,index,begins,ready,done]
  obtain ⟨q,uniqueQ,guarantees⟩ := sound success
  have eq : q = p := (unique read q).mp ((uniqueQ q).mpr rfl)
  subst q
  exact ⟨out,success,post,unique read,guarantees⟩

#print axioms total
#print axioms contract
#print axioms forInputs
end Makoto.S1.Raw.Data.Invariant
