import HostTypedForkPostSound

/-! A checked postcondition on the concrete caller invocation. The
    clauses are read from the same decoded entry whose execution supplied
    the input bindings, returned store, and result. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def verifyPost (bs : List UInt8) (b : Raw.Budget) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (sizes : Sizes) : Option (Schema.Program × Nat × JoinResults) := do
  let (p,fid,pair) ← verify bs b args input sizes
  let f ← p.fns[fid]?
  guard (Post.clauses p f args pair.parent.memory.live.store pair.parent.value)
  return (p,fid,pair)

theorem promised [Goal.Meaning] {bs : List UInt8} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes}
    {p : Schema.Program} {fid : Nat} {result : JoinResults}
    (ok : verifyPost bs b args input sizes = some (p,fid,result)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    (∀ seed, Both p fid b seed result.parent result.worker) ∧
    ∃ f, p.fns[fid]? = some f ∧ Ensures p fid f args b result.parent input ∧
      f.ensures ≠ [] ∧ Goal.Promises p f args result.parent.memory.live.store result.parent.value := by
  simp only [verifyPost,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,ran,f,atFn,_,clauses,rfl,rfl,rfl⟩ := ok
  obtain ⟨identity,entry,both,g,here,done⟩ := ensured ran
  cases Option.some.inj (atFn.symm.trans here)
  exact ⟨identity,entry,both,f,atFn,done,Post.promised clauses⟩

#print axioms promised
end Makoto.S1.Cooperative.Network.Typed.Fork
