import WindowsScheduleJoin
import WindowsScheduleDeterministic

/-! Successful exhaustive checking fixes the delivered value and
    original caller postconditions across both possible execution
    orders. Each task consumes its entire typed answer stream. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}
    {c : Codes Raw.Full.Value} {fuel : Nat}

variable {leaves : List ExitLeaf}

theorem scheduled [Goal.Meaning]
    (ok : verifySchedules bs depth b args input sizes c fuel = some (p,entry,result,leaves)) :
    verifyYield bs depth b args input sizes = some (p,entry,result) ∧
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    (∃ f, p.fns[entry]? = some f ∧ f.ensures ≠ [] ∧
      Goal.Promises p f args result.parent.memory.live.store result.parent.value) ∧
    Explore.Covers p entry b c fuel (tapes result) leaves ∧
    ∀ z ∈ leaves, exactExit result z := by
  simp only [verifySchedules,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq,List.all_eq_true] at ok
  obtain ⟨p,i,r,checked,leaves,tree,_,all,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨rep,root,scan,promise⟩ := yieldContract checked
  obtain ⟨q,j,same,index,_,cover⟩ := Explore.universal tree
  cases (same p).mp ((rep p).mpr rfl)
  cases Option.some.inj (root.symm.trans index)
  exact ⟨checked,rep,root,promise,cover,all⟩

def Completed {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (entry : Nat)
    (b : Raw.Budget) (c : Codes Raw.Full.Value) (fuel : Nat) (r : JoinResults) (seed : Seed) :=
  ∃ ids xs t rest,
    Explore.CheckedRun cur p b c entry seed ids xs t ∧
    Explore.Reads (tapes r) ids xs rest ∧ xs.length ≤ fuel ∧
    (ids = turns r true ∨ ids = turns r false) ∧
    Explore.stream ids xs 1 = parentTape r ∧ Explore.stream ids xs 2 = workerTape r ∧
    Joined r t

theorem bothOrders (cover : Explore.Covers p entry b c fuel (tapes result) leaves)
    (all : ∀ z ∈ leaves, exactExit result z) (seed : Seed) :
    Completed Raw.machine p entry b c fuel result seed ∧
    Completed Raw.source p entry b c fuel result seed := by
  obtain ⟨z,mem,t,xs,v,_,paid,read,reconstruct,eq,_,machine,source⟩ := cover seed
  obtain ⟨done,order,one,two⟩ := exactExit_sound (all z mem)
  have parent := reconstruct 1
  have worker := reconstruct 2
  simp only [one,two,List.append_nil] at parent worker
  have joined : Joined result t := by rw [← eq] at done; exact done
  refine ⟨⟨_,_,_,_,machine,read,paid,order,parent,worker,joined⟩,
    ⟨_,_,_,_,source,read,paid,order,parent,worker,?_⟩⟩
  obtain ⟨stop,log,time,next,empty,root,child⟩ := joined
  exact ⟨stop,log,time,next,empty,by simp [observe,root],by simp [observe,child]⟩

#print axioms scheduled
#print axioms bothOrders
end Makoto.S1.Cooperative.Network.Typed.Fork
