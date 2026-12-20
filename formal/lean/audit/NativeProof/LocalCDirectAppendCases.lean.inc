import LocalCDirectAppendRefused
import LocalCDirectEnterCases
import LocalCAppendRegistry

/-!
Concrete executions from zero statics and uninitialized automatic
storage. Vary the number of inputs and both by-value argument orders.
The table contains the actual key and value, even when they have the
same bytes and distinct owning allocations.
-/
namespace NativeProof.LocalCAppend.Cases
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Eval)
open LocalCPrepare (Command Valid Initial)
open LocalCEnter.Cases (order unequal)
open LocalCLookup.Example (diff)
open LocalStdioEffects (initial)
open LocalCTest (word)

def pub : Visible := fun j => decide (j < 8256)

theorem initialState : Initial pub LocalCPrepare.startup := by
  have old := LocalCPrepare.initial
  refine ⟨⟨?_,old.s.writable⟩,old.zero,old.drops,old.free⟩
  intro j hj
  simp [pub,show j < 8256 by omega]

theorem free : Spare pub LocalCPrepare.startup := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro j hj
    simp [pub,show 8208+j < 8256 by omega]
  · intro j hj
    simp [LocalCPrepare.startup,show 8192 ≤ 8208+j by omega]

def runs (p : Policy) (rev : Bool) (c : Command) :=
  Established pub p LocalCPrepare.startup initial initial [0,1,2,3] order rev c diff

def attempts : List Command :=
  [⟨1,1,0,[],[]⟩,⟨1,1,2,[],[0]⟩,⟨2,1,2,[255],[]⟩,⟨1,1,0,[0],[0]⟩,
    ⟨35,1,2,[0,255,1,2,3,4,5,6],[0,1,2,3,4,5,6,255]⟩]

theorem granted (p : Policy) (rev : Bool) : ∀ c ∈ attempts, runs p rev c := by
  intro c mem
  simp only [attempts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    apply firstInsert p order rev (fun _ _ => rfl) rfl unequal initialState free (.refl _) <;>
    first | decide | (constructor <;> decide)

theorem denied (p : Policy) (rev : Bool) (key val : List Byte)
    (a : key.length ≤ 8) (b : val.length ≤ 8) :
    rejected pub p LocalCPrepare.startup initial initial [0,1,2,3] order rev
      ⟨1,1,1,key,val⟩ diff :=
  firstRefusal p order rev (fun _ _ => rfl) rfl unequal initialState free (.refl _)
    ⟨Nat.le_refl 1,show 1 ≤ 35 by decide,Nat.le_refl 1,show 1 ≤ 2 by decide,a,b,by intro h;cases h⟩

theorem distinct (p : Policy) (rev : Bool) :
    let c : Command := ⟨1,1,0,[0],[0]⟩
    ∃ t files es, Eval p (measured pub [0,1,2,3] order rev c diff)
      LocalCPrepare.startup initial () t files es ∧
      word pub t 8208 8 = some 8192 ∧ word pub t 8232 8 = some 8200 ∧
      word pub t 280 8 = some 1 ∧ word pub t 288 8 = some 2 ∧
      word pub t 256 8 = some 3 ∧ word pub t 864 8 = some 3 ∧
      word pub t 888 8 = some 3 := by
  let c : Command := ⟨1,1,0,[0],[0]⟩
  have proof := granted p rev c (by simp [attempts,c])
  obtain ⟨t,_,files,es,⟨out,_⟩,_,_,run⟩ := proof.2.complete
  have view : LocalCInput.Write t t 8208 (LocalCDispatch.pair [0] [0]) :=
    ⟨out.entry,fun _ _ => rfl⟩
  have get (a : Nat) (bound : a+8 ≤ 48) :
      word pub t (8208+a) 8 =
        some (LocalCTest.little ((((LocalCDispatch.pair [0] [0]).drop a).take 8))) := by
    have visible : LocalCMove.Public pub (8208+a) 8 := by
      intro j hj
      simp [pub,show 8208+a+j < 8256 by omega]
    have live : LocalCMove.Readable t (8208+a) 8 := by
      intro j hj
      rw [Nat.add_assoc]
      exact view.live (a+j) (by rw [LocalCDispatch.width];omega)
    rw [LocalCAggregate.publicWord visible live,view.field a (by rw [LocalCDispatch.width];omega)]
  exact ⟨t,files,es,run,get 0 (by decide),get 24 (by decide),out.pairIDs.1,out.pairIDs.2,
    out.ownerWords.head,out.inputs.counts.live,out.inputs.counts.tick⟩

run_cmd do
  checkNativeProofAxioms ``initialState
  checkNativeProofAxioms ``free
  checkNativeProofAxioms ``granted
  checkNativeProofAxioms ``denied
  checkNativeProofAxioms ``distinct

end NativeProof.LocalCAppend.Cases
