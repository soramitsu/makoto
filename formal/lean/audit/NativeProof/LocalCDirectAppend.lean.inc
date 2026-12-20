import LocalCDirectAppendHandoff
import LocalCDirectAppendText
import LocalCAppendOutcome
import LocalCReply
import LocalCAppendObserve

/-!
First insertion, starting with the same memory and files as the
constructor. The two programs share the retained generated path.
The observed path includes the lookup instrumentation, the caller's
input and output images, six branch guards and checked public output.
The probes inside the generated functions and the following snapshot
are outside this projection.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles necessary)
open LocalCEnter (Order Checked plain observed)
open LocalCPrepare (Initial Command Valid Answer Run Same count block event clock start)
open LocalCGuardLog (Difference)
open LocalCHash (joinInserts joinEval)
open LocalCLookupIO (seq)

variable {v : Visible} {m z : Memory} {f g : Files} {p : Policy}
  {order : List (Fin 4)} {delta : Difference} {key val : List Byte} {rows r : Nat}

def History (m z : Memory) (key val : List Byte) :=
  ∀ i, i < count key val → Same m z (block i) 40 ∧ Same m z (event i) 32

def continuation (v : Visible) (rev audit : Bool) (n : Nat) :=
  seq (if audit then watched v rev n else execute v rev)
    (seq (LocalCReply.program v audit ⟨1,n+1,false,false⟩) (LocalCCommit.program v))

theorem continued (p : Policy) (rev : Bool) (io : matchesFiles f g)
    (answer : Answer v m key 0 1 1) (args : Arguments v m key val r)
    (initial : Counters v m) (ok : r ≠ 1) :
    Checked v p m f g (continuation v rev false (count key val))
      (continuation v rev true (count key val))
      (fun z => Result v z key val r ∧ Counters v z ∧ History m z key val) := by
  obtain ⟨s,begin,call⟩ := setupRun p args answer
  have frame := setupFrame p args.counts.s begin
  have counters := initial.after frame
  obtain ⟨u,t,run,added⟩ := inserted p rev call ok
  have facts := added.details call
  obtain ⟨w,reset,post,returned⟩ := completed p facts.counts.s facts.lookup facts.request facts.attempt ok
  have sent : Sent v s u t w key val r := ⟨call,added,returned⟩
  obtain ⟨inserted,logged,_,matching,prefixEval,prefixSeen⟩ :=
    observedCall p rev io sent counters.row begin run reset post
  have a := sent.details
  have time := sent.clock counters.row
  have ready : LocalCImages.CanOpen (LocalCPrepare.clockAt w) := by
    rw [time]
    have bound := args.bound
    exact ⟨rfl,by simp,by simp,by change count key val+1 < 2^64; omega⟩
  have reply := LocalCReply.checked p ready (by simp [time]) matching
    a.request a.id args.bound a.flag a.lookup.found
  rw [time] at reply
  obtain ⟨print,r',w',_,left,right,same⟩ := reply
  obtain ⟨z,store,owner,out⟩ := commit p sent
  have keep := finishStable sent owner
  obtain ⟨row,drops⟩ := persistCounters call added.allocation keep
  have history : History m z key val := by
    intro i hi
    have bound := args.bound
    obtain ⟨b,e⟩ := persistHistory call added.allocation keep hi
    refine ⟨Same.trans (u := s) ?_ b,Same.trans (u := s) ?_ e⟩
    all_goals intro j hj; apply frame; simp only [block,event]; omega
  obtain ⟨_,last⟩ := store.exec
  have add := joinInserts inserted (joinInserts print store.added)
  have raw := joinEval prefixEval (joinEval left (last r'))
  have measured := joinEval prefixSeen (joinEval right (last w'))
  exact ⟨LocalCInputText.source,LocalCSearchText.source,add,necessary add measured,
    z,r',w',_,⟨out,⟨row.trans counters.row,drops.trans counters.drops⟩,history⟩,same,raw,measured⟩

def complete (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) :=
  seq (plain v (start v order c) o) (continuation v rev false (count c.key c.val))

def measured (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool)
    (c : Command) (delta : Difference) :=
  seq (observed v (start v order c) o (clock c.key c.val) delta)
    (continuation v rev true (count c.key c.val))

def Established (v : Visible) (p : Policy) (m : Memory) (f g : Files) (order : List (Fin 4))
    (o : Order) (rev : Bool) (c : Command) (delta : Difference) :=
  LocalCAppendText.Source ∧
  Checked v p m f g (complete v order o rev c) (measured v order o rev c delta)
    (fun z => Result v z c.key c.val c.refused ∧ Counters v z)

theorem firstInsert (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,r,key,val⟩) (ok : r ≠ 1) :
    Established v p m f g order o rev ⟨rows,1,r,key,val⟩ delta := by
  obtain ⟨src,lookup,add,_,_,_,_,_,⟨answer,args,counters⟩,files,raw,ran⟩ :=
    handoff p o io fresh different init grant perm good
  obtain ⟨_,_,more,_,z,r',w,_,⟨out,final,_⟩,same,left,right⟩ :=
    continued p rev files answer args counters ok
  have ins := joinInserts add more
  have observedRun := joinEval ran right
  exact ⟨LocalCAppendText.source,src,lookup,ins,necessary ins observedRun,z,r',w,_,
    ⟨out,final⟩,same,joinEval raw left,observedRun⟩

run_cmd do
  checkNativeProofAxioms ``continued
  checkNativeProofAxioms ``firstInsert

end NativeProof.LocalCAppend
