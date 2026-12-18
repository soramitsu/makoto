import LocalValues
import LocalTrace

/-!
Connect the result cell in the caller to the value saved from the
bucket, then to the actual caller descriptor supplied in a strictly
earlier call. Empty results still have a source and an address.
-/
namespace NativeProof.LocalReply
open LocalPorts (Data Samples argument result)
open LocalPlan (Row plan)
open LocalRoute (program)
open LocalTrace (Reached)
open TransferOrigin (Stream)
open ArenaTrace (Groups)
open Arena (State Event Good run empty)

variable {calls : Groups} {ts : Stream} {ls : List Samples} {fs : List PlainTrace.Frame}
  {s : State} {es stop : List Event} {r : Row} {ops : Data} {xs : Samples}
  {f : PlainTrace.Frame} {n v : Nat} {fields : List (List ArenaFields.Sample)}

theorem replaces (checked : LocalTrace.Verified calls fs ts ls) :
    LocalValues.Replaces ts (ls.map argument) := by
  intro i j data a atRow atOp kind
  obtain ⟨_,_,_,samples,_,_,_,_,h,_,seen⟩ := checked i data atRow
  have hit := seen.ports.2.2.2.2.1 a (List.mem_of_getElem? atOp)
  refine ⟨(argument samples).1, (argument samples).2, ?_, (hit.2.1 kind).2⟩
  simp [h]

theorem boundary : ∀ r ∈ plan, ∀ a ∈ program r, a.site = 24 →
    a.tick = r.finish ∧ a.owners r = [r.prior] := by decide +kernel

def Delivered (s : State) (es : List Event) (r : Row) (xs : Samples) (v : Nat) : Prop :=
  ∃ sample ∈ xs, sample.site = 24 ∧ sample.tick = r.finish ∧
    sample.words = [v] ∧ LocalPorts.find xs 24 = some sample ∧
    ∃ mid, run s (es.take r.finish) = some mid ∧ Good mid ∧
      LocalLive.Payload mid r.prior v ∧ PlainTrace.Stack mid sample.addr 24

theorem deliver (mem : r ∈ plan) (seen : Reached s es r f ops xs)
    (reply : result xs = some [v]) : Delivered s es r xs v := by
  obtain ⟨samp, found, cells⟩ := Option.map_eq_some_iff.mp reply
  have tag := List.find?_some found
  have atSite : samp.site = 24 := eq_of_beq tag
  have here := List.mem_of_find?_eq_some found
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp here
  have lt := (List.getElem?_eq_some_iff.mp atI).1
  rw [← seen.live.1] at lt
  obtain ⟨other, index, equal, whenSeen, _, live⟩ :=
    LocalEdges.reached seen.live (List.getElem?_eq_getElem lt)
  cases Option.some.inj (index.symm.trans atI)
  obtain ⟨t,owners⟩ := boundary r mem _ (List.getElem_mem lt) (equal.trans atSite)
  have time := whenSeen.symm.trans t
  obtain ⟨mid,ran,good,snap⟩ := live.reached
  obtain ⟨bits,hit,held,stack,_⟩ := snap.fields 0 r.prior (by rw [owners]; rfl)
  rw [cells] at hit
  have h : v = bits := Option.some.inj hit
  subst bits
  rw [time] at ran
  exact ⟨_,here,atSite,time,cells,found,_,ran,good,held,by simpa using stack⟩

def Answer (calls : Groups) (ts : Stream) (ls : List Samples)
    (n : Nat) (r : Row) (s : State) (es : List Event) (ops : Data) (xs : Samples) : Prop :=
  if r.kind = 3 ∨ r.kind = 4 then
    ∃ a v, ops[0]? = some a ∧ (a.kind = 3 ∨ a.kind = 5) ∧
      a.output[if a.kind = 3 then 1 else 0]? = some v ∧ result xs = some [v] ∧
      Delivered s es r xs v ∧ LocalValues.FromCaller calls ts (ls.map argument)
        n (a.src + (if a.kind = 3 then 24 else 0)) v
  else result xs = none

theorem answer (mem : r ∈ plan) (seen : Reached s es r f ops xs)
    (values : LocalValues.Verified calls ts (ls.map argument)) (opsAt : ts[n]? = some ops) :
    Answer calls ts ls n r s es ops xs := by
  unfold Answer
  split
  · rename_i hit
    obtain ⟨a, atOp, kind, field, resultAt⟩ := LocalPorts.returned seen.ports hit
    exact ⟨_,_,atOp,kind,field,resultAt,deliver mem seen resultAt,
      values _ _ _ _ opsAt atOp kind field⟩
  · exact LocalPorts.absent seen.ports (by assumption)

def Verified (calls : Groups) (ts : Stream) (ls : List Samples) : Prop :=
  ∀ n r, plan[n]? = some r →
    ∃ s es ops xs table, calls[n]? = some es ∧ ts[n]? = some ops ∧ ls[n]? = some xs ∧
      run empty (calls.take n).flatten = some s ∧ Good s ∧
      LocalEdges.Rooted table s es r xs ∧ Answer calls ts ls n r s es ops xs

theorem verify (checked : LocalTrace.Verified calls fs ts ls)
    (searches : PlainTrace.check empty PlainPlan.rows calls fs = true)
    (ranges : TransferTrace.check calls ts = true)
    (images : TransferImage.Verified calls stop ts fields)
    (physical : TransferPhysical.Verified calls stop ts fields) : Verified calls ts ls := by
  have values := LocalValues.verify (LocalTrace.appends checked) (replaces checked)
    searches ranges images physical
  intro i row pos
  have size := congrArg List.length (TransferTrace.counts ranges)
  simp only [List.length_map] at size
  have equal := (LocalPlan.totals.1.trans TransferPlan.totals.1.symm).trans size.symm
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  rw [equal] at lt
  obtain ⟨r,events,f,samples,mid,atRow,atCall,_,atObs,ran,seen⟩ :=
    checked i _ (List.getElem?_eq_getElem lt)
  cases Option.some.inj (atRow.symm.trans pos)
  exact ⟨_,_,_,_,f.table,atCall,List.getElem?_eq_getElem lt,atObs,ran,seen.good,
    LocalEdges.roots seen.copies, answer (List.mem_of_getElem? pos) seen values (List.getElem?_eq_getElem lt)⟩

run_cmd do
  checkNativeProofAxioms ``replaces
  checkNativeProofAxioms ``boundary
  checkNativeProofAxioms ``deliver
  checkNativeProofAxioms ``answer
  checkNativeProofAxioms ``verify

end NativeProof.LocalReply
