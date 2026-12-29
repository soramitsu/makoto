import HostLoanPartitionBytes
import DataErasedTableRun

/-! Check the runtime locations of a program that contains ghost steps.
    Every original ghost tick stays in the table. Its existing simulation
    theorem preserves both stores and all refusal sites through calls.
    Source assertions and contracts still require their own proofs. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema Static Goal.Erased.Interleaved
open Goal.Erased.Interleaved.Table (table layout)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def checkedTable (bs : List UInt8) (depth : Nat) : Option Program := do
  let p ← decodeAll bs
  guard (verify (table p) depth)
  return p

variable {p : Program} {f : Func} {b : Budget} {code : Block} {args : List Value}
  {depth fid n : Nat} {bs : List UInt8} {input : Oracle}

theorem tableInputs (good : Admissible p f args) : Admissible (table p) (layout f) args := by
  refine ⟨good.count,fun i v d arg decl => ?_,good.live,good.distinct⟩
  rw [Table.fitsEq]
  exact good.typed i v d arg decl

theorem originalSlice (p : Program) (t : Ty) : sliced (table p) t = sliced p t := by
  have left : slices (table p) 64 t = sliced (table p) t := slicesIff (table p)
  have right : slices p 64 t = sliced p t := slicesIff p
  rw [← left,← right,Table.sliceEq]

theorem originalRun (ok : verify (table p) depth = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    (∃ out, enter p fid args b n input = .success out ∧
      Ensures p fid args b n out input ∧ Lengths p f args out) ∨
    ∃ why i ticks, enter p fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  have atSlot : (table p).fns[fid]? = some (layout f) := by rw [Table.indexed,index]; rfl
  have mapped : (layout f).body = some (code.map slotOf) := by simp [layout,body]
  obtain ⟨accept,scanOk⟩ := Bool.and_eq_true_iff.mp ok
  have sim := Table.entry p fid args b n input
  rcases admitted (b := b) (n := n) (input := input) accept (scanned scanOk) atSlot mapped
      (tableInputs good) with ⟨out,done,_,width⟩ | ⟨why,i,ticks,stops,reason⟩
  · rw [done] at sim
    generalize actual : enter p fid args b n input = r at sim ⊢
    cases sim
    refine .inl ⟨_,rfl,ensured actual,?_⟩
    intro k hit d decl short
    exact width k hit d decl (by rw [originalSlice]; exact short)
  · rw [stops] at sim
    generalize enter p fid args b n input = r at sim ⊢
    cases sim
    exact .inr ⟨why,i,ticks,rfl,reason⟩

theorem tableBytes (ok : checkedTable bs depth = some p)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ((∃ out, entryAt (bs.length+1) bs fid args b n = .success out ∧
      Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt (bs.length+1) bs fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  simp only [checkedTable,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,verified,rfl⟩ := ok
  rw [entryRead read]
  exact ⟨uniqueAt read,originalRun verified index body good⟩

#print axioms tableInputs
#print axioms originalSlice
#print axioms originalRun
#print axioms tableBytes
end Makoto.S1.Raw.Full.Calls.Partition
