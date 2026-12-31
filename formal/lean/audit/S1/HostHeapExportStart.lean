import HostHeapExportRun

/-! Use the original ordinary argument store and fresh name supply.
    The Shared table starts empty. The contract check needs no
    restriction on the names already owned by admissible payloads. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {args : List Full.Value}

theorem unused (h : Header p f a) (good : Static.Admissible p f args) :
    Remaining f args (start f).unused (inputs f args).locals := by
  have size := h.length
  have eq := good.count
  refine ⟨by simp [inputs];omega,List.nodup_range,?_,?_⟩
  · intro i mem
    rw [eq]
    exact List.mem_range.mp mem
  intro i inside
  simp only [inputs,List.getElem?_append,start,List.mem_range]
  by_cases lt : i < args.length
  · rw [if_pos lt,if_pos (by omega)]
  rw [if_neg lt,if_neg (by omega),List.getElem?_replicate,if_pos (by omega)]

theorem inventory (f : Func) (args : List Full.Value) :
    (inputs f args).inventory = args.flatMap Full.Value.owners := by
  simp [inputs,Store.inventory,Store.ids,Full.empty,Value.owners,Kind.owns]

theorem prepared (h : Header p f a) (good : Static.Admissible p f args) :
    Calls.prepare p f args = some (inputs f args) := by
  have params : (f.params.map fun q =>
      if q.mode = .Ghost then q else {q with mode := .Value}) = f.params := by
    conv => rhs; rw [← List.map_id f.params]
    apply List.map_congr_left
    intro q mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    have ok := List.all_eq_true.mp h.params (q,i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
    have value : q.mode = .Value := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    cases q
    cases value
    rfl
  have live : args.all Full.Value.live = true := List.all_eq_true.mpr good.live
  have typed := Remaining.shaped (s := inputs f args) h good (unused h good)
  have unique : (inputs f args).inventory.Nodup := by rw [inventory]; exact good.distinct
  rw [Calls.prepare,params]
  change Full.init p f args = _
  simp only [inputs,good.count] at typed unique ⊢
  simp [Full.init,guard,good.count,h.length,h.params,h.kinds,live,typed,unique]

theorem ready (h : Header p f a) (good : Static.Admissible p f args) (base fuel : Nat) :
    Aligned p f a o args base (start f) (initial (inputs f args) base fuel) := by
  have unique : (inputs f args).inventory.Nodup := by rw [inventory]; exact good.distinct
  refine ⟨⟨?_,by simp [initial,State.roots],by simp [initial,State.roots]⟩,unused h good,trivial,rfl⟩
  have stock := BoxOracle.fresh unique (fun _ => false) base fuel
  rw [BoxOracle.books] at stock
  simpa only [initial,State.books,List.flatMap_nil,List.append_nil] using stock

#print axioms prepared
#print axioms ready
end Makoto.S1.HostReserve.Shared.Export
