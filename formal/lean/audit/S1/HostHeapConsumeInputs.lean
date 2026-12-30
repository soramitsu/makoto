import HostHeapConsumeCheck

/-! The callee's ordinary arguments really are the payloads in the
    caller's first slots. No caller root remains after transferring
    the values to the new local layout. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Export (inputs atLocal)

variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job}
    {args : List Full.Value}

theorem producer (sel : Checked p a f j) :
    Export.Header p j.fn a ∧
    Export.scan p j.fn a (Export.start j.fn) j.body = some (j.output,j.count) := by
  obtain ⟨h,body,fn,scanned⟩ := Export.checked sel.tested
  cases Option.some.inj (fn.symm.trans sel.found)
  exact ⟨h,scanned⟩

theorem delegated (sel : Checked p a f j) (ok : Static.Admissible p f args) :
    Static.Admissible p j.fn args := by
  refine ⟨ok.count.trans sel.same.symm,?_,ok.live,ok.distinct⟩
  intro i v d value slot
  have lt := (List.getElem?_eq_some_iff.mp value).choose
  rw [ok.count] at lt
  obtain ⟨_,e,found,ty⟩ := atLocal (sel.typed i lt)
  obtain ⟨_,_,same,typ⟩ := atLocal ((producer sel).1.typed i (sel.same.symm ▸ lt))
  rw [slot] at same
  cases same
  have fit := ok.typed i v e value found
  rw [ty] at fit
  rw [typ]
  exact fit

theorem shaped (sel : Checked p a f j) (ok : Static.Admissible p f args) :
    Full.typed p f (inputs f args) = true := by
  have len := sel.length
  have eq := ok.count
  refine Bool.and_eq_true_iff.mpr ⟨by simp [inputs];omega,Static.zipAll.mpr ?_⟩
  intro i v d val slot
  rcases Static.padded val with input|⟨_,rfl⟩
  · obtain ⟨_,_,found,ty⟩ := atLocal (sel.typed i (eq ▸ (List.getElem?_eq_some_iff.mp input).choose))
    rw [slot] at found
    cases found
    have fit := Static.fitsHas (ok.typed i v d input slot)
    change fits p true 64 d.ty v = true
    rw [ty] at fit ⊢
    exact Static.hasFits (producer sel).1.bounded (Static.widen fit)
  rfl

theorem prepared (sel : Checked p a f j) (ok : Static.Admissible p f args) :
    Calls.prepare p f args = some (inputs f args) := by
  have params : (f.params.map fun q =>
      if q.mode = .Ghost then q else {q with mode := .Value}) = f.params := by
    conv => rhs; rw [← List.map_id f.params]
    apply List.map_congr_left
    intro q mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    have good := List.all_eq_true.mp sel.params (q,i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
    have value : q.mode = .Value := of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
    cases q
    cases value
    rfl
  have live : args.all Full.Value.live = true := List.all_eq_true.mpr ok.live
  have typed := shaped sel ok
  have unique : (inputs f args).inventory.Nodup := by rw [Export.inventory]; exact ok.distinct
  rw [Calls.prepare,params]
  change Full.init p f args = _
  simp only [inputs,ok.count] at typed unique ⊢
  simp [Full.init,guard,ok.count,sel.length,sel.params,sel.kinds,live,typed,unique]

#print axioms delegated
#print axioms prepared
end Makoto.S1.HostReserve.Shared.Consume
