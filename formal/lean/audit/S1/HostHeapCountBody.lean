import HostHeapCountHead

/-! The loop body reads one reply and drops the option before the
    decrement. Its continuation must work for either stock, including
    when the current draw issues the final available name. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {j : Job} {h : Header} {fuel tick i id : Nat} {ids : List Nat}
  {r : Pool} {fresh : Bool}

theorem iteration (ok : Active j.p j.f h j.e) (bound : i+1 < 2^64)
    (stock : r.stock = id::ids) (room : tick+4 ≤ j.b.steps)
    (later : ∀ grant, j.runs fuel (tick+4) (h.top false)
      (starting j.e (r.done id grant) false i)) :
    j.runs (fuel+6) tick (h.run 0) (tested j.e r fresh (i+1)) := by
  have smaller : i < 2^64 := by omega
  refine instruction (op := request h.primitive) (siteId := 3) (span := h.allocate)
    (y := ⟨h.body,1⟩) (m := .next) (k' := h.run 1)
    (out := allocated j.e r fresh (i+1) id) rfl (by omega)
    (fun _ _ => requested ok stock) ?_ (fun _ => allocationShape ok bound) ?_
  · change Raw.act machine j.b _ (Raw.invoke j.p {} h.primitive false) = _
    rw [ok.leaf]
    rfl
  intro grant
  let u := r.done id grant
  apply linear (op := release) (siteId := 4) (span := h.discard) (y := ⟨h.body,2⟩)
    (t := emptied j.e u fresh (i+1)) rfl (by omega) rfl (fun _ _ => discarded ok)
    (emptyShape ok bound)
  apply linear (op := dec) (siteId := 5) (span := h.subtract) (y := ⟨h.body,3⟩)
    (t := computed j.e u i) rfl (by omega) rfl (fun _ _ => decreased ok smaller)
    (computedShape ok bound)
  apply linear (op := save) (siteId := 6) (span := h.update) (y := ⟨h.body,4⟩)
    (t := starting j.e u false i) rfl (by omega) rfl (fun _ _ => saved ok)
    (startShape ok smaller)
  exact pop rfl (startShape ok smaller) (again (startShape ok smaller) (later grant))

theorem remaining (stock : r.stock = id::ids) (enough : i+1 ≤ r.stock.length) (grant : Bool) :
    i ≤ (r.done id grant).stock.length := by
  rw [stock,List.length_cons] at enough
  cases grant <;> simp [Pool.done,Pool.after,stock] <;> omega

/-- The supplied driver fuel may have an arbitrary extra suffix. -/
theorem countdown (ok : Active j.p j.f h j.e) (bound : i < 2^64)
    (clock : tick+6*i+3 = j.b.steps)
    (draws : r.cursor+i = j.last) (stock : i ≤ r.stock.length) :
    j.runs (fuel+10*i+5) tick (h.top fresh) (starting j.e r fresh i) := by
  induction i generalizing tick r fresh with
  | zero =>
    apply checkedGuard ok bound (by omega)
    exact exitLoop ok (by omega) (by omega)
  | succ i ih =>
    obtain ⟨id,ids,order⟩ : ∃ id ids, r.stock = id::ids := by
      cases hx : r.stock with
      | nil => simp [hx] at stock
      | cons => exact ⟨_,_,rfl⟩
    rw [show fuel+10*(i+1)+5 = fuel+10*i+5+6+4 by omega]
    apply checkedGuard ok bound (by omega)
    apply iteration ok bound order (by omega)
    intro grant
    apply ih (by omega) (by omega) _ (remaining order stock grant)
    change r.cursor+1+i = j.last
    omega

theorem execute (ok : Active j.p j.f h j.e)
    (clock : 6*j.e.value+5 = j.b.steps) (draws : r.cursor+j.e.value = j.last)
    (stock : j.e.value ≤ r.stock.length) (enough : 10*j.e.value+7 ≤ fuel) :
    j.runs fuel 0 (h.outer 0) (initial j.e r) := by
  rw [show fuel = (fuel-(10*j.e.value+7))+10*j.e.value+5+2 by omega]
  exact enter ok (by omega) (countdown ok ok.bound (by omega) draws stock)

#print axioms iteration
#print axioms remaining
#print axioms countdown
#print axioms execute

end Makoto.S1.HostReserve.VC.Count
