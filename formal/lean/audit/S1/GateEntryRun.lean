import GateEntrySteps

/-! Execute the full caller around any successful run of draw. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {steps ticks : Nat}

theorem continuation (m : Main p f h mp) (hosts : Drive.bodyless p = true)
    (lo : 1 ≤ x) (hi : x ≤ 255) (room : ticks + 7 ≤ steps) :
    Done p h (Raw.Nesting.budget (up mp) ⟨steps,2⟩) 8
      (Raw.Nesting.resume (up mp) ticks) (state (received x)) w tape := by
  obtain ⟨_,copyOK,testOK,finishOK⟩ := shapes m lo hi
  obtain ⟨msg,pmsg⟩ := console (s := copied x) m m.print
  obtain ⟨line,pline⟩ := console (s := copied x) m m.line
  change Done p h ⟨1+steps,3⟩ 8 (cursor [.block (suffix mp)] (1+ticks)) _ _ _
  unfold suffix
  refine nextStep hosts ?_ (save m) copyOK rfl ?_
  · change 1+ticks < 1+steps; omega
  refine nextStep hosts ?_ msg copyOK pmsg ?_
  · change 1+ticks+1 < 1+steps; omega
  refine nextStep hosts ?_ line copyOK pline ?_
  · change 1+ticks+2 < 1+steps; omega
  refine nextStep hosts ?_ (compare m lo) testOK rfl ?_
  · change 1+ticks+3 < 1+steps; omega
  let tail : Raw.Block := [⟨.Return (some (.Copy 3)),8,mp 8⟩]
  refine before (adv := {condition := true}) (z := cursor [.block (yes mp),.block tail]
    (1+ticks+5)) hosts (choose m) testOK ?_ ?_
  · simp only [cursor,Raw.step,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,Bool.and_false,
      Bool.false_eq_true,ite_false,show ¬ 1+ticks+1+1+1+1+1 > 1+steps by omega]
    exact ⟨rfl,rfl⟩
  unfold yes
  refine nextStep hosts ?_ (status m) finishOK rfl (pop hosts finishOK (close m hosts finishOK ?_))
  · change 1+ticks+5 < 1+steps; omega
  · change 1+ticks+6 < 1+steps; omega

theorem firstStep (d : Typed.Decl p f g sp gp) (mp : Spans) (steps : Nat) :
    let b := Raw.Nesting.budget (up mp) ⟨steps,2⟩
    let e := Raw.step Raw.source p b {} (begin mp)
    e.status = .running ∧ e.state = Raw.Nesting.lift false (up mp) (entry sp) := by
  have plan : Raw.invoke p {} 5 false = .call 5 false false (drawCode sp) := by
    simp [Raw.invoke,d.main,d.draw]
  simp only [begin,code,cursor,Raw.step,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,Bool.and_false,
    Bool.false_eq_true,ite_false,Raw.Nesting.budget,up,show ¬ 0+1 > 1+steps by omega]
  change (Raw.act Raw.source _ (up mp) (Raw.invoke p {} 5 false)).status = _ ∧
    (Raw.act Raw.source _ (up mp) (Raw.invoke p {} 5 false)).state = _
  rw [plan]
  exact ⟨rfl,rfl⟩

end Makoto.S1.GateRaw.Entry
