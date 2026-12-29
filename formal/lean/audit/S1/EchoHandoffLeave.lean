import EchoHandoffExit

/-! The control machine reaches the suffix after the receive break.
    The guard and capacity branches preserve the same closing locals. -/

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive EchoStart
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body} {next : Span}
  {sp : EchoFrameCall.Spans} {inner : Inner} {fuel : Budget} {ticks : Nat}

private theorem fieldAt {tail : Raw.Block} {i j : Nat} {k : StmtKind}
    (eq : (tail.take 11).map (fun x => (x.site,x.kind)) =
      (EchoHandoff.path next).map (fun x => (x.1,x.2.1)))
    (lt : i < 11) (good : ((EchoHandoff.path next).map (fun x => (x.1,x.2.1)))[i]? =
      some (j,k)) : ∃ sp, tail[i]? = some ⟨k,j,sp⟩ := by
  rw [← eq,List.getElem?_map,List.getElem?_take_of_lt lt] at good
  obtain ⟨⟨kind,site,sp⟩,idx,ok⟩ := Option.map_eq_some_iff.mp good
  cases ok
  exact ⟨sp,idx⟩

theorem Bridge.exitControl (point : Bridge p f frame sender b next sp inner)
    (saved : Saved) (enough : ticks + 6 ≤ fuel.steps) :
    EchoStart.run p fuel ((EchoReceive.path next true).map fun x => x.2.2) (cursor saved ticks (b.inside 4)) =
      some (cursor saved (ticks+6) b.outside) := by
  have types := point.worker.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at types
  obtain ⟨_,g,found,⟨op,_⟩,_⟩ := types
  have none := (HostDispatch.metadataIff.mp op).2.1
  have target := point.code
  obtain ⟨_,q0⟩ := fieldAt (j := 10) (k := .Let 10 EchoReceive.remaining) target (by decide : 0 < 11) rfl
  obtain ⟨_,q1⟩ := fieldAt (j := 11) (k := EchoReceive.kind) target (by decide : 1 < 11) rfl
  obtain ⟨_,q2⟩ := fieldAt (j := 12) (k := .Let 12 (.Use (.Copy 11))) target (by decide : 2 < 11) rfl
  obtain ⟨_,q3⟩ := fieldAt (j := 13) (k := .Let 13 EchoReceive.stop) target (by decide : 3 < 11) rfl
  obtain ⟨_,q4⟩ := fieldAt (j := 14) (k := .If (.Copy 13) [⟨.Break 0,15,next⟩] []) target (by decide : 4 < 11) rfl
  have h1 : ¬ ticks + 1 > fuel.steps := by omega
  have h2 : ¬ ticks + 1 + 1 > fuel.steps := by omega
  have h3 : ¬ ticks + 1 + 1 + 1 > fuel.steps := by omega
  have h4 : ¬ ticks + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h5 : ¬ ticks + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h6 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  change EchoStart.run p fuel [{},{},{},{},{condition := true},{}] _ = _
  simp only [EchoStart.run,cursor,Body.inside,EchoStart.Loop.body,Raw.step,
    dispatch,machine,Raw.advance,List.cons_append,List.nil_append,
    List.getElem?_cons_succ,Option.map_some,Config.set,
    Nat.reduceAdd,fetch,Bool.and_false,ite_false,Bool.false_eq_true,
    q0,q1,q2,q3,q4,h1,h2,h3,h4,h5,h6,
    plan,atom,act,moving,EchoReceive.kind,invoke,found,none,unwind]

  rfl

open EchoReceive (Free putOther)

variable {s t : Store} {i n u : Nat} {v : Full.Value}

theorem Closing.refl (free : Free s) (open33 : available s 33 = true)
    (tickets : clear s 33 none = true) : Closing s s :=
  ⟨free,rfl,fun _ _ => rfl,fun _ _ => rfl,open33,tickets,List.Subset.refl _⟩

theorem Closing.put (h : Closing s t) (lo : 4 ≤ i) (hi : i ≤ 18)
    (empty : v.owners = []) : Closing s (EchoReceive.put t i v) := by
  have kept : (EchoReceive.put t i v).tickets ⊆ t.tickets :=
    fun _ mem => (List.mem_filter.mp mem).1
  refine ⟨h.free.put i empty,by simpa [EchoReceive.put] using h.width,
    fun _ lt => (putOther (by omega)).trans (h.args _ lt),
    fun _ lt => (putOther (by omega)).trans (h.tail _ lt),?_,?_,kept.trans h.kept⟩
  · unfold available
    rw [putOther (by omega : i ≠ 33)]
    exact h.open33
  · exact List.all_eq_true.mpr fun x mem => List.all_eq_true.mp h.tickets x (kept mem)

theorem Closing.guarded (free : Free s) (open33 : available s 33 = true)
    (tickets : clear s 33 none = true) (n : Nat) : Closing s (EchoStart.guarded s n) :=
  (Closing.refl free open33 tickets).put (by decide) (by decide) (EchoReceive.bitFree ..)

theorem Closing.tested (free : Free s) (open33 : available s 33 = true)
    (tickets : clear s 33 none = true) (u n : Nat) : Closing s (EchoStart.tested s u n) :=
  (((Closing.guarded free open33 tickets n).put (by decide) (by decide)
    (EchoReceive.numberFree ..)).put (by decide) (by decide)
    (EchoReceive.numberFree ..)).put (by decide) (by decide) (EchoReceive.bitFree ..)

#print axioms Bridge.exitControl
#print axioms Closing.tested
end Makoto.S1.Raw.Full.Goal.EchoHandoff
