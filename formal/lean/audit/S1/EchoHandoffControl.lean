import EchoHandoffRun

/-! Check the actual control cursor on the positive branch. Site 14
    enters the empty arm, which pops without consuming another tick. -/

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive EchoStart
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body} {next : Span}
  {sp : EchoFrameCall.Spans} {inner : Inner} {fuel : Budget} {ticks : Nat}

private theorem atIndex {tail : Raw.Block} {i j : Nat} {k : StmtKind}
    (eq : (tail.take 11).map (fun x => (x.site,x.kind)) =
      (EchoHandoff.path next).map (fun x => (x.1,x.2.1)))
    (lt : i < 11) (good : ((EchoHandoff.path next).map (fun x => (x.1,x.2.1)))[i]? =
      some (j,k)) : ∃ sp, tail[i]? = some ⟨k,j,sp⟩ := by
  rw [← eq,List.getElem?_map,List.getElem?_take_of_lt lt] at good
  obtain ⟨⟨kind,site,sp⟩,idx,ok⟩ := Option.map_eq_some_iff.mp good
  cases ok
  exact ⟨sp,idx⟩

theorem Bridge.control (point : Bridge p f frame sender b next sp inner)
    (saved : Saved) (enough : ticks + 11 ≤ fuel.steps) :
    EchoStart.run p fuel (List.replicate 12 {}) (cursor saved ticks (b.inside 4)) =
      some (cursor saved (ticks+11) (b.inside 15)) := by
  have types := point.worker.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at types
  obtain ⟨_,g,found,⟨op,_⟩,_⟩ := types
  have none := (HostDispatch.metadataIff.mp op).2.1
  have target := point.code
  obtain ⟨_,q0⟩ := atIndex (j := 10) (k := .Let 10 EchoReceive.remaining) target (by decide : 0 < 11) rfl
  obtain ⟨_,q1⟩ := atIndex (j := 11) (k := EchoReceive.kind) target (by decide : 1 < 11) rfl
  obtain ⟨_,q2⟩ := atIndex (j := 12) (k := .Let 12 (.Use (.Copy 11))) target (by decide : 2 < 11) rfl
  obtain ⟨_,q3⟩ := atIndex (j := 13) (k := .Let 13 EchoReceive.stop) target (by decide : 3 < 11) rfl
  obtain ⟨_,q4⟩ := atIndex (j := 14) (k := .If (.Copy 13) [⟨.Break 0,15,next⟩] []) target (by decide : 4 < 11) rfl
  obtain ⟨_,q5⟩ := atIndex (j := 16) (k := .Let 14 (.Cast (.Copy 12) .Usize false)) target (by decide : 5 < 11) rfl
  obtain ⟨_,q6⟩ := atIndex (j := 17) (k := .Let 15 EchoReceive.total) target (by decide : 6 < 11) rfl
  obtain ⟨_,q7⟩ := atIndex (j := 18) (k := .Assign ⟨5,[]⟩ (.Copy 15)) target (by decide : 7 < 11) rfl
  obtain ⟨_,q8⟩ := atIndex (j := 19) (k := .Let 16 (.Cast (.Copy 12) .U64 false)) target (by decide : 8 < 11) rfl
  obtain ⟨_,q9⟩ := atIndex (j := 20) (k := .Let 17 (EchoStart.zero .U64)) target (by decide : 9 < 11) rfl
  obtain ⟨_,q10⟩ := atIndex (j := 21) (k := .Let 18 stopped) target (by decide : 10 < 11) rfl
  have h1 : ¬ ticks + 1 > fuel.steps := by omega
  have h2 : ¬ ticks + 1 + 1 > fuel.steps := by omega
  have h3 : ¬ ticks + 1 + 1 + 1 > fuel.steps := by omega
  have h4 : ¬ ticks + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h5 : ¬ ticks + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h6 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h7 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h8 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h9 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h10 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h11 : ¬ ticks + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 > fuel.steps := by omega
  simp only [EchoStart.run,List.replicate_succ,List.replicate_zero,cursor,Body.inside,EchoStart.Loop.body,Raw.step,
    dispatch,machine,Raw.advance,List.cons_append,List.nil_append,
    List.getElem?_cons_succ,List.getElem?_nil,Option.map_some,Option.map_none,Config.set,
    Nat.reduceAdd,fetch,Bool.and_false,ite_false,Bool.false_eq_true,
    q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,
    plan,atom,act,moving,EchoReceive.kind,invoke,found,none]

/-- Interleave the extra control pop after the first five instructions. -/
def choices (next : Span) :=
  let ds := (EchoHandoff.path next).map fun x => x.2.2
  ds.take 5 ++ [({} : Advice)] ++ ds.drop 5

theorem Bridge.advance (point : Bridge p f frame sender b next sp inner)
    {m : Calls.State} {s : Store} {fd : Int} {bs : Host.Bytes} {u n : Nat}
    {obs : Machine.Obs} (active : m.live.fid = 7) (views : m.live.views = [])
    (input : EchoStart.Round s fd bs u n) (wide : 32 < s.locals.length)
    (w : Effects.World) (rs : Machine.Tape obs)
    (yes : 0 < (rs 0 (EchoReceive.site fd bs u)).val.status)
    (saved : Saved) (enough : ticks + 11 ≤ fuel.steps) :
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    EchoStart.run p fuel (choices next) (cursor saved ticks (b.inside 4)) =
      some (cursor saved (ticks+11) (b.inside 15)) ∧
    ∃ t, EchoReceive.Trace p (EchoHandoff.path next) ⟨Machine.put m s,w,rs⟩
        ⟨Machine.put m t,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      Opened s t fd bs u n r :=
  ⟨point.control saved enough,point.receive active views input wide w rs yes⟩

#print axioms Bridge.advance
#print axioms Bridge.control
end Makoto.S1.Raw.Full.Goal.EchoHandoff
