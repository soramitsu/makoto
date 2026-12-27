import EchoParentRead
import EchoParentSeed

/-! At a negative listener status main prints a diagnostic and returns
    one. Otherwise the next child is the checked Stats constructor. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

open EchoReceive (Trace)
variable {fd port : Int} {cap : Nat}

structure FailureSpans where
  print : Schema.Span
  line : Schema.Span
  exit : Schema.Span

def diagnostic : List Nat := [99,97,110,110,111,116,32,108,105,115,116,101,110]
def textArgs : List Schema.Arg := [.Value (.Const (.Bytes diagnostic))]
def failure (a : FailureSpans) : Block :=
  [⟨.Call none (.Fn 3) textArgs [],8,a.print⟩,⟨.Call none (.Fn 4) [] [],9,a.line⟩,
   ⟨.Return (some (.Const (.Int "1" .U8))),10,a.exit⟩]

def console (p : Schema.Program) (i : Nat) (args : List Schema.Arg) (data : List Nat) :=
  p.fns[i]?.any fun g =>
    g.intrinsic.isSome && (Calls.opOf g).isNone && !Machine.marked p (.Call none (.Fn i) args []) &&
      match Calls.output g none args [] with
      | some (.literal bytes) => decide (bytes = data)
      | _ => false

theorem printed {args : List Schema.Arg} {data : List Nat} (who : Caller p f m)
    (ok : console p i args data = true) :
    Calls.printSite p none i args [] = some (.literal data) ∧
    Machine.perform p (action m s w rs) (.Call none (.Fn i) args []) =
      .ok {data := action m s w rs} := by
  simp only [console,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at ok
  obtain ⟨g,found,⟨⟨_,noHeap⟩,ordinary⟩,shape⟩ := ok
  split at shape <;> try contradiction
  rename_i bytes out
  have value := of_decide_eq_true shape
  subst bytes
  refine ⟨by simp [Calls.printSite,found,out],?_⟩
  simp [action,Machine.perform,ordinary,Machine.ordinary,Machine.put,Calls.perform,who.active,
    who.fn,who.views,Calls.reach,found,noHeap,out,Calls.emit,Calls.Output.event,
    must,require,bind,Except.bind]

def listenPath (a : FailureSpans) (fd : Int) : List (Nat × StmtKind × Advice) :=
  [(4,listenOp,({} : Advice)),(5,.Let 5 (.Use (.Copy 4)),({} : Advice)),
   (6,.Let 6 (negative 5),({} : Advice)),
   (7,.If (.Copy 6) (failure a) [],{condition := decide (fd < 0)})]

def Failed (p : Schema.Program) (m : Calls.State) (s : Store)
    (w : Effects.World) (rs : Machine.Tape obs) :=
  Calls.printSite p none 3 textArgs [] = some (.literal diagnostic) ∧
  Calls.printSite p none 4 [] [] = some (.literal [10]) ∧
  Trace p [(8,.Call none (.Fn 3) textArgs [],({} : Advice)),(9,.Call none (.Fn 4) [] [],({} : Advice))]
    (action m s w rs) (action m s w rs) ∧
  Machine.perform p (action m s w rs) (.Return (some (.Const (.Int "1" .U8)))) =
    .ok {data := action m s w rs,result := some (number 1 .U8)}

theorem failStep (who : Caller p f m) (bottom : m.saved = [])
    (txt : console p 3 textArgs diagnostic = true) (line : console p 4 [] [10] = true)
    (s : Store) (w : Effects.World) (rs : Machine.Tape obs) : Failed p m s w rs := by
  obtain ⟨text,first⟩ := printed (s := s) (w := w) (rs := rs) who txt
  obtain ⟨nl,last⟩ := printed (s := s) (w := w) (rs := rs) who line
  have val : readOperand s (.Const (.Int "1" .U8)) = some (number 1 .U8,s) := by cbv
  refine ⟨text,nl,.step first (.step last (.done _)),?_⟩
  simp [action,Machine.perform,Machine.marked,Machine.ordinary,Machine.put,Calls.perform,who.active,
    who.fn,who.views,val,Calls.answer,bottom,must,require,bind,Except.bind]

theorem listen (who : Caller p f m) (ok : listenOK p f = true) (h : Configured s port cap)
    (a : FailureSpans) (w : Effects.World) (rs : Machine.Tape obs) :
    let site := listenSite port
    let fd := status rs site
    ∃ t, Trace p (listenPath a fd) (action m s w rs)
      (action m t (Host.charge site.call.op w) (Machine.tail rs)) ∧
      t.locals[5]? = some (number fd .I64) ∧
      t.locals[6]? = some (bit (decide (fd < 0))) ∧
      (0 ≤ fd → Before t fd cap) := by
  intro site fd
  let t4 := put s 4 (number fd .I64)
  let t5 := put t4 5 (number fd .I64)
  let t6 := put t5 6 (bit (decide (fd < 0)))
  have h4 : Clean t4 := h.toClean.write _ (EchoReceive.numberFree ..)
  have h5 : Clean t5 := h4.write _ (EchoReceive.numberFree ..)
  have h6 : Clean t6 := h5.write _ (EchoReceive.bitFree ..)
  have slot4 : t4.locals[4]? = some (number fd .I64) := h.toClean.atSlot (by decide) _
  have slot5 : t5.locals[5]? = some (number fd .I64) := h4.atSlot (by decide) _
  have slot6 : t6.locals[6]? = some (bit (decide (fd < 0))) := h5.atSlot (by decide) _
  have prep := listenReady ok h.portWord h.valid h.listen h.tickets
  have value : t6.locals[5]? = some (number fd .I64) := (putOther (by decide)).trans slot5
  refine ⟨t6,?_,value,slot6,fun pos => ⟨h6,pos,signed rs site,?_,value,?_⟩⟩
  · exact .step (hostStep who prep rfl h.tickets w rs) <|
      .step (useStep who h4 (by decide) slot4 (numberLive ..)) <|
      .step (bindStep who h5 (by decide) (negativeTest slot5) (bitLive ..)) <|
      .step (branchStep who slot6 _ _) (.done _)
  · simpa [t6,t5,t4,put] using h.limit
  · simpa [t6,t5,t4,put,available] using h.accept

theorem create [Meaning] (who : Caller p f m) (room : 0 < m.room) (ok : nullary p 15 = true)
    (bundle : StatsRun.Bundle p) (h : Before s fd cap)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g u next t, p.fns[15]? = some g ∧
      Invocation p m s 15 7 w rs u next (EchoLock.stats 0 0)
        (fun _ _ _ st _ => StatsRun.Constructed p g st.live.store) ∧
      readOperand (put s 7 (EchoLock.stats 0 0)) (.Move 7) = some (EchoLock.stats 0 0,t) ∧
      Before t fd cap ∧ t.locals[7]? = some empty := by
  obtain ⟨g,found,_,ready⟩ := bundle.constructorRun
  have sat := ready m.input obs w ⟨3,1⟩ (by decide) false 3 (by decide)
  have live : (EchoLock.stats 0 0).live = true := by
    simp [EchoLock.stats,Full.Value.live,Full.Value.every,filled,numberLive]
  obtain ⟨u,next,v,ran,eq⟩ := invoke (Q := fun v => v = EchoLock.stats 0 0)
    who room ok h.toClean (by decide : 7 ≤ 30) sat
    (fun _ _ _ _ _ done => ⟨done.1,done.1.symm ▸ live⟩) rs
  subst v
  have free : (EchoLock.stats 0 0).owners = [] := by
    simp [EchoLock.stats,Full.Value.owners,Full.Kind.owns,number]
  let z := put s 7 (EchoLock.stats 0 0)
  let t := put z 7 empty
  have hz : Clean z := h.toClean.write 7 free
  have slot : z.locals[7]? = some (EchoLock.stats 0 0) := h.toClean.atSlot (by decide) _
  have keep (l : Nat) (ne : l ≠ 7) : t.locals[l]? = s.locals[l]? :=
    (putOther (Ne.symm ne)).trans (putOther (Ne.symm ne))
  refine ⟨g,u,next,t,found,ran,?_,⟨hz.write _ (by simp [Full.empty,Full.Value.owners,Full.Kind.owns]),
    h.positive,h.signed,(keep 3 (by decide)).trans h.limit,(keep 5 (by decide)).trans h.listener,?_⟩,
    hz.atSlot (by decide) _⟩
  · change readOperand z (.Move 7) = _
    have inside : 7 < z.locals.length := Nat.lt_trans (by decide) hz.inside
    simp only [readOperand,load,locate,resolve,slot]
    simp [Full.get,guard,live,Store.replace,inside,t,put]
  · unfold available
    rw [keep 26 (by decide)]
    exact h.avail

#print axioms listen
#print axioms create
end Makoto.S1.HostLive.StaticFlow.EchoParent
