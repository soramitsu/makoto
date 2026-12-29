import EchoHandoffClear

/-! The worker's closing destination survives receive rounds. A reply
    with zero or negative status branches directly out of the outer loop. -/

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive HostBuffers
open EchoReceive (Free InputsOK put putOther Caller Trace)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s t : Store}
  {u n i : Nat} {fd : Int} {bs : Host.Bytes} {r : Host.Reply}
  {obs : Machine.Obs} {w w' : Effects.World} {rs rs' : Machine.Tape obs}
  {frame sender : Func} {b : EchoStart.Body} {next : Span}
  {sp : EchoFrameCall.Spans} {inner : Inner}

private theorem protectedSlots (decl : EchoReceive.declared p f = true)
    (lo : i < 4 ∨ 18 < i) (exit : Bool) :
    ∀ op ∈ EchoStart.roundOps b.loop.breakSpan u ++
        (if exit then EchoReceive.path next true else path next),
      protects p i op.2.1 := by
  have marked : Machine.marked p EchoReceive.kind = true := by
    simp only [EchoReceive.declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
    obtain ⟨_,g,found,⟨op,_⟩,_⟩ := decl
    simp [Machine.marked,EchoReceive.kind,found,(HostDispatch.metadataIff.mp op).1]
  intro op mem
  cases exit <;>
    simp only [EchoStart.roundOps,path,ops,EchoReceive.path,EchoReceive.beginOps,
      EchoReceive.continueOps,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false] at mem
  case' false => rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case' true => rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨by first | exact marked | rfl,?_⟩
    simp [EchoReceive.kind,EchoReceive.args,EchoReceive.remaining,EchoReceive.stop,EchoReceive.total,
      EchoStart.addOne,EchoStart.full,EchoStart.test,EchoStart.zero,stopped,
      Calls.touched,Calls.taken,Calls.moved,Calls.claimed] <;> omega

theorem Bridge.roundFrame (point : Bridge p f frame sender b next sp inner)
    (ran : Trace p (EchoStart.roundOps b.loop.breakSpan u ++ path next)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩ ⟨Machine.put m t,w',rs'⟩)
    (slot : i < 4 ∨ 18 < i) : Calls.Same i s t := by
  have after : Calls.Same i (EchoStart.guarded s n) t :=
    traceFrame ran (protectedSlots (b := b) (next := next) (u := u)
      point.worker.receive.types slot false)
  exact ⟨by simpa [EchoStart.guarded,put] using after.1,
    after.2.trans (putOther (by omega : 7 ≠ i))⟩

theorem Bridge.round33 (point : Bridge p f frame sender b next sp inner)
    (ran : Trace p (EchoStart.roundOps b.loop.breakSpan u ++ path next)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩ ⟨Machine.put m t,w',rs'⟩) :
    t.locals[33]? = s.locals[33]? := (point.roundFrame ran (.inr (by decide))).2

theorem Bridge.roundAvailable (point : Bridge p f frame sender b next sp inner)
    (ran : Trace p (EchoStart.roundOps b.loop.breakSpan u ++ path next)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩ ⟨Machine.put m t,w',rs'⟩)
    (open33 : available s 33 = true) : available t 33 = true := by
  unfold available
  rw [point.round33 ran]
  exact open33

structure Closing (s t : Store) : Prop where
  free : Free t
  width : t.locals.length = s.locals.length
  args : ∀ i, i < 4 → t.locals[i]? = s.locals[i]?
  tail : ∀ i, 18 < i → t.locals[i]? = s.locals[i]?
  open33 : available t 33 = true
  tickets : clear t 33 none = true
  kept : t.tickets ⊆ s.tickets

theorem Closing.socket (h : Closing s t) : t.locals[0]? = s.locals[0]? :=
  h.args 0 (by decide)

theorem Closing.parent (h : Closing s t) : t.locals[3]? = s.locals[3]? :=
  h.args 3 (by decide)

theorem Closing.types (h : Closing s t) (typed : TicketTypes f s) : TicketTypes f t :=
  fun x mem => typed x (h.kept mem)

theorem Bridge.stopFrame (point : Bridge p f frame sender b next sp inner)
    (ran : Trace p (EchoStart.roundOps b.loop.breakSpan u ++ EchoReceive.path next true)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩ ⟨Machine.put m t,w',rs'⟩)
    (slot : i < 4 ∨ 18 < i) : Calls.Same i s t := by
  have after : Calls.Same i (EchoStart.guarded s n) t :=
    traceFrame ran (protectedSlots (b := b) (next := next) (u := u)
      point.worker.receive.types slot true)
  exact ⟨by simpa [EchoStart.guarded,put] using after.1,
    after.2.trans (putOther (by omega : 7 ≠ i))⟩

private theorem deterministic {ops : List (Nat × StmtKind × Advice)}
    {x y z : Machine.Memory obs} (one : Trace p ops x y) (two : Trace p ops x z) : y = z := by
  induction one with
  | done => cases two; rfl
  | step first _ ih =>
    cases two with
    | step second rest =>
      rw [first] at second
      cases second
      exact ih rest

private theorem retained {l : Nat} {v : Full.Value} :
    (put s l v).tickets ⊆ s.tickets :=
  fun _ mem => (List.mem_filter.mp mem).1

private theorem exitTickets (who : Caller p f m) (input : InputsOK s fd bs u)
    (w : Effects.World) (rs : Machine.Tape obs)
    (no : (rs 0 (EchoReceive.site fd bs u)).val.status ≤ 0)
    (run : Trace p (EchoReceive.path next true) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m t,w',rs'⟩) :
    t.tickets ⊆ s.tickets := by
  let r := (rs 0 (EchoReceive.site fd bs u)).val
  let out := HostLive.write (EchoReceive.space s u) 11 (some 4) (EchoReceive.output fd bs u r)
  let copy := put out 12 (number r.status .I64)
  let flag := put copy 13 (bit (decide (r.status ≤ 0)))
  obtain ⟨host,done,_⟩ := EchoReceive.receive who input w rs
  have h11 : Free out :=
    EchoReceive.freeAfter (input.toFree.put 10 (EchoReceive.numberFree ..)) done
  have h12 : Free copy := h11.put 12 (EchoReceive.numberFree ..)
  have slot11 : out.locals[11]? = some (number r.status .I64) := done.status
  have slot12 : copy.locals[12]? = some (number r.status .I64) :=
    EchoReceive.putAt h11 (by decide) _
  have slot13 : flag.locals[13]? = some (bit true) := by
    have eq : decide (r.status ≤ 0) = true := decide_eq_true no
    exact (EchoReceive.putAt h12 (by decide : 13 ≤ 16) _).trans (by rw [eq])
  have trace : Trace p (EchoReceive.path next true) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m flag,Host.charge (EchoReceive.site fd bs u).call.op w,Machine.tail rs⟩ :=
    .step (EchoReceive.ordinary who rfl (EchoReceive.makeSpace f input)) <| .step host <|
    .step (EchoReceive.ordinary who rfl (EchoReceive.copyStatus f h11 slot11)) <|
    .step (EchoReceive.ordinary who rfl (EchoReceive.test f h12 slot12)) <|
    .step (EchoReceive.ordinary who rfl (EchoReceive.choose f slot13 [⟨.Break 0,15,next⟩] [])) <|
    .step (EchoReceive.ordinary who rfl
      (show Full.perform f flag (.Break 0) = .ok {data := flag} from rfl)) (.done _)
  have eq : t = flag := congrArg (fun x => x.calls.live.store) (deterministic run trace)
  rw [eq]
  have kept : out.tickets ⊆ s.tickets := by
    have same : out.tickets = (EchoReceive.space s u).tickets := done.tickets
    rw [same]
    exact retained
  exact retained.trans (retained.trans kept)

theorem Bridge.nonpositive (point : Bridge p f frame sender b next sp inner)
    (active : m.live.fid = 7) (views : m.live.views = [])
    (input : EchoStart.Round s fd bs u n) (open33 : available s 33 = true)
    (tickets : clear s 33 none = true) (room : n < 1000000) (space : u < 4096)
    (w : Effects.World) (rs : Machine.Tape obs)
    (no : (rs 0 (EchoReceive.site fd bs u)).val.status ≤ 0) :
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    0 < a.call.n ∧
    prepare p f (EchoReceive.space (EchoStart.tested s u n) u) EchoReceive.kind = some a ∧
    ∃ t, Trace p (EchoStart.roundOps b.loop.breakSpan u ++ EchoReceive.path next true)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩
      ⟨Machine.put m t,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      EchoReceive.Result fd bs u r t ∧ Closing s t := by
  have who := point.caller active views
  obtain ⟨first,ready,_⟩ :=
    EchoStart.enter (w := w) (rs := rs) who point.worker.writable input room b.loop.breakSpan
  obtain ⟨out,last,result⟩ := EchoReceive.execute who ready.toInputsOK next w rs
  rw [decide_eq_true no] at last
  have kept : out.tickets ⊆ s.tickets :=
    (exitTickets who ready.toInputsOK w rs no last).trans
      (retained.trans (retained.trans (retained.trans retained)))
  have trace := EchoStart.follow first last
  have same : Calls.Same 33 s out := point.stopFrame trace (.inr (by decide))
  refine ⟨?_,EchoReceive.checked who.types ready.toInputsOK,out,trace,result,
    result.free,same.1,fun _ h => (point.stopFrame trace (.inl h)).2,
    fun _ h => (point.stopFrame trace (.inr h)).2,?_,?_,kept⟩
  · change 0 < 4096 - u
    omega
  · unfold available
    rw [same.2]
    exact open33
  · exact List.all_eq_true.mpr fun x mem => List.all_eq_true.mp tickets x (kept mem)

#print axioms Bridge.nonpositive
#print axioms Bridge.round33
#print axioms Bridge.stopFrame
end Makoto.S1.Raw.Full.Goal.EchoHandoff
