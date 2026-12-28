import EchoManyRegistry

/-! Between two granted spawns use the actual caller's guard, admitted
    accept, successful branch, and counter increment. A positive descriptor
    is inserted before the remaining worker tape at each accept boundary. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
open Schema Raw Full Goal Capture Tasks Tasks.Rights
open Single (cells worker parent sender fuel)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open EchoParent
open EchoReceive (Trace put putOther bitLive numberLive)

def initialParent (listener : Int) (cap : Nat) : Store :=
  let s := put Single.blank 3 (number cap .U64)
  let s := put s 5 (number listener .I64)
  let s := put s 21 (number 1 .U64)
  put s 22 (number 0 .U64)

structure Waiting (s : Store) (listener : Int) (cap n : Nat) : Prop where
  poll : Poll s listener cap 1 n
  late : Listener.Late s

theorem waiting {listener : Int} (pos : 0 ≤ listener) (typed : Data.inRange .I64 listener = true)
    (cap : Nat) : Waiting (initialParent listener cap) listener cap 0 := by
  have clean : Clean Single.blank := by
    refine ⟨⟨by decide,?_⟩,by decide,rfl⟩
    intro i v found
    have mem : v ∈ List.replicate 50 Full.empty := List.mem_of_getElem? (i := i) found
    simp at mem
    subst v
    simp [Full.empty,Full.Value.owners,Full.Kind.owns]
  have h : Clean (initialParent listener cap) :=
    (((clean.write 3 (EchoReceive.numberFree ..)).write 5 (EchoReceive.numberFree ..)).write 21
      (EchoReceive.numberFree ..)).write 22 (EchoReceive.numberFree ..)
  exact ⟨⟨h,pos,typed,rfl,rfl,rfl,rfl,by decide,rfl⟩,by exact Nat.lt_succ_of_le (by decide : 47 ≤ 49),rfl⟩

def Descriptor (fd : Int) := 1 ≤ fd ∧ fd ≤ 9223372036854775807

theorem admissible {fd : Int} (good : Descriptor fd) (listener : Int) (obs : Machine.Obs) :
    Host.Admitted obs (acceptSite listener).call (acceptSite listener).initial ⟨fd,[]⟩ := by
  refine ⟨⟨?_,.inr good.1⟩,?_,?_,?_⟩
  · change -9223372036854775808 ≤ fd ∧ fd ≤ 9223372036854775807
    exact ⟨Int.le_trans (by decide) good.1,good.2⟩
  · rw [if_pos]
    · rfl
    · exact ⟨by exact Int.le_refl 0,by exact Int.le_refl 0,by exact Int.le_refl 0⟩
  · intro bad; cases bad
  · intro bad; cases bad

theorem countStep {n : Nat} (lt : n < EchoCounter.ceiling) : plus n = ((n+1 : Nat) : Int) := by
  rw [Int.natCast_add,Int.natCast_one]
  apply wrapSame (sg := false) (w := 64)
  change 0 ≤ (n:Int) + 1 ∧ (n:Int) + 1 < 18446744073709551616
  unfold EchoCounter.ceiling at lt
  omega

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s : Store}
    {obs : Machine.Obs} {listener fd : Int} {cap n : Nat} {fa : FailureSpans}
    {setup : SetupSpans} {sp : Spans}

private theorem guard (who : Caller p f m) (h : Waiting s listener cap n) (room : n < cap)
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (testPath a cap n) (EchoParent.action m s w rs) (EchoParent.action m t w rs) ∧
        Waiting t listener cap n ∧ t.locals[24]? = some (bit false) := by
  have nz : (cap : Int) ≠ 0 := by omega
  have go : decide ((cap : Int) ≤ n) = false := by simp; omega
  let t23 := put s 23 (bit (decide ((cap : Int) ≠ 0)))
  let t25 := put t23 25 (bit (decide ((cap : Int) ≤ n)))
  let t24 := put t25 24 (bit (decide ((cap : Int) ≤ n)))
  have c23 : Clean t23 := h.poll.toClean.write _ (EchoReceive.bitFree ..)
  have c25 : Clean t25 := c23.write _ (EchoReceive.bitFree ..)
  have s23 : t23.locals[23]? = some (bit (decide ((cap : Int) ≠ 0))) := h.poll.toClean.atSlot (by decide) _
  have s25 : t25.locals[25]? = some (bit (decide ((cap : Int) ≤ n))) := c23.atSlot (by decide) _
  have s24 : t24.locals[24]? = some (bit (decide ((cap : Int) ≤ n))) := c25.atSlot (by decide) _
  have cmp : compute s (testZero .Ne) = .ok (bit (decide ((cap : Int) ≠ 0)),s) :=
    zeroTest h.poll.limit false
  have read : compute t23 (.Binary .Ge (.Copy 22) (.Copy 3)) =
      .ok (bit (decide ((cap : Int) ≤ n)),t23) := geTest
    ((putOther (by decide : 23 ≠ 3)).trans h.poll.limit)
    ((putOther (by decide : 23 ≠ 22)).trans h.poll.count)
  have stable := h.poll.unchanged (c25.write 24 (EchoReceive.bitFree (decide ((cap : Int) ≤ n))))
    (fun i l => (putOther (by omega : 24 ≠ i)).trans
      ((putOther (by omega : 25 ≠ i)).trans (putOther (by omega : 23 ≠ i))))
  refine ⟨t24,?_,⟨stable,by simpa [Listener.Late,t24,t25,t23,available,put] using h.late⟩,
    s24.trans (by rw [go])⟩
  unfold testPath
  rw [if_neg nz,show stops cap n = decide ((cap:Int) ≤ n) from if_neg nz,if_neg (by simpa using room)]
  exact .step (bindStep who h.poll.toClean (by decide) cmp (bitLive ..)) <|
    .step (branchStep who s23 _ _) <|
    .step (bindStep who c23 (by decide : 25 ≤ 30) read (bitLive ..)) <|
    .step (useStep who c25 (by decide : 24 ≤ 30) s25 (bitLive ..)) <|
    .step (branchStep who s24 _ _) (.done _)

def afterAccept (listener : Int) (w : IOState obs) : IOState obs :=
  ⟨Host.charge (acceptSite listener).call.op w.world,w.tape⟩

def Accepted (p : Schema.Program) (f : Func) (m : Calls.State) (a : Spans) (s up : Store)
    (listener fd : Int) (cap n : Nat) (w : IOState obs) : Prop :=
  ∃ (tape : Machine.Tape obs) (t u : Store), (tape 0 (acceptSite listener)).val = (⟨fd,[]⟩ : Host.Reply) ∧
    Machine.tail tape = w.tape ∧
    Trace p (testPath a cap n) (EchoParent.action m s w.world tape) (EchoParent.action m t w.world tape) ∧
    t.locals[24]? = some (bit false) ∧
    Trace p (replyPath a fd) (EchoParent.action m t w.world tape)
      (EchoParent.action m u (afterAccept listener w).world w.tape) ∧
    u.locals[27]? = some (number fd .I64) ∧ EchoCounter.Accepted.tick f u = .ok up ∧
    Waiting up listener cap (n+1) ∧ Fork p cells fd 1 up

theorem acceptOne (entry : EchoParent.Site p f fa setup sp) (who : Caller p f m)
    (h : Waiting s listener cap n) (room : n < cap) (bound : cap ≤ EchoCounter.ceiling)
    (socket : Descriptor fd) (w : IOState obs) :
    ∃ up, Accepted p f m sp s up listener fd cap n w := by
  obtain ⟨tape,reply,rest⟩ := Machine.extend (admissible socket listener obs) w.tape
  obtain ⟨t,trace,ready,tested⟩ := guard who h room sp w.world tape
  let site := acceptSite listener
  have eq : status tape site = fd := congrArg Host.Reply.status reply
  let t26 := put t 26 (number fd .I64)
  let t27 := put t26 27 (number fd .I64)
  let t28 := put t27 28 (bit (decide (fd < 0)))
  have h26 : Clean t26 := ready.poll.toClean.write _ (EchoReceive.numberFree ..)
  have h27 : Clean t27 := h26.write _ (EchoReceive.numberFree ..)
  have h28 : Clean t28 := h27.write _ (EchoReceive.bitFree ..)
  have slot26 : t26.locals[26]? = some (number fd .I64) := ready.poll.toClean.atSlot (by decide) _
  have slot27 : t27.locals[27]? = some (number fd .I64) := h26.atSlot (by decide) _
  have slot28 : t28.locals[28]? = some (bit (decide (fd < 0))) := h27.atSlot (by decide) _
  have prep := acceptReady entry.accept ready.poll.listener ready.poll.signed ready.poll.openSlot ready.poll.tickets
  have called := hostStep who prep rfl ready.poll.tickets w.world tape
  change Machine.perform p (EchoParent.action m t w.world tape) acceptOp =
    .ok {data := EchoParent.action m (put t 26 (number (status tape site) .I64)) (Host.charge site.call.op w.world) (Machine.tail tape)} at called
  rw [eq,rest] at called
  have keep (i : Nat) (l : i ≤ 22) : t28.locals[i]? = t.locals[i]? :=
    (putOther (by omega : 28 ≠ i)).trans
      ((putOther (by omega : 27 ≠ i)).trans (putOther (by omega : 26 ≠ i)))
  have avail : available t28 26 = true := by
    unfold available t28 t27
    rw [putOther (by decide : 28 ≠ 26),putOther (by decide : 27 ≠ 26),slot26]
    rfl
  have before : Poll t28 listener cap 1 n :=
    ⟨h28,ready.poll.positive,ready.poll.signed,(keep 3 (by decide)).trans ready.poll.limit,
      (keep 5 (by decide)).trans ready.poll.listener,(keep 21 (by decide)).trans ready.poll.parent,
      (keep 22 (by decide)).trans ready.poll.count,ready.poll.bound,avail⟩
  have here : t28.locals[27]? = some (number fd .I64) := (putOther (by decide : 28 ≠ 27)).trans slot27
  have less := Nat.lt_of_lt_of_le room bound
  obtain ⟨up,tick,poll,arrived,same⟩ := toFork entry.count before (Nat.le_of_lt less) here
  rw [EchoCounter.increment,if_pos less] at poll
  have late : Listener.Late t28 := by
    simpa [Listener.Late,t28,t27,t26,available,put] using ready.late
  have size : 47 < up.locals.length := by
    have present := (same 47 (by decide) (by decide) (by decide)).trans (List.getElem?_eq_getElem late.1)
    exact (List.getElem?_eq_some_iff.mp present).choose
  have free : available up 44 = true := by
    unfold available
    rw [same 44 (by decide) (by decide) (by decide)]
    exact late.2
  have typed : Data.inRange .I64 fd = true := eq ▸ signed tape site
  have pos : 0 ≤ fd := Int.le_trans (by decide) socket.1
  have fork : Fork p cells fd 1 up :=
    ⟨arrived,poll.parent,pos,typed,by decide,parentReady entry.shared cells typed (by decide)⟩
  refine ⟨up,tape,t,t28,reply,rest,trace,tested,?_,here,tick,⟨poll,size,free⟩,fork⟩
  unfold replyPath
  rw [if_neg (Int.not_lt.mpr pos)]
  exact .step called <|
    .step (useStep who h26 (by decide) slot26 (numberLive ..)) <|
    .step (bindStep who h27 (by decide) (negativeTest slot27) (bitLive ..)) <|
    .step (branchStep who slot28 _ _) (.done _)

#print axioms acceptOne
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
