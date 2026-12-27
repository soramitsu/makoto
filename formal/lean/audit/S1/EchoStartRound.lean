import EchoStartOps

/-! Execute a head and its admitted body prefix at any visit. The store
    may contain earlier results and unrelated range tickets. -/

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Round (s : Store) (fd : Int) (bs : Host.Bytes) (u n : Nat) : Prop extends
    InputsOK s fd bs u where
  rounds : s.locals[6]? = some (number n .U64)
  bound : n ≤ 1000000

variable {p : Schema.Program} {f : Func} {s : Store} {fd : Int} {bs : Host.Bytes}
    {u n i : Nat} {m : Calls.State} {obs : Machine.Obs}
    {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}

theorem preserve (h : InputsOK s fd bs u) (low : 6 ≤ i) (high : i < 11)
    (free : v.owners = []) : InputsOK (put s i v) fd bs u := by
  refine ⟨h.toFree.put i free,(putOther (by omega : i ≠ 0)).trans h.socket,h.signed,
    (putOther (by omega : i ≠ 4)).trans h.array,(putOther (by omega : i ≠ 5)).trans h.used,
    h.ready,?_,?_⟩
  · unfold available
    rw [putOther (by omega : i ≠ 11)]
    exact h.slot
  · exact List.all_eq_true.mpr fun _ mem =>
      List.all_eq_true.mp h.tickets _ (List.mem_filter.mp mem).1

def guarded (s : Store) (n : Nat) := put s 7 (bit (decide (n < 1000000)))
def bumped (s : Store) (n : Nat) := put (guarded s n) 8 (number (n+1 : Nat) .U64)
def counted (s : Store) (n : Nat) := put (bumped s n) 6 (number (n+1 : Nat) .U64)
def tested (s : Store) (u n : Nat) := put (counted s n) 9 (bit (decide (u = 4096)))

def roundOps (sp : Span) (u : Nat) : List (Nat × StmtKind × Advice) :=
  [(5,.Let 8 addOne,{}),(6,.Assign ⟨6,[]⟩ (.Copy 8),{}),(7,.Let 9 full,{}),
   (8,test sp,{condition := decide (u = 4096)})]

theorem head (who : Caller p f m) (ready : Round s fd bs u n) :
    let old : Machine.Memory obs := ⟨Machine.put m s,w,rs⟩
    let new : Machine.Memory obs := ⟨Machine.put m (guarded s n),w,rs⟩
    Machine.perform p old (.Let 7 check) = .ok {data := new} ∧
    (Machine.engine obs).branch new (.Copy 7) =
      .ok {data := new,advice := {condition := decide (n < 1000000)}} ∧
    Round (guarded s n) fd bs u n := by
  refine ⟨ordinary who rfl (lt f ready.toFree ready.rounds),?_,
    preserve ready.toInputsOK (by decide) (by decide) (EchoReceive.bitFree _),
    (putOther (by decide : 7 ≠ 6)).trans ready.rounds,ready.bound⟩
  have read : branch (guarded s n) (.Copy 7) =
      .ok {data := guarded s n,advice := {condition := decide (n < 1000000)}} := by
    have here : (guarded s n).locals[7]? = some (bit (decide (n < 1000000))) :=
      putAt ready.toFree (by decide) _
    rw [branch,EchoReceive.copy here (bitLive ..) (bitFree ..)]
    rfl
  simp only [Machine.engine,Calls.branch,Machine.put,Calls.moved,List.all_nil,require,
    ite_true,bind,Except.bind,read]
  rfl

theorem enter (who : Caller p f m) (writable : Calls.writable f 6 = true)
    (ready : Round s fd bs u n) (yes : n < 1000000) (sp : Span) :
    Trace p (roundOps sp u) ⟨Machine.put m (guarded s n),w,rs⟩
      ⟨Machine.put m (tested s u n),w,rs⟩ ∧
    Round (tested s u n) fd bs u (n+1) ∧
    1000000 - (n+1) < 1000000 - n := by
  have h7 : InputsOK (guarded s n) fd bs u :=
    preserve ready.toInputsOK (by decide) (by decide) (EchoReceive.bitFree _)
  have h8 : InputsOK (bumped s n) fd bs u :=
    preserve h7 (by decide) (by decide) (numberFree ..)
  have h6 : InputsOK (counted s n) fd bs u :=
    preserve h8 (by decide) (by decide) (numberFree ..)
  have h9 : InputsOK (tested s u n) fd bs u :=
    preserve h6 (by decide) (by decide) (EchoReceive.bitFree _)
  have slot : (guarded s n).locals[6]? = some (number n .U64) :=
    (putOther (by decide : 7 ≠ 6)).trans ready.rounds
  have incr : (bumped s n).locals[8]? = some (number (n+1 : Nat) .U64) :=
    putAt h7.toFree (by decide) _
  have current : (counted s n).locals[6]? = some (number (n+1 : Nat) .U64) :=
    putAt h8.toFree (by decide) _
  have flag : (tested s u n).locals[9]? = some (bit (decide (u = 4096))) :=
    putAt h6.toFree (by decide) _
  refine ⟨?_,⟨h9,(putOther (by decide : 9 ≠ 6)).trans current,yes⟩,by omega⟩
  exact .step (ordinary who rfl (increment f h7.toFree slot yes)) <|
    .step (assignRounds who writable h8.toFree incr) <|
    .step (ordinary who rfl (filled f h6.toFree h6.used)) <|
    .step (ordinary who rfl (branchBit f flag sp)) (.done _)

theorem follow {a b : List (Nat × StmtKind × Advice)} {x y z : Machine.Memory obs}
    (first : Trace p a x y) (second : Trace p b y z) : Trace p (a++b) x z := by
  induction first with
  | done => exact second
  | step run _ ih => exact .step run (ih second)

theorem filledBreak (who : Caller p f m) (writable : Calls.writable f 6 = true)
    (ready : Round s fd bs 4096 n) (yes : n < 1000000) (sp : Span) :
    Trace p (roundOps sp 4096 ++ [(9,.Break 0,({} : Advice))]) ⟨Machine.put m (guarded s n),w,rs⟩
      ⟨Machine.put m (tested s 4096 n),w,rs⟩ ∧
    Round (tested s 4096 n) fd bs 4096 (n+1) := by
  obtain ⟨path,stop,_⟩ := enter (rs := rs) (w := w) who writable ready yes sp
  exact ⟨follow path (.step (ordinary who rfl (by rfl)) (.done _)),stop⟩

theorem receive (who : Caller p f m) (writable : Calls.writable f 6 = true)
    (ready : Round s fd bs u n) (yes : n < 1000000) (room : u < 4096) (sp next : Span)
    (w : Effects.World) (rs : Machine.Tape obs) :
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    0 < a.call.n ∧ Round (tested s u n) fd bs u (n+1) ∧
    ∃ out, Trace p (roundOps sp u ++ path next (decide (r.status ≤ 0)))
      ⟨Machine.put m (guarded s n),w,rs⟩
      ⟨Machine.put m out,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      EchoReceive.Result fd bs u r out := by
  obtain ⟨prefixRun,valid,_⟩ := enter (rs := rs) (w := w) who writable ready yes sp
  obtain ⟨out,suffixRun,result⟩ := execute who valid.toInputsOK next w rs
  exact ⟨by rw [EchoReceive.count]; omega,valid,out,follow prefixRun suffixRun,result⟩

#print axioms head
#print axioms enter
#print axioms filledBreak
#print axioms receive
end Makoto.S1.Raw.Full.Goal.EchoStart
