import EchoFrameCallOpen

/-! The branch decisions depend on the actual value restored by frame.
    Neither early exit prepares a progress record or opens a sender. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameCall
open Schema HostLive
open EchoReceive (Free put putOther Caller Trace copy)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
  {fd : Int} {xs : List Int} {u k i : Nat} {v : Full.Value} {obs : Machine.Obs}
  {rs : Machine.Tape obs} {w : Effects.World}

open HostLive.StaticFlow

structure Spans where
  short : Schema.Span
  stop : Schema.Span
  exit : Schema.Span

def shortArm (a : Spans) : Block := [⟨.Break 0,29,a.short⟩]
def longArm (a : Spans) : Block :=
  [⟨.Assign ⟨18,[]⟩ (.Const (.Bool true)),32,a.stop⟩,⟨.Break 0,33,a.exit⟩]

def record : Schema.Rvalue := .Struct 0
  [.Const (.Int "0" .Usize),.Const (.Int "0" .Usize),.Const (.Int "0" .I64)]
def small : Schema.Rvalue := .Binary .Eq (.Copy 23) (.Const (.Int "0" .Usize))
def long : Schema.Rvalue := .Binary .Eq (.Copy 23) (.Const (.Int "18446744073709551615" .Usize))

def path (a : Spans) (k : Nat) : List (Nat × StmtKind × Advice) :=
  [(26,.Let 23 (.Use (.Copy 22)),({} : Advice)),(27,.Let 24 small,({} : Advice)),
   (28,.If (.Copy 24) (shortArm a) [],{condition := decide (k = 0)})] ++
  if k = 0 then [(29,.Break 0,({} : Advice))] else
    [(30,.Let 25 long,({} : Advice)),
     (31,.If (.Copy 25) (longArm a) [],{condition := decide (k = EchoBuffer.overflow)})] ++
    if k = EchoBuffer.overflow then
      [(32,.Assign ⟨18,[]⟩ (.Const (.Bool true)),({} : Advice)),(33,.Break 0,({} : Advice))]
    else [(34,.Let 26 record,({} : Advice))]

structure Chosen (s t : Store) (k : Nat) : Prop extends Clear t where
  keep : ∀ l, l < 18 → t.locals[l]? = s.locals[l]?
  stopped : t.locals[18]? = some (bit (decide (k = EchoBuffer.overflow)))
  length : t.locals[23]? = some (number k .Usize)
  progress : k ≠ 0 → k ≠ EchoBuffer.overflow → t.locals[26]? = some EchoSend.fresh
  untouched : k = 0 ∨ k = EchoBuffer.overflow → t.locals[26]? = s.locals[26]?

theorem equalStep {rhs : Nat} {digits : String} (who : Caller p f m) (h : Clear s)
    (idx : i ≤ 32) (value : s.locals[23]? = some (number k .Usize))
    (c : readOperand s (.Const (.Int digits .Usize)) = some (number rhs .Usize,s)) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩
      (.Let i (.Binary .Eq (.Copy 23) (.Const (.Int digits .Usize)))) =
      .ok {data := ⟨Machine.put m (put s i (bit (decide (k = rhs)))),w,rs⟩} := by
  have eq : Full.binary .Eq (number k .Usize) (number rhs .Usize) =
      .ok (bit (decide (k = rhs))) := by
    simp [Full.binary,number,Full.kin,Full.Value.kind,Full.Value.owners,Full.Kind.owns,
      Full.same,Full.sameAll,require,bind,Except.bind,pure,Except.pure]
    by_cases h : k = rhs
    · simp [h]
    · rw [decide_eq_false h,decide_eq_false (by omega : (k : Int) ≠ rhs)]
  refine h.localStep who idx ?_ (EchoReceive.bitLive ..)
  rw [compute,copy value (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,c,eq]
  rfl

theorem branchStep {b : Bool} (who : Caller p f m) (here : s.locals[i]? = some (bit b))
    (yes : Block) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.If (.Copy i) yes []) =
      .ok {data := ⟨Machine.put m s,w,rs⟩,advice := {condition := b}} := by
  apply EchoReceive.ordinary who rfl
  rw [Full.perform,Full.branch,copy here (EchoReceive.bitLive _) (EchoReceive.bitFree _)]
  rfl

theorem branch (who : Caller p f m) (access : Calls.writable f 18 = true)
    (h : Clear s) (alive : s.locals[18]? = some (bit false))
    (got : s.locals[22]? = some (number k .Usize))
    (a : Spans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (path a k) ⟨Machine.put m s,w,rs⟩ ⟨Machine.put m t,w,rs⟩ ∧ Chosen s t k := by
  let t23 := put s 23 (number k .Usize)
  let t24 := put t23 24 (bit (decide (k = 0)))
  have h23 : Clear t23 := h.write _ (EchoReceive.numberFree ..)
  have h24 : Clear t24 := h23.write _ (EchoReceive.bitFree ..)
  have c23 : compute s (.Use (.Copy 22)) = .ok (number k .Usize,s) := by
    rw [compute,copy got (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
    rfl
  have slot23 : t23.locals[23]? = some (number k .Usize) := h.atSlot (by decide) _
  have slot24 : t24.locals[24]? = some (bit (decide (k = 0))) := h23.atSlot (by decide) _
  have c24 : readOperand t23 (.Const (.Int "0" .Usize)) = some (number (0 : Nat) .Usize,t23) := by cbv
  have copy24 : t24.locals[23]? = some (number k .Usize) := (putOther (by decide)).trans slot23
  have same24 (i : Nat) (x : i ≠ 23) (y : i ≠ 24) : t24.locals[i]? = s.locals[i]? := by
    simp [t24,t23,put,Ne.symm x,Ne.symm y]
  have running := (same24 18 (by decide) (by decide)).trans alive
  by_cases zero : k = 0
  · refine ⟨t24,?_,h24,fun i lt => same24 i (by omega) (by omega),?_,copy24,
      fun ne => (ne zero).elim,fun _ => same24 26 (by decide) (by decide)⟩
    · unfold path
      rw [if_pos zero]
      exact .step (h.localStep who (by decide) c23 (EchoReceive.numberLive ..)) <|
        .step (equalStep who h23 (by decide) slot23 c24) <|
        .step (branchStep who slot24 _) <|
        .step (EchoReceive.ordinary who rfl
          (show Full.perform f t24 (.Break 0) = .ok {data := t24} from rfl)) (.done _)
    · rw [decide_eq_false (by unfold EchoBuffer.overflow; omega)]
      exact running
  let t25 := put t24 25 (bit (decide (k = EchoBuffer.overflow)))
  have h25 : Clear t25 := h24.write _ (EchoReceive.bitFree ..)
  have slot25 : t25.locals[25]? = some (bit (decide (k = EchoBuffer.overflow))) :=
    h24.atSlot (by decide) _
  have c25 : readOperand t24 (.Const (.Int "18446744073709551615" .Usize)) =
      some (number EchoBuffer.overflow .Usize,t24) := by
    have literal : "18446744073709551615".toInt? = some (EchoBuffer.overflow : Int) := by
      rw [show "18446744073709551615" = (EchoBuffer.overflow : Int).repr from rfl, Int.toInt?_repr]
    have size : Data.inRange .Usize 18446744073709551615 = true := by decide
    simp [readOperand,constant,literal,size,guard]
  have copy25 : t25.locals[23]? = some (number k .Usize) := (putOther (by decide)).trans copy24
  have same25 (i : Nat) (x : i ≠ 23) (y : i ≠ 24) (z : i ≠ 25) : t25.locals[i]? = s.locals[i]? :=
    (putOther (Ne.symm z)).trans (same24 i x y)
  have sequence {out : Store} (rest : Trace p (if k = EchoBuffer.overflow then
       [(32,.Assign ⟨18,[]⟩ (.Const (.Bool true)),({} : Advice)),(33,.Break 0,({} : Advice))]
       else [(34,.Let 26 record,({} : Advice))]) ⟨Machine.put m t25,w,rs⟩ ⟨Machine.put m out,w,rs⟩) :
      Trace p (path a k) ⟨Machine.put m s,w,rs⟩ ⟨Machine.put m out,w,rs⟩ := by
    unfold path
    rw [if_neg zero]
    exact .step (h.localStep who (by decide) c23 (EchoReceive.numberLive ..)) <|
      .step (equalStep who h23 (by decide) slot23 c24) <|
      .step (branchStep who slot24 _) <|
      .step (equalStep who h24 (by decide) copy24 c25) <| .step (branchStep who slot25 _) rest
  by_cases over : k = EchoBuffer.overflow
  · let stopped := put t25 18 (bit true)
    refine ⟨stopped,sequence ?_,h25.write 18 (EchoReceive.bitFree true),fun i lt =>
      (putOther (by omega : 18 ≠ i)).trans (same25 i (by omega) (by omega) (by omega)),?_,
      (putOther (by decide : 18 ≠ 23)).trans copy25,fun _ ne => (ne over).elim,
      fun _ => (putOther (by decide : 18 ≠ 26)).trans (same25 26 (by decide) (by decide) (by decide))⟩
    · rw [if_pos over]
      have yes : readOperand t25 (.Const (.Bool true)) = some (bit true,t25) := by cbv
      exact .step (EchoWriteback.assignStep who h25 (by decide) access yes (EchoReceive.bitLive _)) <|
        .step (EchoReceive.ordinary who rfl
          (show Full.perform f stopped (.Break 0) = .ok {data := stopped} from rfl)) (.done _)
    · rw [decide_eq_true over]
      exact h25.atSlot (by decide) _
  · refine ⟨put t25 26 EchoSend.fresh,sequence ?_,h25.write _ freshFree,fun i lt =>
      (putOther (by omega : 26 ≠ i)).trans (same25 i (by omega) (by omega) (by omega)),?_,
      (putOther (by decide : 26 ≠ 23)).trans copy25,fun _ _ => h25.atSlot (by decide) _,
      fun bad => (bad.elim zero over).elim⟩
    · rw [if_neg over]
      have fresh : compute t25 record = .ok (EchoSend.fresh,t25) := by cbv
      exact .step (h25.localStep who (by decide) fresh freshLive) (.done _)
    · rw [decide_eq_false over]
      exact (putOther (by decide : 26 ≠ 18)).trans ((putOther (by decide : 25 ≠ 18)).trans running)

#print axioms branch
end Makoto.S1.Raw.Full.Goal.EchoFrameCall
