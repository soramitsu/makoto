import HostMixedShutdownShiftStack

/-! Recover the actual unsigned subtraction, zero index and exact
    successor from the assignments. The addition and assignment
    are consecutive and the increment is bounded by the suffix. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

theorem remaining {k : Nat} (old : s.locals[2]? = some (number n .Usize))
    (count : s.locals[1]? = some (number k .Usize))
    (bound : n ≤ bytes) (valid : k ≤ n) :
    compute s (.Binary .Sub (.Copy 2) (.Copy 1)) = .ok (number (n-k : Nat) .Usize,s) := by
  have fit : Full.Fits false 64 (↑(n-k : Nat)) := by
    simp only [Full.Fits,Bool.false_eq_true,if_false]
    unfold bytes at bound
    omega
  have ar : Full.arith false 64 .Sub n k = .ok (↑(n-k : Nat)) := by
    rw [Full.arith,Full.exact,show (n:Int) - k = ↑(n-k : Nat) by omega,if_pos fit]
  have result : Full.binary .Sub (number n .Usize) (number k .Usize) =
      .ok (number (n-k : Nat) .Usize) := by
    change (do return number (← arith false 64 .Sub n k) .Usize : X Full.Value) = _
    rw [ar]
    rfl
  rw [compute]
  simp only [must,bind,Except.bind,result,
    EchoReceive.copy old (EchoReceive.numberLive ..) (EchoReceive.numberFree ..),
    EchoReceive.copy count (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  rfl

theorem copied {num : Nat} (slot : s.locals[i]? = some (number num .Usize)) :
    compute s (.Use (.Copy i)) = .ok (number num .Usize,s) := by
  rw [compute,EchoReceive.copy slot (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  rfl

theorem Facts.step (prior : Facts f h x s) (rule : Rule x k y)
    (hit : Calls.inside f s k = .ok d) : Facts f h y d.data := by
  cases rule with
  | init =>
    cases prior with
    | start one two inside cap =>
      have value : compute s (.Use (.Const (.Int "0" .Usize))) = .ok (number 0 .Usize,s) := by
        have c : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
        rw [compute,c]
        rfl
      obtain ⟨slot,rest⟩ := Guards.write (f := f) (flag := 3) hit value
      exact .init ((rest 1 (by decide)).trans one) ((rest 2 (by decide)).trans two) inside cap slot
  | diff =>
    cases prior with
    | init one two inside cap base =>
      obtain ⟨left,rest⟩ := Guards.write (f := f) (flag := 4) hit (remaining two one cap inside)
      exact .diff ((rest 3 (by decide)).trans base) left (by omega)
  | size =>
    cases prior with
    | diff base left cap =>
      obtain ⟨slot,rest⟩ := Guards.write (f := f) (flag := 5) hit (copied left)
      exact .size ((rest 3 (by decide)).trans base) slot cap
  | count =>
    cases prior with
    | size base left cap =>
      have init : s.locals[3]? = some (number (0:Nat) .Usize) := base
      obtain ⟨slot,rest⟩ := Guards.write (f := f) (flag := 6) hit (copied init)
      exact .zero ⟨slot,(rest 5 (by decide)).trans left,cap⟩
  | test =>
    cases prior with
    | ready slots next =>
      exact .test (slots.keep (k := ShiftLoop.compare) (by decide) hit) next
        (Guards.shift (f := f) slots.count slots.requested hit)
  | sum =>
    cases prior with
    | body slots past inside => exact .sum slots past inside hit
  | write =>
    cases prior with
    | sum slots past inside inc =>
      obtain ⟨slot,left,next⟩ := Guards.shiftStep slots.count slots.requested slots.cap inside inc hit
      obtain ⟨more,watch⟩ := past
      exact .ready ⟨slot,left,slots.cap⟩ ⟨_,more,watch,next⟩
  | keep allowed ok => exact prior.keep allowed ok hit

#print axioms remaining
#print axioms copied
#print axioms Facts.step

/-- Successful linear instructions can only advance the current statement. -/
theorem plain (ok : linear k = true) :
    localOp k = true ∧ locking ⟨k,i,sp⟩ = false ∧
    ((act source b c (plan p a ⟨k,i,sp⟩)).status = .running → plan p a ⟨k,i,sp⟩ = .next) := by
  cases k <;> try contradiction
  all_goals refine ⟨rfl,rfl,?_⟩
  all_goals simp only [plan,atom]
  all_goals repeat' split
  all_goals intro; first | contradiction | rfl

theorem linearStep (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .block (⟨k,i,sp⟩::xs)::tail)
    (flat : linear k = true) (rule : Rule x k y)
    (rest : Stack y (.block xs::tail)) (facts : Facts f h x m.calls.live.store) :
    Future p f v u r := by
  have ok := plain (p := p) (a := a) (i := i) (sp := sp) (b := b) (c := line c xs tail) flat
  obtain ⟨op,go,state,seen⟩ := move.command atOp ok.2.1
  obtain ⟨id,d,exec,same⟩ := localStep slot ok.1 op
  rw [ok.2.2 go] at state seen
  change line c xs tail = v at state
  change r = h at seen
  subst v r
  refine arrive slot old id ?_ ?_ rest ?_
  · rfl
  · rfl
  rw [same]
  exact facts.step rule exec

theorem push (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    {head : Block} {inv : List Clause} {dec : List Schema.Spec} {unroll : Bool}
    (atOp : c.live.stack =
      .block (⟨.While head (.Copy 7) inv dec body unroll,4,sp⟩::xs)::tail)
    (test : Flow .ready head .test) (iter : Flow .body body .ready)
    (rest : Stack .done (.block xs::tail)) (facts : Facts f h .zero m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨op,_,state,seen⟩ := move.command atOp rfl
  obtain ⟨id,d,exec,same⟩ := localStep (kind := .While head (.Copy 7) inv dec body unroll) slot rfl op
  let loop : Loop := ⟨4,head,.Copy 7,inv,dec,body⟩
  have ok : LoopOK loop := ⟨rfl,rfl,test,iter⟩
  rw [← state,seen]
  refine arrive slot old id ?_ ?_ (.top (first := true) ok rest) ?_
  · rfl
  · rfl
  rw [same]
  cases facts with
  | zero slots =>
    exact .ready (slots.keep (by simp [apart,Calls.touched]) exec)
      ⟨.fresh 6 4,h.here,rfl,by simp [Previous.next,slots.cap]⟩

#print axioms plain
#print axioms linearStep
#print axioms push

/-- The guard observes both counters from the actual store. -/
theorem observed (facts : Facts f h .test m.calls.live.store) :
    ∃ n len prev rest, Slots m.calls.live.store n len ∧ h.here = prev::rest ∧
      prev.next (.shift n len) = true ∧ read m.calls.live.store 6 4 (.Copy 7) = some (.shift n len) := by
  cases facts with
  | test slots next found =>
    obtain ⟨prev,rest,top,progress⟩ := next
    exact ⟨_,_,prev,rest,slots,top,progress,found⟩

theorem head (move : Event p g b c m h a v u r)
    (slot : p.fns[m.calls.live.fid]? = some f) (old : Below c)
    (atOp : c.live.stack = .loop l .head false::tail)
    (ok : LoopOK l) (rest : Stack .done tail) (facts : Facts f h .test m.calls.live.store) :
    Future p f v u r := by
  obtain ⟨actor,hit,go,state,seen⟩ := move
  simp only [atOp,effectAt,ok.flag] at hit
  obtain ⟨id,same⟩ := branchStep hit
  simp only [Raw.step,dispatch,atOp,phaseStep] at go state
  split at go
  · contradiction
  rename_i pass
  rw [if_neg pass] at state
  split at state
  · rename_i yes
    obtain ⟨n,len,prev,more,slots,top,progress,found⟩ := observed facts
    simp only [Watch.check,atOp,actor,ok.flag,ok.site,yes,top,found,progress,guard,ite_true,
      Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at seen
    rw [← state,← seen]
    refine arrive slot old id ?_ ?_ (.next ok.iter (.body ok rest)) ?_
    · rfl
    · rfl
    rw [same]
    refine .body slots ⟨more,by simp [Watch.take,top]⟩ ?_
    obtain ⟨flag,cond,place,_⟩ := readBack found
    cases cond
    rw [Guards.branch place] at hit
    cases hit
    exact of_decide_eq_true yes
  rw [← state]
  refine arrive slot old id ?_ ?_ rest .done <;> rfl

#print axioms observed
#print axioms head
end Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
