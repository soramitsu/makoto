import EchoWritebackLoan

/-! Connect the data steps at sites 36–43 and 45–46 through the actual
    loan, the existing standalone shift execution and caller restoration
    at site 44. The two machine traces use the sender's remaining tape. -/
namespace Makoto.S1.Raw.Full.Goal.EchoWriteback
open Schema HostLive EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

structure Moved (p : Schema.Program) (g : Func) (up : Calls.Act) (input : Calls.Oracle)
    (s : Store) (xs ys : List Int) (u k : Nat) : Prop where
  arguments : Calls.lend p (Calls.elems p g) s 0 g.params shiftArgs =
    some (EchoShiftInput.args xs k u,[],back,holes s xs.length)
  invoked : ∃ b fuel out,
    Calls.enter p 6 (EchoShiftInput.args xs k u) b fuel input = .success out ∧
    Calls.Ensures p 6 (EchoShiftInput.args xs k u) b fuel out input ∧
    out.value = Full.unit ∧ Calls.collect [] back out.memory.live.store =
      some ([(some ⟨4,[]⟩,EchoParse.input ys)],put out.memory.live.store 0 Full.empty) ∧
    Calls.resume {up with store := holes s xs.length} none [(some ⟨4,[]⟩,EchoParse.input ys)]
      out.value = some (finish s ys)
  ready : EchoBuffer.Ready ys (u-k)
  suffix : EchoBuffer.view ys (u-k) = (EchoBuffer.view xs u).drop k

structure Done (s out : Store) (ys : List Int) (u k acc : Nat) : Prop extends Slots out where
  array : out.locals[4]? = some (EchoParse.input ys)
  used : out.locals[5]? = some (number (u-k : Nat) .Usize)
  counter : out.locals[17]? = some (number (acc+k : Nat) .U64)
  running : out.locals[18]? = some (bit false)
  left : u-k + (acc+k) = u + acc
  checked : u-k + (acc+k) ≤ 4096
  before : ∀ i, i < 17 → i ≠ 4 → i ≠ 5 → out.locals[i]? = s.locals[i]?

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
  {xs ys : List Int} {u k sent acc : Nat} {obs : Machine.Obs}

theorem advance (who : Caller p f m) (access : Access f) (callee : Target p g)
    (h : Entry s xs u k k acc) (next : Counted s t xs u k k acc)
    (ready : EchoBuffer.Ready xs u) (shift : EchoBuffer.Shift p m.input xs u k ys)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Moved p g m.live m.input t xs ys u k ∧
      ∃ out, Trace p usedPath ⟨Machine.put m (finish t ys),w,rs⟩ ⟨Machine.put m out,w,rs⟩ ∧
        Done s out ys u k acc := by
  obtain ⟨budget,fuel,out,ran,⟨unit,returned,ok,retained⟩,post⟩ := shift
  have size := ready.sized.trans ok.sized.symm
  refine ⟨⟨borrow callee next.toSlots next.array next.used next.frame,?_,ok,retained⟩,?_⟩
  · refine ⟨budget,fuel,out,ran,post,unit,collectAll returned,?_⟩
    rw [unit,size]
    exact resume next.toSlots m.live who.views ys
  obtain ⟨hs,array,same⟩ := finished next.toSlots ys
  have used := (same 5 (by decide)).trans next.used
  have frame := (same 23 (by decide)).trans next.frame
  obtain ⟨v,run,hv,rem,other⟩ := decrement who access hs used frame h.inside ready.fits w rs
  have keep (i : Nat) (lt : i < 32) (a : i ≠ 4) (b : i ≠ 5) : v.locals[i]? = t.locals[i]? :=
    (other i b (by omega)).trans (same i a)
  have le := h.inside
  have bound := h.bound
  refine ⟨v,run,hv,(other 4 (by decide) (by decide)).trans array,rem,
    (keep 17 (by decide) (by decide) (by decide)).trans next.total,?_,by omega,by omega,?_⟩
  · rw [keep 18 (by decide) (by decide) (by decide)]
    simpa using next.stopped
  · intro i lt ne4 ne5
    exact (keep i (by omega) ne4 ne5).trans (next.before i lt)

theorem execute (who : Caller p f m) (access : Access f) (callee : Target p g)
    (shifts : EchoTyped.Shifts p) (ready : EchoBuffer.Ready xs u)
    (h : Entry s xs u k sent acc) (a b : Span) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (countPath a b (decide (sent < k))) ⟨Machine.put m s,w,rs⟩ ⟨Machine.put m t,w,rs⟩ ∧
      Counted s t xs u k sent acc ∧
      ((sent < k ∧ t.locals[18]? = some (bit true)) ∨
       (sent = k ∧ ∃ ys, Moved p g m.live m.input t xs ys u k ∧
        ∃ out, Trace p usedPath ⟨Machine.put m (finish t ys),w,rs⟩ ⟨Machine.put m out,w,rs⟩ ∧
          Done s out ys u k acc)) := by
  obtain ⟨t,run,next⟩ := count who access h a b w rs
  refine ⟨t,run,next,?_⟩
  rcases Nat.lt_or_eq_of_le h.pending with shorter | rfl
  · exact .inl ⟨shorter,by simpa [shorter] using next.stopped⟩
  obtain ⟨ys,step,_⟩ := EchoBuffer.shiftRun ready shifts h.inside m.input
  exact .inr ⟨rfl,ys,advance who access callee h next ready step w rs⟩

#print axioms advance
#print axioms execute
end Makoto.S1.Raw.Full.Goal.EchoWriteback
