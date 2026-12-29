import EchoWritebackOps

/-! The sent-byte counter is updated even for a short write.
    A complete write falls through to the shift. A short write sets the
    stop bit and breaks without releasing or shortening the live input. -/
namespace Makoto.S1.Raw.Full.Goal.EchoWriteback
open Schema HostLive EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def failure (a b : Span) : Block :=
  [⟨.Assign ⟨18,[]⟩ (.Const (.Bool true)),42,a⟩,⟨.Break 0,43,b⟩]

def countOps (a b : Span) : List (Nat × StmtKind) :=
  [(36,.Let 28 (.Use (.Copy 27))), (37,.Let 29 (.Cast (.Copy 28) .U64 false)),
   (38,.Let 30 addition), (39,.Assign ⟨17,[]⟩ (.Copy 30)), (40,.Let 31 short),
   (41,.If (.Copy 31) (failure a b) [])]

def countPath (a b : Span) (stops : Bool) : List (Nat × StmtKind × Advice) :=
  ((countOps a b).map fun (n,k) => (n,k,if n == 41 then {condition := stops} else {})) ++
    (if stops then (failure a b).map fun x => (x.site,x.kind,({} : Advice)) else [])

def usedOps : List (Nat × StmtKind) :=
  [(45,.Let 32 subtraction),(46,.Assign ⟨5,[]⟩ (.Copy 32))]

def usedPath : List (Nat × StmtKind × Advice) := usedOps.map fun (n,k) => (n,k,({} : Advice))

structure Entry (s : Store) (xs : List Int) (u k sent acc : Nat) : Prop extends Slots s where
  array : s.locals[4]? = some (EchoParse.input xs)
  used : s.locals[5]? = some (number u .Usize)
  previous : s.locals[17]? = some (number acc .U64)
  running : s.locals[18]? = some (bit false)
  frame : s.locals[23]? = some (number k .Usize)
  result : s.locals[27]? = some (number sent .Usize)
  pending : sent ≤ k
  inside : k ≤ u
  bound : u + acc ≤ 4096

structure Counted (s t : Store) (xs : List Int) (u k sent acc : Nat) : Prop extends Slots t where
  array : t.locals[4]? = some (EchoParse.input xs)
  used : t.locals[5]? = some (number u .Usize)
  frame : t.locals[23]? = some (number k .Usize)
  total : t.locals[17]? = some (number (acc+sent : Nat) .U64)
  stopped : t.locals[18]? = some (bit (decide (sent < k)))
  before : ∀ i, i < 17 → t.locals[i]? = s.locals[i]?

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s t : Store}
  {xs : List Int} {u k sent acc : Nat} {obs : Machine.Obs}

theorem count (who : Caller p f m) (access : Access f) (h : Entry s xs u k sent acc)
    (a b : Span) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p (countPath a b (decide (sent < k))) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m t,w,rs⟩ ∧ Counted s t xs u k sent acc := by
  have := h.bound
  have := h.inside
  have := h.pending
  let x := put s 28 (number sent .Usize)
  let y := put x 29 (number sent .U64)
  let z := put y 30 (number (acc+sent : Nat) .U64)
  let updated := put z 17 (number (acc+sent : Nat) .U64)
  let test := put updated 31 (bit (decide (sent < k)))
  have hx : Slots x := h.toSlots.put _ (numberFree ..)
  have hy : Slots y := hx.put _ (numberFree ..)
  have hz : Slots z := hy.put _ (numberFree ..)
  have hu : Slots updated := hz.put _ (numberFree ..)
  have ht : Slots test := hu.put _ (EchoReceive.bitFree ..)
  have at28 : x.locals[28]? = some (number sent .Usize) := atSlot h.toSlots (by decide) _
  have at29 : y.locals[29]? = some (number sent .U64) := atSlot hx (by decide) _
  have at30 : z.locals[30]? = some (number (acc+sent : Nat) .U64) := atSlot hy (by decide) _
  have at31 : test.locals[31]? = some (bit (decide (sent < k))) := atSlot hu (by decide) _
  have old : y.locals[17]? = some (number acc .U64) := by
    unfold y x; simpa [put] using h.previous
  have at28u : updated.locals[28]? = some (number sent .Usize) := by
    unfold updated z y; simpa [put] using at28
  have at23u : updated.locals[23]? = some (number k .Usize) := by
    unfold updated z y x; simpa [put] using h.frame
  have before : ∀ i, i < 17 → test.locals[i]? = s.locals[i]? := by
    intro i lt
    unfold test updated z y x
    simp only [put,List.getElem?_set_ne (by omega : 31 ≠ i),List.getElem?_set_ne (by omega : 17 ≠ i),
      List.getElem?_set_ne (by omega : 30 ≠ i),List.getElem?_set_ne (by omega : 29 ≠ i),
      List.getElem?_set_ne (by omega : 28 ≠ i)]
  have at17 : test.locals[17]? = some (number (acc+sent : Nat) .U64) :=
    (putOther (by decide : 31 ≠ 17)).trans (atSlot hz (by decide) _)
  have at23 : test.locals[23]? = some (number k .Usize) :=
    (putOther (by decide : 31 ≠ 23)).trans at23u
  have at4 := (before 4 (by decide)).trans h.array
  have at5 := (before 5 (by decide)).trans h.used
  have branch := chooseExit f at31 (failure a b) []
  have steps : ∀ tail v, Trace p tail ⟨Machine.put m test,w,rs⟩ v →
      Trace p (((countOps a b).map fun (n,op) =>
        (n,op,if n == 41 then {condition := decide (sent < k)} else {})) ++ tail)
        ⟨Machine.put m s,w,rs⟩ v := by
    intro tail v rest
    exact .step (ordinary who rfl (copied f h.toSlots h.result)) <|
      .step (ordinary who rfl (widen f hx at28 (by omega))) <|
      .step (ordinary who rfl (increase f hy old at29 (by omega))) <|
      .step (assignStep who hz (by decide : 17 ≤ 32) access.total
        (copy at30 (numberLive ..) (numberFree ..)) (numberLive ..)) <|
      .step (ordinary who rfl (less f hu at28u at23u)) <|
      .step (ordinary who rfl branch) rest
  by_cases stop : sent < k
  · let endState := put test 18 (bit true)
    refine ⟨endState,?_,ht.put _ (EchoReceive.bitFree ..),?_,?_,?_,?_,?_,?_⟩
    · unfold countPath
      rw [if_pos (decide_eq_true stop)]
      exact steps _ _ <| .step (assignStep who ht (by decide : 18 ≤ 32) access.stop
        (show readOperand test (.Const (.Bool true)) = some (bit true,test) from rfl) (bitLive ..)) <|
        .step (ordinary who rfl (show Full.perform f endState (.Break 0) = .ok {data := endState} from rfl))
          (.done _)
    · exact (putOther (by decide : 18 ≠ 4)).trans at4
    · exact (putOther (by decide : 18 ≠ 5)).trans at5
    · exact (putOther (by decide : 18 ≠ 23)).trans at23
    · exact (putOther (by decide : 18 ≠ 17)).trans at17
    · rw [decide_eq_true stop]; exact atSlot ht (by decide) _
    · intro i lt; exact (putOther (by omega : 18 ≠ i)).trans (before i lt)
  · refine ⟨test,?_,ht,at4,at5,at23,at17,?_,before⟩
    · unfold countPath
      rw [if_neg (by simp only [decide_eq_true_eq, stop, not_false_eq_true])]
      exact steps _ _ (.done _)
    · unfold test updated z y x
      simpa [put,stop] using h.running

theorem decrement (who : Caller p f m) (access : Access f) (h : Slots s)
    (used : s.locals[5]? = some (number u .Usize)) (frame : s.locals[23]? = some (number k .Usize))
    (le : k ≤ u) (size : u ≤ 4096) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, Trace p usedPath ⟨Machine.put m s,w,rs⟩ ⟨Machine.put m t,w,rs⟩ ∧
      Slots t ∧ t.locals[5]? = some (number (u-k : Nat) .Usize) ∧
      ∀ i, i ≠ 5 → i ≠ 32 → t.locals[i]? = s.locals[i]? := by
  let r := put s 32 (number (u-k : Nat) .Usize)
  have hr : Slots r := h.put _ (numberFree ..)
  have last : r.locals[32]? = some (number (u-k : Nat) .Usize) := atSlot h (by decide) _
  refine ⟨put r 5 (number (u-k : Nat) .Usize),?_,hr.put _ (numberFree ..),atSlot hr (by decide) _,?_⟩
  · exact .step (ordinary who rfl (decrease f h used frame le size)) <|
      .step (assignStep who hr (by decide : 5 ≤ 32) access.count
        (copy last (numberLive ..) (numberFree ..)) (numberLive ..)) (.done _)
  · intro i ne5 ne32
    exact (putOther (Ne.symm ne5)).trans (putOther (Ne.symm ne32))

#print axioms count
#print axioms decrement
end Makoto.S1.Raw.Full.Goal.EchoWriteback
