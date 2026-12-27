import EchoStartRound
import EchoClosure

/-! The worker's ordinary projection at handoff. Slots 1 and 2 are held in
    the external handle table. Ordinary data reads only slots 0 and 3. -/

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def entry (fd task : Int) : Store :=
  ⟨[number fd .I64,empty,empty,number task .U64] ++ List.replicate 34 empty,[],[]⟩

def allocated (fd task : Int) := put (entry fd task) 4 (HostLive.encode (bytes 4096))
def used (fd task : Int) := put (allocated fd task) 5 (number 0 .Usize)
def initialized (fd task : Int) := put (used fd task) 6 (number 0 .U64)

structure Loop where
  inv : List Clause
  dec : List Spec
  tail : Raw.Block
  unroll : Bool
  headSpan : Span
  incSpan : Span
  assignSpan : Span
  checkSpan : Span
  ifSpan : Span
  breakSpan : Span

def Loop.head (l : Loop) : Raw.Block := [⟨.Let 7 check,4,l.headSpan⟩]
def Loop.body (l : Loop) : Raw.Block :=
  [⟨.Let 8 addOne,5,l.incSpan⟩,⟨.Assign ⟨6,[]⟩ (.Copy 8),6,l.assignSpan⟩,
   ⟨.Let 9 full,7,l.checkSpan⟩,⟨test l.breakSpan,8,l.ifSpan⟩] ++ l.tail
def Loop.kind (l : Loop) : StmtKind := .While l.head (.Copy 7) l.inv l.dec l.body l.unroll
def Loop.raw (l : Loop) : Raw.Loop := ⟨3,l.head,.Copy 7,l.inv,l.dec,l.body⟩

def initOps (l : Loop) : List (Nat × StmtKind × Advice) :=
  [(0,.Let 4 array,{}),(1,.Let 5 (zero .Usize),{}),(2,.Let 6 (zero .U64),{}),(3,l.kind,{})]

variable {p : Schema.Program} {f : Func} {fd task : Int}
    {m : Calls.State} {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs}

theorem fresh (fd task : Int) : Free (entry fd task) := by
  refine ⟨by simp [entry],?_⟩
  intro i v here
  have h := List.mem_of_getElem? here
  simp only [entry,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_replicate] at h
  rcases h with (rfl|rfl|rfl|rfl) | ⟨_,rfl⟩ <;> simp [number,Full.Value.owners,Full.Kind.owns,empty]

theorem initialType (f : Func) (width : f.locals.length = 38)
    (sock : EchoReceive.localType f 0 (.Int .I64) = true)
    (id : EchoReceive.localType f 3 (.Int .U64) = true)
    (signed : Data.inRange .I64 fd = true) (range : Data.inRange .U64 task = true) :
    typed p f (entry fd task) = true := by
  simp only [EchoReceive.localType,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at sock id
  obtain ⟨d,decl,_,ty⟩ := sock
  obtain ⟨e,found,_,ty'⟩ := id
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll]
  refine ⟨by simp [entry,width],?_⟩
  intro i v g here slot
  match i with
  | 0 =>
    rw [decl] at slot
    cases slot
    cases here
    rw [ty]
    exact Static.hasFits (by rfl) (.number signed)
  | 1 | 2 => cases here; rfl
  | 3 =>
    rw [found] at slot
    cases slot
    cases here
    rw [ty']
    exact Static.hasFits (by rfl) (.number range)
  | n+4 =>
    change (List.replicate 34 empty)[n]? = some v at here
    rw [List.getElem?_replicate] at here
    split at here <;> cases here
    rfl

theorem beginLoop (who : Caller p f m) (l : Loop) (s : Store) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ l.kind = .ok {data := ⟨Machine.put m s,w,rs⟩} := by
  simp only [Loop.kind,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,
    Calls.perform,who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside]
  simp [Full.perform,require,Machine.ordinary,pure,Except.pure]

theorem startup (who : Caller p f m) (signed : Data.inRange .I64 fd = true)
    (task : Int) (l : Loop) :
    Trace p (initOps l) ⟨Machine.put m (entry fd task),w,rs⟩
      ⟨Machine.put m (initialized fd task),w,rs⟩ ∧
    Round (initialized fd task) fd (bytes 4096) 0 0 := by
  have h := fresh fd task
  have alloc : Free (allocated fd task) := h.put 4 (encodeOwners _)
  have count : Free (used fd task) := alloc.put 5 (numberFree ..)
  have first : Free (initialized fd task) := count.put 6 (numberFree ..)
  refine ⟨.step (ordinary who rfl (initBuffer f h)) <|
    .step (ordinary who rfl (usedZero f alloc)) <|
    .step (ordinary who rfl (roundsZero f count)) <|
    .step (beginLoop who l _) (.done _),⟨⟨first,rfl,signed,?_,?_,zeroReady,rfl,rfl⟩,?_,by decide⟩⟩
  · exact (putOther (by decide : 6 ≠ 4)).trans
      ((putOther (by decide : 5 ≠ 4)).trans (putAt h (by decide) _))
  · exact (putOther (by decide : 6 ≠ 5)).trans (putAt alloc (by decide) _)
  · exact putAt count (by decide) _

#print axioms startup
#print axioms initialType
end Makoto.S1.Raw.Full.Goal.EchoStart
