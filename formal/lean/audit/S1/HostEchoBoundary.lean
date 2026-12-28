import HostEchoSlots
import HostCallbackReserve
import HostEchoFailure

/-! Bind the ordinary execution results and the missing scheduling
    semantics to the same release. Do not count uninhabited arguments
    as verified worker executions. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo
open Schema Raw.Full Raw.Full.Goal HostLive HostLive.StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def ordinary : List Nat := slots ++ [13,15,16,18]

def handles (p : Schema.Program) (i : Nat) : Bool :=
  (p.fns[i]?).any fun f =>
    f.body.isSome && f.params.length == 4 &&
    f.locals[1]?.any (fun d => decide (d.ty = .Shared (.Mutex (.Refined 2)))) &&
    f.locals[2]?.any (fun d => decide (d.ty = .Shared (.Atomic (.Int .U64))))

def NoEntry (p : Schema.Program) (i : Nat) : Prop :=
  ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
    ∀ args, ¬Static.Admissible p f args

def bodies (p : Schema.Program) : List Nat :=
  (List.range p.fns.length).filter fun i => (p.fns[i]?).any (·.body.isSome)

def additional (p : Schema.Program) : Bool :=
  decide (bodies p = List.range' 5 16) && handles p 7 && handles p 14 &&
    StatsTest.verify p && EchoReserve.Callback.check p && Parent.check p

def inspect (bs : List UInt8) : Option Schema.Program := do
  let p ← verify bs
  guard (additional p)
  return p

variable {p : Schema.Program} {i : Nat}

theorem uninhabited (ok : handles p i = true) : NoEntry p i := by
  simp only [handles,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists,
    beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨f,fn,⟨⟨⟨code,body⟩,count⟩,a,atOne,shared⟩,_,_,_⟩ := ok
  refine ⟨f,code,fn,body,fun args good => ?_⟩
  have room : 1 < args.length := by rw [good.count,count]; decide
  obtain ⟨v,found⟩ := show ∃ v, args[1]? = some v from ⟨_,List.getElem?_eq_getElem room⟩
  have typed := Static.fitsHas (good.typed 1 v a found atOne)
  rw [shared] at typed
  cases typed with
  | gap bad => contradiction

theorem partition (ok : bodies p = List.range' 5 16) :
    (∃ f code, p.fns[i]? = some f ∧ f.body = some code) ↔
    i ∈ ordinary ∨ i = 7 ∨ i = 10 ∨ i = 14 := by
  have table : (∃ f code, p.fns[i]? = some f ∧ f.body = some code) ↔ i ∈ bodies p := by
    simp only [bodies,List.mem_filter,List.mem_range,Option.any_eq_true,Option.isSome_iff_exists]
    constructor
    · rintro ⟨f,code,fn,body⟩
      exact ⟨(List.getElem?_eq_some_iff.mp fn).choose,f,fn,code,body⟩
    · rintro ⟨_,f,fn,code,body⟩
      exact ⟨f,code,fn,body⟩
  rw [table,ok,show List.range' 5 16 = [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] by decide]
  simp only [ordinary,slots,EchoSelection.slots,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false]
  omega

structure Boundary [Meaning] (p : Schema.Program) : Prop where
  table : bodies p = List.range' 5 16
  executed : ∀ next i, i ∈ ordinary → slot goals p next i ∧ slot Bound.verified p next i
  worker : NoEntry p 7
  closure : NoEntry p 14
  parent : Parent.Witness p
  rejected : ¬slot Bound.verified p 0 10
  openGoals : ¬AllGoals p 0
  incorrect : ¬Correct p 0

theorem extend [m : Meaning] (base : ready p = true) (more : additional p = true)
    (accepted : ∀ next i, i ∈ slots → slot goals p next i ∧ slot Bound.verified p next i) :
    Boundary p := by
  simp only [additional,Bool.and_eq_true,decide_eq_true_eq] at more
  obtain ⟨⟨⟨⟨⟨table,worker⟩,closure⟩,counters⟩,callback⟩,parent⟩ := more
  have failure := Parent.evidence parent
  have denied := @Parent.impossible p m failure
  have bad : ¬Correct p 0 := fun yes => denied ((everySlot Bound.verified).mp yes 10)
  refine ⟨table,?_,uninhabited worker,uninhabited closure,failure,denied,
    fun yes => bad (equivalent.mp yes),bad⟩
  intro next j mem
  simp only [ordinary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  have heap : Bridge.declarations p = true := by
    simp only [ready,Bool.and_eq_true] at base
    exact base.1.1.1.1.2
  obtain ⟨make,update,test⟩ := EchoReserve.stats counters
  suffices done : slot goals p next j from ⟨done,slotIff.mp done⟩
  rcases mem with before|rfl|rfl|rfl|rfl
  · exact (accepted next j before).1
  · exact EchoReserve.reserve heap (EchoReserve.Callback.uniform callback) next
  · exact EchoReserve.reserve heap make next
  · exact EchoReserve.reserve heap update next
  · exact EchoReserve.reserve heap test next

theorem inspected {bs : List UInt8} (ok : inspect bs = some p) :
    (∀ q,Raw.Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧ ¬Certified bs p ∧
    (∃ m,Follows p m) ∧ ∀ m, Follows p m → @TranscriptDeclarations m p ∧ @Boundary m p := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,seen,_,extra,rfl⟩ := ok
  obtain ⟨same,work,reject,model,results⟩ := verified seen
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at seen
  obtain ⟨_,_,_,⟨_,ready⟩,rfl⟩ := seen
  exact ⟨same,work,reject,model,fun m law => ⟨(results m law).1,
    extend ready extra (results m law).2⟩⟩

#print axioms partition
#print axioms inspected
end Makoto.S1.HostReserve.VC.Package.Echo
