import EchoWritebackCode

/-! At site 44 the machine installs the very arguments passed to the
    standalone shift execution. Its final value and store satisfy the
    nested answer protocol, which also returns one unit of call depth.
    This is a boundary result, with no claim about the intervening ticks. -/
namespace Makoto.S1.Raw.Full.Goal.EchoWriteback
open Schema HostLive EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6144

def child (m : Calls.State) (t : Store) (n : Nat) (localStore : Store) : Calls.State :=
  ⟨⟨6,localStore,[],back,none⟩,m.input,{m.live with store := holes t n} :: m.saved,m.room-1⟩

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {t : Store}
  {xs ys : List Int} {u k : Nat} {obs : Machine.Obs}

theorem openStep (who : Caller p f m) (room : 0 < m.room) (target : Target p g)
    (ordinary : g.intrinsic = none) (sig : Calls.signature g = true)
    (loan : Calls.lend p (Calls.elems p g) t 0 g.params shiftArgs =
      some (EchoShiftInput.args xs k u,[],back,holes t xs.length))
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨Machine.put m t,w,rs⟩ shiftKind =
      .ok {data := ⟨child m t xs.length (Goal.loaded g (EchoShiftInput.args xs k u)),w,rs⟩} := by
  have body := (Bool.and_eq_true_iff.mp sig).1
  have noHeap : Calls.opOf g = none := by simp [Calls.opOf,ordinary]
  have noOut : Calls.output g none shiftArgs [] = none := by simp [Calls.output,body]
  have noRead : Calls.readTarget g none shiftArgs [] = false := by simp [Calls.readTarget,body]
  simp [Machine.perform,Machine.marked,target.found,ordinary,Machine.ordinary,Machine.put,
    Calls.perform,who.active,who.fn,who.views,Calls.reach,noHeap,noOut,noRead,Calls.call,sig,
    loan,Calls.steady,room,must,require,bind,Except.bind,pure,Except.pure,shiftKind,child,Goal.loaded]

private theorem fromPrepared {args : List Full.Value} {s : Store} (ok : Calls.prepare p g args = some s) :
    s = Goal.loaded g args := by
  simp only [Calls.prepare,Full.init,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := ok
  exact eq.symm

theorem returned {b : Budget} {fuel : Nat} {out : Calls.Good}
    (room : 0 < m.room) (target : Target p g)
    (ok : Calls.Ensures p 6 (EchoShiftInput.args xs k u) b fuel out m.input)
    (collect : Calls.collect [] back out.memory.live.store =
      some ([(some ⟨4,[]⟩,EchoParse.input ys)],put out.memory.live.store 0 Full.empty))
    (restored : Calls.resume {m.live with store := holes t xs.length} none
      [(some ⟨4,[]⟩,EchoParse.input ys)] out.value = some (finish t ys)) :
    Calls.prepare p g (EchoShiftInput.args xs k u) = some (Goal.loaded g (EchoShiftInput.args xs k u)) ∧
    Calls.answer p (child m t xs.length out.memory.live.store) out.memory.live.store out.value =
      .ok {data := Machine.put m (finish t ys)} := by
  obtain ⟨g',c,s,r,beginning,_,mem,_,_,live,fit,_,_,_,ids,_⟩ := ok
  have eq : g' = g := Option.some.inj (beginning.2.1.symm.trans target.found)
  subst g'
  have prep := beginning.2.2.2.2
  have finalStore : out.memory.live.store = r := by
    exact congrArg (fun state => state.live.store) mem
  have none : Calls.viewsOf g = [] := by rw [Calls.viewsOf,target.params]; rfl
  have owners : Calls.seen [] 0 (EchoShiftInput.args xs k u) = [] := by
    simp [Calls.seenAll,EchoShiftInput.args,arrayFree,numberFree]
  rw [none,owners] at ids
  have clean := List.Perm.eq_nil ids
  simp only [List.append_eq_nil_iff] at clean
  have retired : out.memory.live.store.retired = [] := by rw [finalStore]; exact clean.2.1
  have seen : Calls.seen [] 0 (put out.memory.live.store 0 Full.empty).locals = [] := by
    rw [finalStore]
    have old := clean.2.2
    rw [Calls.seenAll] at old
    rw [Calls.seenAll]
    simp only [put]
    cases slots : r.locals with
    | nil => rfl
    | cons v vs =>
      rw [slots,List.flatMap_cons,List.append_eq_nil_iff] at old
      simp [old.2,Full.empty,Value.owners,Kind.owns]
  refine ⟨prep.trans (congrArg some (fromPrepared prep)),?_⟩
  have depth : m.room - 1 + 1 = m.room := by omega
  have dead : (put out.memory.live.store 0 Full.empty).retired = [] := retired
  simp [Calls.answer,child,target.found,must,bind,Except.bind,collect,seen,live,fit,require,
    restored,dead,pure,Except.pure,Machine.put,depth]

theorem Moved.boundaries (move : Moved p g m.live m.input t xs ys u k)
    (who : Caller p f m) (room : 0 < m.room) (target : Target p g)
    (ordinary : g.intrinsic = none) (sig : Calls.signature g = true)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ localStore b fuel out, Machine.perform p ⟨Machine.put m t,w,rs⟩ shiftKind =
      .ok {data := ⟨child m t xs.length localStore,w,rs⟩} ∧
      Calls.prepare p g (EchoShiftInput.args xs k u) = some localStore ∧
      Calls.enter p 6 (EchoShiftInput.args xs k u) b fuel m.input = .success out ∧
      Calls.answer p (child m t xs.length out.memory.live.store) out.memory.live.store out.value =
        .ok {data := Machine.put m (finish t ys)} := by
  obtain ⟨b,fuel,out,ran,post,_,collect,restore⟩ := move.invoked
  obtain ⟨prep,back⟩ := returned room target post collect restore
  exact ⟨_,b,fuel,out,openStep who room target ordinary sig move.arguments w rs,prep,ran,back⟩

#print axioms Moved.boundaries
end Makoto.S1.Raw.Full.Goal.EchoWriteback
