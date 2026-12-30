import HostProjectedFlowCheck

/-! Separate successful checks from their search bounds. The static
    derivation contains the invariant on every nested loop back-edge. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}

inductive Code (p : Schema.Program) (f : Func) : Static.St → Block → Option Static.St → Prop
  | empty {st : _} : Code p f st [] (some st)
  | stop {st arg site loc : _} (leave : Across.exit p f st (.Return arg) = true) :
      Code p f st [⟨.Return arg,site,loc⟩] none
  | atom {st op site loc tail post u : _}
      (pass : advance p f st op = some u) (rest : Code p f u tail post) :
      Code p f st (⟨op,site,loc⟩ :: tail) post
  | fork {st cond yes no site loc tail post mid a b c : _}
      (quiet : Calls.gentle f (.If cond yes no) = true)
      (tested : Static.operand p f st cond = some (.Bool,mid))
      (left : Code p f mid yes (some a)) (right : Code p f mid no (some b))
      (fromLeft : Static.Sub p f a c) (fromRight : Static.Sub p f b c)
      (rest : Code p f c tail post) :
      Code p f st (⟨.If cond yes no,site,loc⟩ :: tail) post
  | loop {st flag loc tail post inv u v back : _} {l : Raw.Loop}
      (initial : Static.Sub p f st inv)
      (head : Code p f inv l.head (some u))
      (tested : Static.operand p f u l.cond = some (.Bool,v))
      (body : Code p f v l.body (some back)) (stable : Static.Sub p f back inv)
      (rest : Code p f v tail post) :
      Code p f st (Lap.instruction l flag loc :: tail) post

theorem checked (ok : check p f depth st code = some post) : Code p f st code post := by
  induction depth generalizing st code post with
  | zero =>
    cases code <;> cases ok
    exact .empty
  | succ d ih =>
    cases code with
    | nil => cases ok; exact .empty
    | cons stmt tail =>
      obtain ⟨k,i,sp⟩ := stmt
      simp only [check] at ok
      split at ok
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
        obtain ⟨_,quiet,_,read,a,left,b,right,c,join,rest⟩ := ok
        obtain ⟨_,one,ha⟩ := Static.met (p := p) (f := f) (xs := [a,b]) (x := a) (by simp)
        obtain ⟨_,two,hb⟩ := Static.met (p := p) (f := f) (xs := [a,b]) (x := b) (by simp)
        cases Option.some.inj (join.symm.trans one)
        cases Option.some.inj (join.symm.trans two)
        exact .fork quiet (tested read) (ih (continued left)) (ih (continued right)) ha hb (ih rest)
      · rename_i head c clauses measures loopBody flag
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨r,settled,_,leave,rest⟩ := ok
        obtain ⟨inv,u,v,back,only,start,hh,read,bb,stable⟩ := invariant settled
        rw [only] at leave
        cases leave
        exact .loop (l := ⟨i,head,c,clauses,measures,loopBody⟩)
          start (ih hh) read (ih bb) stable (ih rest)
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
          Bool.and_eq_true,List.isEmpty_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,⟨rfl,leave⟩,rfl⟩ := ok
        exact .stop leave
      obtain ⟨_,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
      exact .atom pass (ih rest)

#print axioms checked
end Makoto.S1.HostReserve.Projected.Flow
