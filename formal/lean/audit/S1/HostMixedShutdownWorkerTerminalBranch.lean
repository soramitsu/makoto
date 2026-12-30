import HostMixedShutdownWorkerTerminalScalar

/-! Replay the three scalar instructions on the incoming clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

def branch (e : Continuous.Counter) (code : Raw.Block) (sp : Nat → Span) (wake : Bool) :=
  EchoStart.cursor e.after.saved (e.after.ticks+3)
    [.block ⟨if wake then EchoClose.taken sp else [],0⟩,.block ⟨code,10⟩]

def next (e : Continuous.Counter) (code : Raw.Block) (sp : Nat → Span) :=
  EchoStart.cursor e.after.saved (e.after.ticks+4)
    [.block ⟨EchoClose.taken sp,1⟩,.block ⟨code,10⟩]

theorem Ready.choice (r : Ready p b e g code sp y) (valid : Raw.Data.inRange .U64 old = true) :
    run p g b 3 (resumed e old).ctrl (resumed e old).data.host =
      some (branch e code sp (decide (y ≠ 0)),put e (tested e old y)) := by
  obtain ⟨a,h,u⟩ := r.fields valid
  have ra := r.consistent a
  have rh := r.consistent h
  have ru := r.consistent u
  obtain ⟨one,two,three⟩ := r.effects old
  have at53 : code[7]? = _ := r.site 3
  have at54 : code[8]? = _ := r.site 4
  have at55 : code[9]? = _ := r.site 5
  have room := r.room
  let n := e.after.ticks
  have lt1 : n < b.steps := by omega
  have lt2 : n+1 < b.steps := by omega
  have lt3 : n+2 < b.steps := by omega
  change run p g b 3 e.after (put e (fetched e old)) = _
  conv => lhs; rw [r.control]
  simp only [EchoStart.cursor] at ra rh ru
  simp only [EchoClose.keep,EchoClose.test] at one two
  dsimp only [n] at lt1 lt2 lt3
  cases eq : decide (y ≠ 0) <;>
    simp only [eq,EchoClose.taken] at three <;>
    simp only [EchoClose.keep,EchoClose.test,run,atPC,EchoStart.cursor,ra,rh,ru,spent,effectAt,
      Raw.step,Raw.dispatch,Raw.plan,Raw.act,Raw.atom,Raw.moving,Raw.Config.set,
      Bool.and_false,Bool.false_eq_true,ite_false,ite_true,one,two,three,
      Nat.not_lt_of_ge lt1,Nat.not_lt_of_ge lt2,Nat.not_lt_of_ge lt3,
      Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,at53,at54,at55,
      EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.isSome_some,
      Nat.not_le_of_lt lt1,Nat.not_le_of_lt lt2,Nat.not_le_of_lt lt3,
      decide_false,Bool.not_false,Bool.and_self,guard,pure,Option.bind_eq_bind,
      Option.bind_some] <;> rfl

theorem Ready.clear (r : Ready p b e g code sp y) (valid : Raw.Data.inRange .U64 old = true)
    (wake : Bool) :
    run p g b 1 (if wake then next e code sp else branch e code sp false)
      (put e (tested e old y)) =
        some (atPC e code 10 (e.after.ticks+3+wake.toNat),put e (tested e old y)) := by
  have ok := r.consistent (r.fields valid).2.2
  simp only [EchoStart.cursor] at ok
  cases wake <;>
    simp only [branch,next,atPC,run,EchoStart.cursor,ok,spent,Raw.step,Raw.dispatch,
      Raw.machine,Raw.advance,Raw.fetch,Option.map_none,List.getElem?_nil,
      List.getElem?_cons_succ,Option.isSome_none,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true,EchoClose.taken,effectAt,
      guard,Option.bind_eq_bind,pure,Raw.moving,Raw.Config.set] <;> rfl

#print axioms Ready.choice
#print axioms Ready.clear

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
