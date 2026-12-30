import DataStreamEffect

/-! One step and one driver iteration per read, followed by one
    step and one iteration for the final return. In particular
    a depth of one suffices, regardless of the number of calls. -/
namespace Makoto.S1.Raw.Full.Calls.Series
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def enough (b : Budget) (tick n count : Nat) : Prop :=
  0 < b.depth ∧ tick+count+1 ≤ b.steps ∧ count+1 ≤ n

def report (fid : Nat) (b : Budget) (tick n : Nat) (xs : List Value)
    (input : Oracle) (js : List Nat) (v : Option UInt8) : Result → Prop
  | .rejected why .. => ¬ enough b tick n js.length ∧ why = .limit
  | .success out =>
    enough b tick n js.length ∧
    out.value = byteValue v ∧ out.state.ticks = tick+js.length+1 ∧
    out.memory = state fid (fill xs input js) (after input js.length) b ∧
    out.history.length = js.length+1 ∧ out.choices = List.replicate (js.length+1) {}

variable {p : Schema.Program} {f : Func} {xs : List Value} {input : Oracle}
  {fid j k tick n : Nat} {b : Budget} {v : Option UInt8} {js : List Nat}
  {code : Block} {w next : Window} {x : Stmt}

theorem prefixResult (r : Result)
    (ok : report fid b (tick+1) n (xs.set j (byteValue (input 0))) (nextInput input) js v r) :
    report fid b tick (n+1) xs input (j::js) v
      (r.before {data := state fid (xs.set j (byteValue (input 0))) (nextInput input) b}) := by
  have shift : tick+(j::js).length+1 = tick+1+js.length+1 := by
    simp
    omega
  have budget : enough b tick (n+1) (j::js).length ↔ enough b (tick+1) n js.length := by
    simp only [enough,List.length_cons]
    omega
  cases r with
  | rejected =>
    simp only [Outcome.before,report,budget]
    exact ok
  | success out =>
    rw [report] at ok
    obtain ⟨paid,value,ticks,finalStore,history,choices⟩ := ok
    refine ⟨budget.mpr paid,value,ticks.trans shift.symm,?_,?_,?_⟩
    · simp only [finalStore,fill,List.length_cons,afterNext]
    · simp only [List.length_cons,history]
    · simp only [choices,List.length_cons,List.replicate_succ]

theorem front (pos : machine.rest w = x::code) :
    ∃ next, machine.fetch w = some (x,next) ∧ machine.rest next = code := by
  have get := machine.current w
  rw [pos] at get
  obtain ⟨⟨stmt,next⟩,found,eq⟩ := Option.map_eq_some_iff.mp get
  cases eq
  exact ⟨next,found,rfl⟩

theorem active (found : machine.fetch w = some (x,next)) (time : tick < b.steps) :
    spent machine b (cursor fid w tick) = false := by
  simp [spent,cursor,found,Nat.not_le.mpr time]

theorem stop (found : machine.fetch w = some (x,next)) (time : ¬ tick < b.steps) :
    report fid b tick (n+1) xs input js v
      (drive machine Calls.engine p f b (n+1) (cursor fid w tick) (state fid xs input b)) := by
  have full : spent machine b (cursor fid w tick) = true := by
    simp [spent,cursor,found,Nat.le_of_not_lt time]
  rw [drive,if_pos full]
  exact ⟨by unfold enough; omega,rfl⟩

theorem executes (seq : Sequence p f code js k) (idx : p.fns[fid]? = some f)
    (ret : f.ret = byteType) (depth : 0 < b.depth)
    (h : Ready p f xs) (pos : machine.rest w = code)
    (answer : (fill xs input js)[k]? = some (byteValue v)) :
    report fid b tick n xs input js v
      (drive machine Calls.engine p f b n (cursor fid w tick) (state fid xs input b)) := by
  induction seq generalizing w xs input tick n with
  | @last k site span =>
    obtain ⟨next,found,_⟩ := front pos
    cases n with
    | zero => exact ⟨by unfold enough; omega,rfl⟩
    | succ n =>
      by_cases time : tick < b.steps
      · rw [drive,if_neg (by rw [active found time]; decide)]
        have effect : effectAt machine Calls.engine p f (state fid xs input b)
            (cursor fid w tick).live.stack =
            .ok {data := state fid xs input b,result := some (byteValue v)} := by
          change effectAt machine Calls.engine p f _ [.block w] = _
          rw [effectAt,found]
          exact returned idx answer
        have shape : Calls.engine.shape p f (state fid xs input b) = true := h.shaped idx
        have done : Calls.engine.finish p f (state fid xs input b) (byteValue v) = true :=
          h.finished idx ret
        simp only [effect,shape,if_true,movedReturn found time,done]
        exact ⟨⟨depth,time,Nat.succ_pos n⟩,rfl,rfl,rfl,rfl,rfl⟩
      · exact stop found time
  | @next i j site span tail js k d read slot ty rest ih =>
    obtain ⟨next,found,view⟩ := front pos
    cases n with
    | zero => exact ⟨by unfold enough; omega,rfl⟩
    | succ n =>
      by_cases time : tick < b.steps
      · rw [drive,if_neg (by rw [active found time]; decide)]
        let ys := xs.set j (byteValue (input 0))
        let t := state fid ys (nextInput input) b
        have ready : Ready p f ys := h.put slot ty _
        have effect : effectAt machine Calls.engine p f (state fid xs input b)
            (cursor fid w tick).live.stack = .ok {data := t} := by
          change effectAt machine Calls.engine p f _ [.block w] = _
          rw [effectAt,found]
          exact received h idx read (List.getElem?_eq_some_iff.mp slot).choose
        have shape : Calls.engine.shape p f t = true := ready.shaped idx
        simp only [effect,shape,if_true,movedRead read found time]
        exact prefixResult _ (ih (input := nextInput input) ready view answer)
      · exact stop found time

#print axioms executes
end Makoto.S1.Raw.Full.Calls.Series
