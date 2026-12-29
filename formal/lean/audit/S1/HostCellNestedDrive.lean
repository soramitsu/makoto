import HostCellNestedData

/-! Replay a successful standalone host leaf until it returns to the
    enclosing activation or the worker cannot spend another tick. The
    standalone driver may use a larger budget. A cutoff identifies an
    actual prefix of that same execution. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Parser (Cursor Frame)
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

abbrev Answer := Raw.Full.Answer Raw.Window Mem Raw.Full.Value

def Resumes (p : Schema.Program) (x : Stack) (out : Answer) (t : Mem) : Prop :=
  HostLive.Machine.ordinary (memory x out.memory)
    (Calls.answer p (memory x out.memory).calls out.memory.calls.live.store out.value) =
      .ok ⟨t,{},none⟩

def Valid (p : Schema.Program) (f : Func) (b : Raw.Budget) (x : Stack) (c : Cursor) (m t : Mem) :
    Parser.Result → Prop
  | .limit z u => z.ticks = 64 ∧ spent Raw.machine root.budget z = true ∧
      ∃ k a s, Live Raw.machine (HostLive.Machine.engine emptyObs) p f b k c m a s ∧
        z = embed x a ∧ u = memory x s
  | .returned z u => z.live = x.caller ∧ z.saved = x.below ∧
      x.offset < z.ticks ∧ z.ticks ≤ 64 ∧ u = t

variable {p : Schema.Program} {x : Stack} {m t : Mem}
  {f : Func} {b : Raw.Budget} {base : StaticFlow.Origin} {c : Cursor} {out : Answer}
  {fuel n : Nat} {d : Change}

private theorem before {r : Parser.Result}
    (go : Go Raw.machine (HostLive.Machine.engine emptyObs) p f b c m d)
    (ok : Valid p f b x (Raw.step Raw.machine p b d.advice c).state d.data t r) :
    Valid p f b x c m t r := by
  cases r with
  | returned => exact ok
  | limit =>
    obtain ⟨clock,spent,_,_,_,path,same,data⟩ := ok
    exact ⟨clock,spent,_,_,_,.more go path,same,data⟩

private theorem advance (inv : Inv (fun _ => false) base p b c m.calls)
    (go : Go Raw.machine (HostLive.Machine.engine emptyObs) p f b c m d)
    (same : Kept m d) (alone : m.calls.saved = []) :
    Inv (fun _ => false) base p b (Raw.step Raw.machine p b d.advice c).state d.data.calls ∧
      (Raw.step Raw.machine p b d.advice c).state.saved = c.saved := by
  have selected : ClosedCalls p (fun _ => false) := by intro i bad; contradiction
  have next := StaticFlow.advance (f := f) selected inv (unspent (.inl go.2.2.1)) m.world m.tape
  rw [show (⟨m.calls,m.world,m.tape⟩ : Mem) = m from rfl,go.1] at next
  rcases next.2 with ⟨_,_,after⟩ | ⟨ret,_⟩
  · refine ⟨after,?_⟩
    obtain ⟨_,old⟩ := inv
    obtain ⟨_,new⟩ := after
    have a := old.synced.1
    have z := new.synced.1
    rw [same.1,alone] at z
    rw [alone] at a
    exact (List.length_eq_zero_iff.mp z).trans (List.length_eq_zero_iff.mp a).symm
  · rw [go.2.2.1] at ret
    contradiction

private theorem limit (x : Stack) (now : (embed x c).ticks ≤ 64)
    (full : spent Raw.machine root.budget (embed x c) = true) :
    ∃ r, Parser.run p f (fuel+1) (embed x c) (memory x m) = some r ∧ Valid p f b x c m t r := by
  have lt : 64 ≤ (embed x c).ticks := by
    unfold spent at full
    split at full
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp full).2
    · exact of_decide_eq_true full
    · contradiction
  refine ⟨.limit (embed x c) (memory x m),?_,by omega,full,0,c,m,.here _ _,rfl,rfl⟩
  rw [Parser.run]
  simp [full]

private theorem finish {w next : Raw.Window} {tail : Raw.Spine Raw.Window}
    {s : Stmt} {a : Option Schema.Operand}
    (top : c.live.stack = .block w :: tail) (found : Raw.machine.fetch w = some (s,next))
    (kind : s.kind = .Return a) (free : c.live.unlock = false)
    (now : (embed x c).ticks ≤ 64) (room : spent Raw.machine root.budget (embed x c) = false)
    (data : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f
      (memory x m) c.live.stack = .ok ⟨t,{},none⟩) :
    ∃ r, Parser.run p f (fuel+1) (embed x c) (memory x m) = some r ∧ Valid p f b x c m t r := by
  have ret := Parser.Offset.returning (p := p) x.offset top found kind room free
  change Raw.step Raw.machine p root.budget {} (embed x c) = _ at ret
  have actual : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f
      (memory x m) (embed x c).live.stack = _ := data
  refine ⟨.returned ⟨x.caller,x.below,c.ticks+x.offset+1⟩ t,?_,rfl,rfl,
    by change x.offset < c.ticks+x.offset+1; omega,?_,rfl⟩
  · rw [Parser.run]
    simp only [room,Bool.false_eq_true,if_false,actual,ret]
    simp [embed,Parser.Offset.embed]
  · have ok := Parser.within (p := p) (a := {}) now room (by rw [ret])
    rw [ret] at ok
    exact ok

theorem simulate [Meaning] (inv : Inv (fun _ => false) base p b c m.calls)
    (alone : m.calls.saved = [])
    (ran : drive Raw.machine (HostLive.Machine.engine emptyObs) p f b n c m = .success out)
    (resume : out.memory.calls.input = m.calls.input → Resumes p x out t) (now : (embed x c).ticks ≤ 64)
    (enough : Raw.rank root.budget (embed x c) < fuel) :
    ∃ r, Parser.run p f fuel (embed x c) (memory x m) = some r ∧ Valid p f b x c m t r := by
  induction n generalizing c m out fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases room : spent Raw.machine root.budget (embed x c) with
      | true => exact limit x now room
      | false =>
        rw [drive] at ran
        dsimp only at ran
        split at ran <;> try contradiction
        rename_i old
        have paid := Bool.eq_false_iff.mpr old
        split at ran <;> try contradiction
        rename_i d did
        obtain ⟨kept,actual,last⟩ := effect (x := x) inv alone did
        split at ran <;> try contradiction
        rename_i shape
        split at ran <;> try contradiction
        · rename_i go empty
          cases rest : drive Raw.machine (HostLive.Machine.engine emptyObs) p f b n
              (Raw.step Raw.machine p b d.advice c).state d.data with
          | rejected => rw [rest] at ran; contradiction
          | success z =>
            rw [rest] at ran
            cases ran
            have step : Go Raw.machine (HostLive.Machine.engine emptyObs) p f b c m d :=
              ⟨did,shape,go,empty⟩
            obtain ⟨next,same⟩ := advance inv step kept alone
            obtain ⟨running,eq⟩ := Parser.Offset.advance x.offset paid room go same
            change (Raw.step Raw.machine p root.budget d.advice (embed x c)).status = .running at running
            change (Raw.step Raw.machine p root.budget d.advice (embed x c)).state =
              embed x (Raw.step Raw.machine p b d.advice c).state at eq
            have less := Raw.decreases Raw.machine p root.budget d.advice (embed x c)
              (by rw [running]; rfl)
            have bound := Parser.within now room running
            rw [eq] at less bound
            obtain ⟨r,run,good⟩ := ih next (kept.1.trans alone) rest
              (fun input => resume (input.trans kept.2.2.2)) bound
              (fuel := fuel) (by omega)
            refine ⟨r,?_,before step good⟩
            rw [adjusted,empty] at actual
            change effectAt _ _ _ _ _ (embed x c).live.stack = _ at actual
            rw [Parser.run]
            simp only [room,Bool.false_eq_true,if_false,actual,running,eq]
            simpa [embed,Parser.Offset.embed] using run
        · rename_i v ended value
          split at ran <;> try contradiction
          cases ran
          obtain ⟨⟨_,_,_,_,_,top,found,kind⟩,_⟩ := last v value
          rw [adjusted,value] at actual
          obtain ⟨_,inv⟩ := inv
          exact finish top found kind inv.synced.2.2.1 now room (actual.trans (resume kept.2.2.2))

#print axioms simulate

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
