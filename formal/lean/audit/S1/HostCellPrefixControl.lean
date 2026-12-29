import HostCellPrefixLayout

/-! Invert the worker's bounded parser. The driver has already
    produced an outcome via the typed parser theorem, so each paid
    instruction can be peeled without an extra fuel hypothesis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def state (lower : List (Raw.Frame Raw.Window)) (t : Nat) (k : Tail) : Parser.Cursor :=
  ⟨⟨20,k,false,false⟩,lower,t⟩

def At (p : Schema.Program) (f : Func) (o : Parser.Result)
    (lower : List (Raw.Frame Raw.Window)) (t : Nat) (k : Tail) (m : Mem) :=
  ∃ fuel, Parser.run p f fuel (state lower t k) m = some o

variable {p : Schema.Program} {f : Func} {o : Parser.Result}
    {lower : List (Raw.Frame Raw.Window)} {n t i : Nat} {m v : Mem}
    {h : Layout} {xs : List Int} {k j : Tail}

variable {a : Raw.Advice} {op : StmtKind} {site : Nat} {pos : Span}
    {code : Raw.Block} {loop : Raw.Loop} {first : Bool}

theorem At.step (run : At p f o lower t k m)
    (free : spent Raw.machine root.budget (state lower t k) = false)
    (eff : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m k = .ok ⟨v,a,none⟩)
    (ctrl : (Raw.step Raw.machine p root.budget a (state lower t k)).status = .running ∧
      (Raw.step Raw.machine p root.budget a (state lower t k)).state = state lower n j) :
    At p f o lower n j v := by
  obtain ⟨_|fuel,ran⟩ := run
  · contradiction
  rw [Parser.run] at ran
  have eff' : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m
      (state lower t k).live.stack = _ := eff
  simp only [free,Bool.false_eq_true,if_false,eff',ctrl.1,ctrl.2] at ran
  exact ⟨fuel,by simpa only [state,Nat.lt_irrefl,if_false] using ran⟩

theorem At.pay (run : At p f o lower t (.block ⟨code,i⟩ :: k) m)
    (room : t < 64) (eff : HostLive.Machine.perform p m op = .ok ⟨v,a,none⟩)
    (hit : code[i]? = some ⟨op,site,pos⟩) (solo : a.moreTasks = false)
    (go : let e := Raw.act Raw.machine root.budget (state lower (t+1) (.block ⟨code,i+1⟩ :: k))
                    (Raw.plan p a ⟨op,site,pos⟩)
          e.status = .running ∧ e.state = state lower (t+1) j) :
    At p f o lower (t+1) j v := by
  refine run.step (a := a) ?_ ?_ ?_
  · simp [spent,state,root,room]
  · simp only [effectAt,Raw.machine,Raw.advance,hit,Option.map_some]
    exact eff
  · have enough : ¬ t + 1 > root.budget.steps := Nat.not_lt_of_ge room
    simp only [Raw.step,state,Raw.dispatch,Raw.machine,Raw.advance,hit,Option.map_some,
      Raw.fetch,solo,Bool.and_false,Bool.false_eq_true,if_false,enough]
    exact go

theorem At.pop (run : At p f o lower t (.block ⟨code,i⟩ :: k) m) (done : code[i]? = none) :
    At p f o lower t k m := by
  refine run.step (a := {}) ?_ ?_ ?_
  · simp [spent,state,Raw.machine,Raw.advance,done]
  · simp only [effectAt,Raw.machine,Raw.advance,done,Option.map_none]
  · simp only [Raw.step,state,Raw.dispatch,Raw.machine,Raw.advance,done,Option.map_none]
    exact ⟨rfl,rfl⟩

theorem At.top (run : At p f o lower t (.loop loop .top first :: k) m) (room : t < 64) :
    At p f o lower (t+1) (.block ⟨loop.head,0⟩ :: .loop loop .head false :: k) m := by
  refine run.step (a := {}) ?_ rfl ?_
  · simp [spent,state,root,room]
  · have enough : ¬ t + 1 > root.budget.steps := Nat.not_lt_of_ge room
    simp only [Raw.step,state,Raw.dispatch,Raw.phaseStep,enough,if_false]
    exact ⟨rfl,rfl⟩

theorem At.cut (run : At p f o lower 64 k m)
    (full : spent Raw.machine root.budget (state lower 64 k) = true) :
    o = .limit (state lower 64 k) m := by
  obtain ⟨_|fuel,ran⟩ := run
  · contradiction
  rw [Parser.run] at ran
  simp [full] at ran
  exact ran.symm

#print axioms At.step
#print axioms At.pay
#print axioms At.pop
#print axioms At.top
#print axioms At.cut
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
