import HostCellNestedProgram

/-! Recover the actual fetched instructions following the sender.
    Only source spans of the branch are irrelevant to the data steps.
    Control will use the exact spans recovered from the program. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (countOps countPath failure addition short)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {next j l : Span} {sp : EchoFrameCall.Spans}
    {m u out : Mem} {k : StmtKind} {adv : Raw.Advice} {stops : Bool}

def Source (inner : EchoHandoff.Inner) (a b : Span) : Prop :=
  EchoWriteback.kinds (inner.body.drop 9) =
    countOps a b ++ [(44,EchoWriteback.shiftKind)] ++ EchoWriteback.usedOps

theorem source (point : EchoHandoff.Bridge p f frame sender body next sp inner)
    (write : EchoWriteback.Site p f shift j l) : Source inner j l := by
  obtain ⟨code,whereAt,ops⟩ := write.instructions
  obtain ⟨loc,loop⟩ := point.loop
  unfold Worker.instructions at whereAt
  rw [point.worker.body] at whereAt
  change (do
    let ⟨.While [⟨.Let 19 (.Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize))),23,_⟩]
      (.Copy 19) _ _ body _,22,_⟩ ← body.loop.tail[11]? | none
    return body) = some code at whereAt
  rw [loop] at whereAt
  change some inner.body = some code at whereAt
  cases whereAt
  exact ops

theorem fetched {i site : Nat} (src : Source inner j l)
    (hit : (countOps j l ++ [(44,EchoWriteback.shiftKind)] ++ EchoWriteback.usedOps)[i]? =
      some (site,k)) : ∃ loc, inner.body[9+i]? = some ⟨k,site,loc⟩ := by
  rw [← src,EchoWriteback.kinds,List.getElem?_map,List.getElem?_drop] at hit
  obtain ⟨⟨op,number,loc⟩,whereAt,equal⟩ := Option.map_eq_some_iff.mp hit
  cases equal
  exact ⟨loc,whereAt⟩

theorem reframe (t : EchoReceive.Trace p (countPath j l stops) m out) (a b : Span) :
    EchoReceive.Trace p (countPath a b stops) m out := by
  simp only [countPath,countOps,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at t ⊢
  cases t with | step f t =>
  cases t with | step g t =>
  cases t with | step h t =>
  cases t with | step i t =>
  cases t with | step x t =>
  cases t with | @step _ _ _ _ _ u _ y t =>
  refine .step f (.step g (.step h (.step i (.step x (.step (t := u) ?_ ?_)))))
  · exact y
  · cases stops <;> exact t

def plain : StmtKind → Bool
  | .Let .. | .Assign .. | .If .. | .Break .. => true
  | _ => false

def update (m : Mem) (s : Store) : Mem := ⟨HostLive.Machine.put m.calls s,m.world,m.tape⟩

def Protected (s t : Store) : Prop :=
  s.locals[1]? = t.locals[1]? ∧ s.locals[2]? = t.locals[2]?

def Stable (input m : Mem) : Prop :=
  ∃ s, m = update input s ∧ Protected s input.calls.live.store

theorem quiet (allowed : plain k = true)
    (away : 1 ∉ Calls.touched k ∧ 2 ∉ Calls.touched k) (same : Stable m u)
    (run : HostLive.Machine.perform p u k = .ok ⟨out,adv,none⟩) : Stable m out := by
  obtain ⟨store,rfl,low⟩ := same
  have off : HostLive.Machine.marked p k = false := by cases k <;> first | rfl | contradiction
  rw [HostLive.Machine.perform,if_neg (by simp [off])] at run
  cases e : Calls.perform p (update m store).calls k with
  | error => rw [e] at run; contradiction
  | ok d =>
    rw [e,HostLive.Machine.ordinary] at run
    have result := congrArg (fun r : HostLive.Machine.Change emptyObs => r.data) (Except.ok.inj run)
    dsimp only at result
    rw [← result]
    cases k <;> try contradiction
    all_goals
      simp only [Calls.perform,bindOk,mustOk,reqOk,pureOk] at e
      obtain ⟨_,_,_,_,_,done,rfl⟩ := e
      exact ⟨_,rfl,((Calls.insideSame away.1 done).2).trans low.1,
        ((Calls.insideSame away.2 done).2).trans low.2⟩

#print axioms source
#print axioms reframe
#print axioms quiet
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
