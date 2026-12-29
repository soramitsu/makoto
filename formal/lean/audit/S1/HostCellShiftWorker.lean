import HostCellShiftWrite

/-! At the boundary after a full send, give the worker a single
    total allowance. The cursor pays for the shift, nested run and
    suffix bookkeeping. The ordinary call memory has the matching
    number of available frames. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (shiftKind usedOps usedPath)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def frames (m : Calls.State) (b : Raw.Budget) := {m with room := b.depth}

variable {p : Schema.Program} {f g : Func} {x : Route} {m : Calls.State} {s mid : Store}
    {b : Raw.Budget} {xs ys : List Int} {u k acc : Nat} {code : Raw.Block} {out : Calls.Good}

theorem Input.frames (h : Input p f g x m s mid xs u k acc) (b : Raw.Budget) :
    Input p f g x (frames m b) s mid xs u k acc :=
  ⟨h.site,h.lock,⟨h.caller.fn,h.caller.active,h.caller.views,h.caller.types⟩,
    h.write,h.ordinary,h.signature,h.ready,h.entry,h.counted⟩

def Next (p : Schema.Program) (x : Route) (total : Raw.Budget) (ticks left : Nat) : Prop :=
  let endAt := after x ticks
  let path := Raw.run Raw.machine p total endAt (replies left)
  endAt.ticks ≤ total.steps ∧
    if endAt.ticks+4 ≤ total.steps then
      path = (.running,again x ticks left) ∧
      (left = 0 → place Raw.machine (again x ticks left).live.stack = 47) ∧
      (0 < left → (again x ticks left).live = Complete.pending x.body x.inner 0)
    else path.1 = .abort .steps

def Outcome (p : Schema.Program) (g : Func) (x : Route) (m : Calls.State) (s mid : Store)
    (z : Worker.IOState emptyObs) (xs : List Int) (u k acc threshold : Nat)
    (code : Raw.Block) (total : Raw.Budget) : Prop :=
  let b := residual x total
  let clocked := frames m b
  budget (parent x) b = total ∧
    Raw.step Raw.machine p total {} (before x) = ⟨.call,.running,lift (parent x) (init code)⟩ ∧
    HostLive.Machine.perform p (localData clocked mid z) shiftKind =
      .ok {data := ⟨EchoWriteback.child clocked mid xs.length
        (Raw.Full.Goal.loaded g (EchoShiftInput.args xs k u)),z.world,z.tape⟩} ∧
    ((b.steps < threshold ∧ Limit p b (parent x) code (invoke p b code m.input xs u k)) ∨
      (Calls.prepare p g (EchoShiftInput.args xs k u) =
        some (Raw.Full.Goal.loaded g (EchoShiftInput.args xs k u)) ∧
       ∃ ys out t, Returned p b (parent x) code m.input xs ys u k out ∧
         out.state.ticks ≤ threshold ∧ Updated p clocked s mid z xs ys u k acc out t ∧
         Next p x total out.state.ticks (u-k)))

theorem next (lock : LockAt x.body) (source : Source x.inner x.j x.l)
    (run : Returned p b (parent x) code m.input xs ys u k out) :
    Next p x (budget (parent x) b) out.state.ticks (u-k) := by
  have paid : (after x out.state.ticks).ticks ≤ (budget (parent x) b).steps :=
    Nat.add_le_add_left run.within _
  refine ⟨paid,?_⟩
  split
  · rename_i enough
    refine ⟨control source _ _ enough,?_,?_⟩
    · intro zero
      rw [zero]
      exact recorded x lock _
    · intro more
      rw [again,if_pos more]
      rfl
  · exact refused source paid (Nat.lt_of_not_ge (by assumption)) _

theorem worker (h : Input p f g x m s mid xs u k acc) (shifts : EchoTyped.Shifts p)
    (z : Worker.IOState emptyObs) :
    ∃ code depth steps, g.body = some code ∧ 0 < depth ∧
      ∀ total : Raw.Budget, (before x).ticks < total.steps →
        x.saved.length+1+depth ≤ total.depth →
        Outcome p g x m s mid z xs u k acc steps code total := by
  obtain ⟨g',code,depth,steps,slot,body,run⟩ := allowance shifts h.ready h.entry.inside m.input
  cases Option.some.inj (h.write.target.found.symm.trans slot)
  refine ⟨code,max 1 depth,steps,body,by omega,fun total paid room => ?_⟩
  let b := residual x total
  have deep : max 1 depth ≤ b.depth := by simp only [b,residual]; omega
  have space : 0 < b.depth := by omega
  have equal := remaining paid (by omega : x.saved.length+1 < total.depth)
  have invoke := invokeStep h.site slot body space
  change Raw.step Raw.machine p (budget (parent x) (residual x total)) {} _ = _ at invoke
  rw [equal] at invoke
  have input := h.frames b
  have available : 0 < (frames m b).room := space
  refine ⟨equal,invoke,openCall input available z,?_⟩
  rcases run b (Nat.le_trans (Nat.le_max_right _ _) deep) (parent x) with fail|⟨ys,o,done,bound⟩
  · exact .inl fail
  · obtain ⟨prep,t,updated⟩ := writeback input available done z
    have steps := next (m := m) h.lock h.site done
    rw [show budget (parent x) b = total from equal] at steps
    exact .inr ⟨prep,ys,o,t,done,bound,updated,steps⟩

#print axioms next
#print axioms worker
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
