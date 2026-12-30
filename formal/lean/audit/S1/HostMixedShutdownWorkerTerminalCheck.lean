import HostMixedShutdownWorkerTerminalFinish

/-! A finite check of one actual counter continuation. No choice
    of a sample counter word occurs in this check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

def cursor : Raw.Frame Raw.Window → Option Raw.Block
  | ⟨7,[.block ⟨body,7⟩],false,false⟩ => some body
  | _ => none

def frame (p : Schema.Program) (b : Raw.Budget) (e : Continuous.Counter) (g : Func)
    (y : Int) : Bool :=
  EchoClose.accepts p && (state e).calls.live.fid == 7 &&
  (state e).calls.live.views.isEmpty && EchoReceive.declared p g && EchoClose.layout p g &&
  e.after.ticks == e.before.ctrl.ticks+1 && decide (e.after.ticks + 7 + (decide (y ≠ 0)).toNat ≤ b.steps) &&
  (e.before.aux 1).isSome && (e.before.aux 9).isNone && (e.before.aux 14).isNone &&
  aligned b e.after (state e) && eng.shape p g (state e)

def slots (e : Continuous.Counter) (y : Int) :=
  (initial e).locals[3]? == some (EchoCounter.word y) &&
  decide (37 < (initial e).locals.length) &&
  (initial e).locals.all (fun v => v.owners.isEmpty) &&
  (state e).calls.live.back.isEmpty && !(state e).calls.saved.isEmpty

def check (p : Schema.Program) (b : Raw.Budget) (y : Int) (e : Continuous.Counter) : Bool :=
  (p.fns[7]?).any fun g =>
    frame p b e g y && slots e y && (cursor e.after.live).any fun code =>
      (EchoClose.spans (code.drop 4)).isSome &&
      (ending p b e g code (decide (y ≠ 0)).toNat).isSome

private theorem readCursor (hit : cursor e.after.live = some code) :
    e.after.live = ⟨7,[.block ⟨code,7⟩],false,false⟩ := by
  unfold cursor at hit
  split at hit <;> cases hit
  assumption

private theorem readSpans (hit : EchoClose.spans (code.drop 4) = some sp) :
    code.drop 4 = EchoClose.suffix sp := by
  unfold EchoClose.spans at hit
  split at hit <;> cases hit
  rename_i same
  rw [same]
  rfl

theorem checked (ok : check p b y e = true) :
    ∃ g code sp z, Ready p b e g code sp y ∧
      ending p b e g code (decide (y ≠ 0)).toNat = some z := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨g,idx,⟨valid,held⟩,code,atCode,⟨sp,site⟩,z,done⟩ := ok
  simp only [frame,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,
    decide_eq_true_eq,Option.isNone_iff_eq_none] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨yes,actor⟩,views⟩,decl⟩,layout⟩,paid⟩,room⟩,one⟩,left⟩,right⟩,align⟩,shape⟩ := valid
  simp only [slots,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.isEmpty_iff,Bool.not_eq_true'] at held
  obtain ⟨⟨⟨⟨waiter,cap⟩,clean⟩,back⟩,waiting⟩ := held
  refine ⟨g,code,sp,z,⟨yes,⟨idx,actor,views,decl⟩,layout,readSpans site,readCursor atCode,
    by omega,room,one,left,right,align,shape,waiter,cap,?_,back,?_⟩,done⟩
  · exact fun _ v h => clean v (List.mem_of_getElem? h)
  intro empty
  simp [empty] at waiting

#print axioms checked

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
