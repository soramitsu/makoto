import WindowsStdinCalls

/-! Spawn capture and join preserve the same handles, ownership ledger
    and return values on every replacement input stream. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {s : Calls.State} {cfg : Raw.Config Raw.Window}
    {b : Raw.Budget} {tr : Spawn.Transfer} {dst fid : Nat} {sizes : Sizes}
    {result : JoinResults} {ops : List Schema.Operand}

def transferInput (tr : Spawn.Transfer) (i : Calls.Oracle) : Spawn.Transfer :=
  {tr with parent := {tr.parent with input := i}}

def resultInput (r : JoinResults) (i : Calls.Oracle) : JoinResults :=
  ⟨withInput r.worker i, withInput r.parent i⟩

theorem captureInput (ok : Spawn.capture p s dst fid ops = some tr) (i : Calls.Oracle) :
    Spawn.capture p {s with input := i} dst fid ops = some (transferInput tr i) := by
  simp only [Spawn.capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok ⊢
  obtain ⟨a,caller,g,idx,body,fn,_,prior,_,pass,args,t,read,_,clear,u,init,rfl⟩ := ok
  exact ⟨a,caller,g,idx,body,fn,⟨⟩,prior,⟨⟩,pass,args,t,read,⟨⟩,clear,u,init,rfl⟩

theorem siteInput (ok : Spawn.atSite Raw.machine p cfg s = some tr) (i : Calls.Oracle) :
    Spawn.atSite Raw.machine p cfg {s with input := i} = some (transferInput tr i) := by
  simp only [Spawn.atSite,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok ⊢
  obtain ⟨_,aligned,ok⟩ := ok
  refine ⟨⟨⟩,aligned,?_⟩
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨pair,hit,ok⟩ := ok
  refine ⟨pair,hit,?_⟩
  split at ok <;> try contradiction
  exact captureInput ok i

theorem closeInput (shut : quiet p = true)
    (ok : close p b f sizes tr cfg s dst = some result) (i : Calls.Oracle) :
    close p b f sizes (transferInput tr i) cfg {s with input := i} dst =
      some (resultInput result i) := by
  obtain ⟨worker,parent⟩ := closed ok
  have run := enterInput shut worker i
  have finish := driveInput shut parent i
  unfold close
  simp only [transferInput,run]
  exact congrArg (fun a => match a with
    | Outcome.success out => some (JoinResults.mk (withInput result.worker i) out)
    | _ => none) finish

#print axioms captureInput
#print axioms siteInput
#print axioms closeInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
