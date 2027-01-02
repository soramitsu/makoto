import WindowsPausesTyped
import WindowsPrefixConstruction

/-! Reconstruct both execution cursors from the actual spawn, option
    switch and yields. Both paths start at the original cursor, so
    the longer prefix suffices even if their histories differ. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
open Prefix (Agree grantReads closeInput deniedReads declinedInput)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def grantedCount (k : Nat) (p : Schema.Program) (entry : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (r : JoinResults) : Option Nat := do
  let f ← p.fns[entry]?
  let cfg ← Raw.beginAt Raw.machine p entry
  let store ← Calls.prepare p f args
  let tr ← Spawn.atSite Raw.machine p cfg (Calls.boot f entry store b input)
  let mid := following Raw.machine p b (solo 0 cfg) cfg
  let arm := enterArm Raw.machine p b mid
  let last ← scan p b k arm
  return grantReads p b tr last r

variable {p q : Schema.Program} {k entry fid n deniedFuel : Nat} {f : Func} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {r : JoinResults}

theorem atCountSource
    (ok : atCount k p entry b args input sizes = some (q,fid,f,r)) :
    p = q ∧ entry = fid := by
  simp only [atCount,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,prog,idx,_⟩ := ok
  exact ⟨prog,idx⟩

theorem atCountInput
    (ok : atCount k p entry b args input sizes = some (q,fid,f,r))
    (counted : grantedCount k p entry b args input r = some n)
    {i : Calls.Oracle} (same : Agree n input i) :
    ∃ (a c : Calls.Oracle) (h j : List Calls.State),
      atCount k p entry b args i sizes =
        some (q,fid,f,⟨Prefix.replace r.worker a h,Prefix.replace r.parent c j⟩) := by
  simp only [atCount,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,limits,g,atFn,cfg,init,store,prep,_,room,tr,read,h,choice,_,fits,
    last,steps,dst,join,_,space,result,done,_,agree,prog,idx,fn,rfl⟩ := ok
  have original : tr.parent.input = input := by
    rw [(Spawn.checked read).parent.update]
    rfl
  simp only [grantedCount,atFn,init,prep,read,steps,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.some.injEq] at counted
  rw [← counted,← original] at same
  obtain ⟨a,c,hw,hp,closedAt⟩ := closeInput done same
  refine ⟨a,c,hw,hp,?_⟩
  simp only [atCount,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  exact ⟨⟨⟩,limits,g,atFn,cfg,init,store,prep,⟨⟩,room,Stdin.transferInput tr i,
    Stdin.siteInput read i,h,choice,⟨⟩,fits,last,steps,dst,join,⟨⟩,space,
    ⟨Prefix.replace result.worker a hw,Prefix.replace result.parent c hp⟩,closedAt,⟨⟩,agree,prog,idx,fn,rfl⟩

def count (k : Nat) (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (r : JoinResults) (no : Invocation.Denial) : Option Nat := do
  let yes ← grantedCount k p entry b args input r
  return max yes (deniedReads p b no)

variable {no : Invocation.Denial}

theorem continuationsInput
    (ok : Invocation.continuations b args input deniedFuel (atCount k p entry b args input sizes) =
      some (q,fid,r,no))
    (counted : count k p entry b args input r no = some n)
    {i : Calls.Oracle} (same : Agree n input i) :
    ∃ (a c d : Calls.Oracle) (h j l : List Calls.State),
      Invocation.continuations b args i deniedFuel (atCount k p entry b args i sizes) =
        some (q,fid,⟨Prefix.replace r.worker a h,Prefix.replace r.parent c j⟩,
          {no with
            before := {no.before with input := i}
            capture := Stdin.transferInput no.capture i
            out := Prefix.replace no.out d l}) := by
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨q',j,g,result,ran,f,fn,cfg,init,store,prep,refusal,bad,prog,idx,rfl,rfl⟩ := ok
  simp only [count,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at counted
  obtain ⟨used,granted,rfl⟩ := counted
  obtain ⟨a,c,hw,hp,success⟩ := atCountInput ran granted (same.mono (Nat.le_max_left _ _))
  have bound : Agree (deniedReads q' b refusal) input i := by
    rw [← (atCountSource ran).1]
    exact same.mono (Nat.le_max_right _ _)
  obtain ⟨d,l,failed⟩ := declinedInput bad bound
  refine ⟨a,c,d,hw,hp,l,?_⟩
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq]
  exact ⟨q',j,g,⟨Prefix.replace result.worker a hw,Prefix.replace result.parent c hp⟩,
    success,f,fn,cfg,init,store,prep,_,failed,prog,idx,rfl,rfl⟩

#print axioms atCountSource
#print axioms atCountInput
#print axioms continuationsInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
