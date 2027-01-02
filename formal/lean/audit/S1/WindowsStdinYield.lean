import WindowsStdinDeclined

/-! The switch, actual task yield, destination and ownership checks do
    not inspect input. Transport the fork through this precise schedule. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p q : Schema.Program} {entry fid : Nat} {f : Func} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {r : JoinResults}

theorem yieldAtInput (shut : quiet p = true)
    (ok : yieldAt p entry b args input sizes = some (q,fid,f,r)) (i : Calls.Oracle) :
    yieldAt p entry b args i sizes = some (q,fid,f,resultInput r i) := by
  simp only [yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok ⊢
  obtain ⟨_,limits,g,atFn,cfg,init,store,prep,_,room,tr,read,h,choice,_,fits,
    _,site,_,pause,dst,join,_,space,result,done,_,agree,prog,idx,fn,rfl⟩ := ok
  exact ⟨⟨⟩,limits,g,atFn,cfg,init,store,prep,⟨⟩,room,transferInput tr i,siteInput read i,
    h,choice,⟨⟩,fits,⟨⟩,site,⟨⟩,pause,dst,join,⟨⟩,space,resultInput result i,
    closeInput shut done i,⟨⟩,agree,prog,idx,fn,rfl⟩

theorem yieldAtSource (ok : yieldAt p entry b args input sizes = some (q,fid,f,r)) :
    p = q ∧ entry = fid := by
  simp only [yieldAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,prog,idx,_⟩ := ok
  exact ⟨prog,idx⟩

#print axioms yieldAtInput
#print axioms yieldAtSource
end Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
