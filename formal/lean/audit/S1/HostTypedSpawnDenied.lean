import HostTypedForkTransfer
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {p : Schema.Program} {tr : Transfer} {s : Calls.State}
    {cfg : Raw.Config Raw.Window} {x : System Raw.Window Raw.Full.Value}
    {b : Raw.Budget} {a : Network.Answer Raw.Full.Value}

/-- The task identity is kept by the scheduler. On a declined launch
    there is no identity. Every owner passed as an argument is dropped
    immediately. The parent retains the same input stream and slots. -/
def decline (tr : Transfer) : Calls.State :=
  after tr.parent {tr.parent.live.store with
    retired := tr.args.flatMap Raw.Full.Value.owners ++ tr.parent.live.store.retired}

theorem declined (site : Captured p s tr) :
    Calls.shape p (decline tr) = true ∧
    (decline tr).live.store.locals = tr.parent.live.store.locals ∧
    (decline tr).input = s.input ∧ (decline tr).tags = s.tags ∧
    Calls.engine.gone (decline tr) =
      tr.args.flatMap Raw.Full.Value.owners ++ Calls.engine.gone tr.parent ∧
    (Calls.engine.books (decline tr)).Perm (Calls.engine.books s) ∧
    (Calls.engine.books (decline tr)).Nodup := by
  have gone : Calls.engine.gone (decline tr) =
      tr.args.flatMap Raw.Full.Value.owners ++ Calls.engine.gone tr.parent := by
    simp only [Calls.engine,Calls.State.acts,decline,after,List.flatMap_cons,List.append_assoc]
  have owned : Calls.engine.owned (decline tr) = Calls.engine.owned tr.parent := by
    simp only [Calls.engine,Calls.State.acts,decline,after,List.flatMap_cons,Calls.Act.ids]
  have books : (Calls.engine.books (decline tr)).Perm (Calls.engine.books s) := by
    refine List.Perm.trans ?_ site.parent.owners
    apply List.perm_iff_count.mpr
    intro i
    simp only [Engine.books,gone,owned,List.count_append]
    omega
  have input : tr.parent.input = s.input := by rw [site.parent.update]; rfl
  refine ⟨?_,rfl,input,?_,gone,books,books.nodup_iff.mpr site.before.2⟩
  · have good := site.parent.shape
    obtain ⟨f,_,idx,_⟩ := site.caller
    have key : tr.parent.live.fid = s.live.fid := by rw [site.parent.update]; rfl
    simp only [Calls.shape,Calls.State.acts,decline,after,List.all_cons,key,idx,typed] at good ⊢
    exact good
  · refine Eq.trans ?_ site.parent.tags
    simp only [Calls.State.tags,Calls.State.acts,decline,after,List.map_cons,Calls.tag]

theorem refused (read : atSite Raw.machine p cfg s = some tr)
    (live : x.pool.stop = .live) (atPC : x.stack x.pool.current.id = some cfg)
    (paid : a.localStep.failed = false) (room : x.pool.spent + 1 ≤ b.steps)
    (no : a.allocation = false) (codes : Codes Raw.Full.Value) :
    let y := tick Raw.machine p b codes x a
    y.pool = answer {x.pool with spent := x.pool.spent + 1} (.handle none) ∧
      (∀ i, i ≠ x.pool.current.id → y.stack i = x.stack i) ∧
      Calls.shape p (decline tr) = true ∧
      (Calls.engine.books (decline tr)).Perm (Calls.engine.books s) ∧
      (Calls.engine.books (decline tr)).Nodup := by
  obtain ⟨pool,rest⟩ := Fork.rejected (codes := codes) read live atPC paid room no
  obtain ⟨valid,_,_,_,_,accounts⟩ := declined (checked read).toCaptured
  exact ⟨pool,rest,valid,accounts⟩

#print axioms declined
#print axioms refused
end Makoto.S1.Cooperative.Network.Typed.Spawn
