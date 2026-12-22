import CombinedTable

/-! Obtain the full loan semantics at reached calls in the mixed table.
    The prefix, previous iterations and parent invocations are real runs.
    Only the outermost input needs an admission premise. -/
namespace Makoto.S1.Linear.Combined
open Bridge Emit Owned Mutable Mutable.OpenLoans
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {ds : Linear.Table} {id root : Nat} {f g : Fn} {old s input t out : State}
    {c : OpenLoans.Site} {v : Int} {inv : Inventory} {p : Schema.Program}

theorem transfer (read : Accepted p ds) (m : Matches (ds.map erase) inv) (valid : Valid inv.goals)
    (adm : Admitted (ds.map erase) root input) (stack : OpenLoans.Stack (ds.map erase) root input id old)
    (atFn : (ds.map erase)[id]? = some (.proc f)) (path : OpenLoans.At (ds.map erase) id f old c s) :
    OpenLoans.Ready (ds.map erase) id f old c s ∧ ∃ g, Transfer (ds.map erase) id f old c s g := by
  have hit := ready m valid atFn (entered m valid adm stack) path
  obtain ⟨_,g,target,mode,loans⟩ := Combined.linked read atFn (member path)
  have no : NoAlias c := ⟨Owned.disjoint loans,fun k i mem =>
    ⟨(edit_ok loans mem).2.2.2,fun _ _ arg eq => exclusive loans mem arg eq⟩⟩
  obtain ⟨⟨entry,held⟩,prepared⟩ := Option.isSome_iff_exists.mp hit.prepared
  obtain ⟨init,rfl,rfl⟩ := (prepare_iff loans).mp prepared
  have start : incoming c.args s = Bridge.actual s (argsOf c.args) := by simp [incoming,prepared,argsOf]
  have safe := Mutable.correct m valid
  have pos : (Mutable.program (ds.map erase)).lookup c.callee = function c.callee g := by simp only [Mutable.program,target]
  have precondition := hit.admitted
  rw [Admitted,pos] at precondition
  obtain ⟨tree,out,v,h,ran,_⟩ := safe.total c.callee _ hit.admitted (total _ _)
  rw [pos] at tree ran
  have child : Runs (ds.map erase) c.callee g g.body (incoming c.args s) out (.ret v) := ⟨h,ran⟩
  refine ⟨hit,g,target,mode,loans,no,init,prepared,start,precondition,tree,⟨out,v,child⟩,
    ⟨_,(exactReturn target hit.prepared).mpr ⟨out,v,child,rfl⟩⟩,
    fun _ => exactReturn target hit.prepared,?_⟩
  intro t w proof run
  have checked := safe.safe c.callee _ hit.admitted
  rw [pos] at checked
  obtain ⟨truth,good⟩ := checked t _ proof run
  obtain ⟨_,eq,post⟩ := good.resolve_left (by simp)
  cases eq
  exact ⟨truth,returned loans init post,hit.preserved _ _ (by rw [pos]; exact post)⟩


#print axioms transfer
end Makoto.S1.Linear.Combined
