import HostTypedRejoinViews

/-! Across arbitrary ordinary parent prefixes, including deeper calls
    and returns, no new loan can refer to a transferred owner. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full Raw.Full.Calls
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {k : Nat} {s t : Calls.State} {p : Schema.Program} {d : Calls.Change}
    {f : Func} {b : Raw.Budget} {a z : Raw.Config Raw.Window}

theorem Fresh.identical (free : Fresh k s) (tags : t.tags = s.tags) : Fresh k t := by
  unfold Fresh
  rw [tags]
  exact free

theorem Fresh.statement {op : StmtKind} (free : Fresh k s)
    (books : k ∉ Calls.engine.books s)
    (ok : Calls.perform p s op = .ok d) : Fresh k d.data := by
  rcases stackMoves ok with ⟨dst,i,args,ghosts,g,rfl,fn,sig,_,_,_,_,x,stack⟩ |
    ⟨_,_,_,_,_,_,_,_,_,same,_⟩ | ⟨_,_,_,⟨_,_,same,_⟩ | ⟨_,_,_,x,popped⟩⟩ | ⟨_,_,same,_⟩
  · refine free.push (p := p) (dst := dst) (i := i) (args := args) (ghosts := ghosts) books ?_ stack
    obtain ⟨code,body⟩ := hasBody sig
    simp only [Calls.perform,Calls.reach,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,_,actual,idx,ok⟩ := ok
    cases Option.some.inj (fn.symm.trans idx)
    split at ok
    · rename_i op found
      rw [opBody found] at body
      contradiction
    split at ok
    · rename_i out found
      rw [(outputBody found).1] at body
      contradiction
    split at ok
    · rename_i read
      obtain ⟨_,_,_,_,_,decl⟩ := readParts read
      rw [(byteDeclParts decl).1] at body
      contradiction
    exact ok
  · exact free.identical same
  · exact free.identical same
  · intro tag mem
    exact free tag (by rw [popped]; exact List.mem_cons_of_mem _ mem)
  · exact free.identical same

theorem Fresh.effect (free : Fresh k s) (books : k ∉ Calls.engine.books s)
    (ok : effectAt Raw.machine Calls.engine p f s a.live.stack = .ok d) :
    Fresh k d.data := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact free.statement books ok
    cases ok; exact free
  · simp only [Calls.engine,Calls.branch,bindOk,reqOk,pureOk] at ok
    obtain ⟨_,quiet,e,done,rfl⟩ := ok
    apply free.identical
    simp only [State.tags,State.acts,List.map_cons]
    rw [tagSame fun i view => (branchSame (fun hit => by
      have := List.all_eq_true.mp quiet i hit
      simp_all) done).2]
  cases ok; exact free

theorem Fresh.live {n : Nat}
    (path : Live Raw.machine Calls.engine p f b n a s z t)
    (free : Fresh k s) (books : k ∉ Calls.engine.books s)
    (distinct : (Calls.engine.books s).Nodup) :
    Fresh k t ∧ k ∉ Calls.engine.books t ∧ (Calls.engine.books t).Nodup := by
  induction path with
  | here _ _ => exact ⟨free,books,distinct⟩
  | @more n c z s t d go later ih =>
    have first := checkedStep (f := f) (p := p) (keeps Calls.lawful go.1) distinct go.2.1 go.2.2.2
    exact ih (free.effect (a := c) books go.1)
      (fun mem => books (first.2.1.mem_iff.mp mem)) first.2.2.1

theorem separate {first u v : Raw.Config Raw.Window} {original mid : Calls.State}
    {tr : Spawn.Transfer} {n m : Nat}
    (site : Spawn.Site Raw.machine p first original tr)
    (before : Live Raw.machine Calls.engine p f b n a tr.parent u mid)
    (after : Live Raw.machine Calls.engine p f b m v mid z s) :
    Separate s tr := by
  intro i mem
  have split := List.nodup_append.mp site.parent.distinct
  have one := Fresh.live before (fresh.mpr (site.parent.aliases i mem))
    (fun seen => split.2.2 i seen i mem rfl) split.1
  exact fresh.mp (Fresh.live after one.1 one.2.1 one.2.2).1

#print axioms Fresh.identical
#print axioms Fresh.statement
#print axioms Fresh.effect
#print axioms Fresh.live
#print axioms separate
end Makoto.S1.Cooperative.Network.Typed.Rejoin
