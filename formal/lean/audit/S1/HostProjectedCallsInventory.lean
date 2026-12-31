import HostProjectedCallsEntry

/-! Account for the active owner, all suspended callers and retired
    allocations at any live cut, even on a run that never returns.
    Only names drawn by the actual allocator are added to the ledger. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}
variable {bytes : List UInt8} {s : Store} {ticks : Nat} {why : Full.Fault}

variable {t : Config Window}

theorem grants (path : Live machine (engine obs a.oracle) p root a.budget n c m t z) :
    BoxOracle.Flow a.oracle (box m) (box z) := by
  induction path with
  | here => exact .refl _ _
  | more go _ ih =>
    rcases classified go.1 with old|projected
    · exact (HostReserve.effectFlow old).trans ih
    exact projected.1.trans ih

theorem inventory (ok : verify bytes a ids depth = some (p,root,s,code))
    (room : 0 < a.budget.depth) (paid : n ≤ a.fuel)
    (path : Live machine (engine obs a.oracle) p root a.budget n
      (Flow.initialAt a code) (start a root s) t z) :
    Ready p ids root a t z ∧ a.next ≤ z.next ∧
    (Calls.engine.books z.host.calls).Nodup ∧
    (∀ d, effectAt machine (engine obs a.oracle) p root z t.live.stack = .ok d →
      Full.Proposed (engine obs a.oracle) (start a root s) d) ∧
    ∃ issued, (start a root s).stock = issued ++ z.stock ∧
      BoxOracle.grants a.oracle z.next = BoxOracle.grants a.oracle a.next + issued.length ∧
      (Calls.engine.books z.host.calls).Perm (Calls.seen (Calls.viewsOf root) 0 a.args ++ issued) := by
  obtain ⟨_,fn,_,args,table,decl,_⟩ := verified ok
  have startReady := (opened ok room).1
  have now := preserved table path startReady
    (by simpa [HostBox.start,HostBox.initial] using paid)
  have opening := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input)
    (StaticVec.unpack args).1
  have shape : (engine obs a.oracle).shape p root (start a root s) = true :=
    (init decl fn args).frame.shape
  have unique : ((engine obs a.oracle).books (start a root s)).Nodup :=
    HostBox.fresh (by rw [opening.1]; exact opening.2) a.oracle a.next a.fuel
  obtain ⟨⟨_,perm,nodup,_⟩,_,next⟩ := Full.preserved (lawful obs a.oracle) path shape unique
  obtain ⟨le,issued,stock,count⟩ := grants (a := a) path
  change (start a root s).stock = issued ++ z.stock at stock
  have books (m : HostBox.Memory obs) :
      (engine obs a.oracle).books m = Calls.engine.books m.host.calls ++ m.stock :=
    HostBox.books a.oracle m
  rw [books,books,stock,← List.append_assoc] at perm
  rw [books] at nodup
  refine ⟨now,le,(List.nodup_append.mp nodup).1,next,issued,stock,count,?_⟩
  rw [← opening.1]
  apply List.perm_iff_count.mpr
  intro i
  have eq := perm.count_eq i
  rw [List.count_append,List.count_append (l₁ := Calls.engine.books
    (start a root s).host.calls ++ issued)] at eq
  exact Nat.add_right_cancel eq

#print axioms grants
#print axioms inventory
end Makoto.S1.HostReserve.Projected.CallsFlow
