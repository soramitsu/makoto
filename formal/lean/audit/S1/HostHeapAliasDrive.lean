import HostHeapAliasBranch

/-! Use the populated arm only when the actual oracle grants a cell.
    Either branch advances the allocation cursor by exactly one. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {r : Body} {x : Full.Value} {ids : List Nat}
    {n id fid : Nat} {w z : Window}

def ticks (r : Body) (grant : Bool) := 2 + (selectedArm r grant).length + 1
def frames (r : Body) (grant : Bool) := (selectedArm r grant).length + 4

theorem switchRun (sel : Selected p f a r) (fit : fits p false 64 a.ty x = true)
    (pos : machine.rest w = r.code.tail)
    (found : machine.fetch w = some (⟨switchOp r.arm,r.branch.1,r.branch.2⟩,z))
    (tail : machine.rest z = [⟨.Return none,r.ret.1,r.ret.2⟩])
    (grant : Bool) (valid : Good (optionAt f x n id ids grant)) :
    Run p f a o (point fid w [] 1) (optionAt f x n id ids grant)
      (result f x n id ids grant) (ticks r grant) ((selectedArm r grant).length+3) := by
  obtain ⟨chosen,observed⟩ := branch (x := x) (n := n) (id := id) (ids := ids) (o := o) sel grant
  have kept := chooseKept valid chosen
  have final := resume (fid := fid) (o := o) sel fit tail grant kept.1
  let dst := point fid (machine.start (selectedArm r grant)) [.block z] 2
  have room : dst.ticks ≤ ticks r grant := by
    change 2 ≤ 2 + _ + 1
    omega
  refine precede (d := dst) (advice := {arm := if grant then 0 else 1}) (mark := .enter)
    ?_ ?_ (validStep kept ?_ ?_) kept.1 room ?_ ?_ final
  · change effectAt machine (engine a o) p f _ [.block w] = _
    rw [effectAt,found]
    exact observed
  · cases grant <;>
      simp [Full.policy,point,erase,eraseFrame,eraseCont,pos,Body.code,switchOp,List.range_succ]
  · cases grant <;> rfl
  · cases grant
    · change x.owners ++ [] <:+ x.owners
      rw [List.append_nil]
      exact List.suffix_refl _
    · exact List.suffix_refl _
  · intro b _
    simp [spent,point,found,dst,Nat.lt_succ_iff]
  · intro b time
    rw [Static.fetched' (k := []) (c := point fid w [] 1) (b := b) rfl found time rfl]
    cases grant <;> rfl

theorem execution (sel : Selected p f a r) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) (valid : Good (beginState f x n (id::ids))) :
    Run p f a o (point fid (machine.start r.code) [] 0) (beginState f x n (id::ids))
      (result f x n id ids (o n)) (ticks r (o n)) (frames r (o n)) := by
  have pos := machine.init r.code
  have first : machine.fetch (machine.start r.code) =
      some (⟨request r.callee,r.init.1,r.init.2⟩,⟨r.code,1⟩) := rfl
  have alloc := draw (o := o) (n := n) (id := id) (ids := ids) sel fit live
  have active := effectKept valid alloc
  have finish := switchRun (fid := fid) (o := o) (w := ⟨r.code,1⟩) (z := ⟨r.code,2⟩) sel fit
    rfl rfl rfl (o n) active.1
  have planOk : plan p {} ⟨request r.callee,r.init.1,r.init.2⟩ = .next := by
    obtain ⟨g,fn,op⟩ := sel.target
    simp [plan,request,invoke,fn,Calls.opBody op]
  refine ordinary (rest := r.code.tail) pos first valid alloc ?_ rfl planOk
    (by simp [request]) (by simp [request]) ?_ finish
  · cases choice : o n <;> rfl
  · simp only [ticks]
    omega

#print axioms switchRun
#print axioms execution

end Makoto.S1.HostReserve.Shared.Alias
