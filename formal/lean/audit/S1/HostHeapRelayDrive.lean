import HostHeapRelayBranch

/-! Count the actual charged instructions, including both sides of a
    returning call. The paths agree on one allocation draw. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {r : Body} {x : Full.Value} {ids : List Nat}
    {fuel count depth n id fid : Nat} {w z : Window}

def ticks (count : Nat) (grant : Bool) := 2 + charged count grant + 1
def frames (count : Nat) (grant : Bool) := charged count grant + 4

theorem switchRun (sel : Header p f a r fuel count depth) (fit : fits p false 64 a.ty x = true)
    (pos : machine.rest w = r.code.tail)
    (found : machine.fetch w = some (⟨switchOp r.arm,r.branch.1,r.branch.2⟩,z))
    (tail : machine.rest z = [⟨.Return none,r.ret.1,r.ret.2⟩])
    (grant : Bool) (valid : Good (optionAt f x n id ids grant)) :
    Run (depth+1) p f a o (point fid w [] 1) (home (optionAt f x n id ids grant))
      (home (result f x n id ids grant)) (ticks count grant) (charged count grant+3) := by
  obtain ⟨chosen,observed⟩ := branch (x := x) (n := n) (id := id) (ids := ids) (o := o) sel grant
  have kept := chooseKept valid chosen
  have final := resume (fid := fid) (o := o) sel fit tail grant kept.1
  let dst := point fid (machine.start (selectedArm r grant)) [.block z] 2
  have room : dst.ticks ≤ ticks count grant := by
    change 2 ≤ 2 + _ + 1
    omega
  refine precede (d := dst) (t := home (Alias.entered f x n id ids grant)) (advice := {arm := if grant then 0 else 1}) (mark := .enter)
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
  · intro b _ time
    rw [Static.fetched' (k := []) (c := point fid w [] 1) (b := b) rfl found time rfl]
    cases grant <;> rfl

theorem execution (sel : Header p f a r fuel count depth) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) (valid : Good (beginState f x n (id::ids))) :
    Run (depth+1) p f a o (point fid (machine.start r.code) [] 0) (home (beginState f x n (id::ids)))
      (home (result f x n id ids (o n))) (ticks count (o n)) (frames count (o n)) := by
  have pos := machine.init r.code
  have first : machine.fetch (machine.start r.code) =
      some (⟨request r.callee,r.init.1,r.init.2⟩,⟨r.code,1⟩) := rfl
  have alloc := draw (o := o) (n := n) (id := id) (ids := ids) sel fit live
  have active := effectKept valid alloc
  have finish := switchRun (fid := fid) (o := o) (w := ⟨r.code,1⟩) (z := ⟨r.code,2⟩) sel fit
    rfl rfl rfl (o n) active.1
  have planOk : plan p {} ⟨request r.callee,r.init.1,r.init.2⟩ = .next := by
    obtain ⟨g,fn,op⟩ := sel.target
    simp [plan,request,Raw.invoke,fn,Calls.opBody op]
  have plain : route p (request r.callee) = none := by
    obtain ⟨g,fn,op⟩ := sel.target
    simp [route,request,fn,Calls.opBody op]
  have reply := carried (active := []) (f := f) alloc plain (by simp [request]) (by simp [request])
  refine ordinary (rest := r.code.tail) (saved := []) pos first reply
    (by simp [request]) active ?_ rfl planOk ?_ finish
  · cases choice : o n <;> rfl
  · simp only [ticks]
    omega

#print axioms switchRun
#print axioms execution
end Makoto.S1.HostReserve.Shared.Relay
