import HostCellRelayCopy

/-! Replay the actual fork, the returned task option and the
    subsequent parent limit while retaining the unused host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q t : Start} {rs : Race.Tape} {xs : List Nat}
variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}

theorem offer (h : Scheduled p o s header launch z child) (rs : Race.Tape) :
    (Race.system p tape o).dispatch (later launch rs) =
      .spawn 14 (later child rs) (Mutex.Accept.back (later z rs)) := by
  have absent : atomic p root.budget launch 3 = none := by
    have ready (k : Start → Mutex.Act) :
        (atomic p root.budget launch 3).getD (k launch) = k launch := by
      have eq := h.approach.delegate k
      simp only [Mutex.combined,h.approach.frame,counterAct] at eq
      exact eq
    cases hit : atomic p root.budget launch 3 with
    | none => rfl
    | some value =>
      have a := ready (fun _ => .fault .limit)
      have b := ready (fun _ => .fault .invalid)
      rw [hit] at a b
      cases a.symm.trans b
  have time : (later launch rs).ctrl.ticks = 57 := h.approach.atCopy.ticks
  have id : (later launch rs).ctrl.live.fid = 10 := h.approach.atCopy.fid
  change Choices.route _ _ ((Mutex.combined p o (rest p (locateAt p o))).dispatch _) = _
  rw [delegate h.approach.frame absent]
  simp [rest,time,id,Mutex.Accept.dispatch,locate h.actual rs,Choices.route]

theorem resumed {j : Post.Task} {stop : Post.Config}
    (hit : Post.initialPart p j (Mutex.Accept.back z j) = some (Post.suspended z j stop))
    (rs : Race.Tape) :
    Post.initialPart p j (Mutex.Accept.back (later z rs) j) =
      some (Post.suspended (later z rs) j stop) := by
  simp only [Post.initialPart,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Node.mk.injEq,Post.suspended] at hit ⊢
  obtain ⟨_,ok,c,path,t,fr,eq,_,aux⟩ := hit
  exact ⟨(),ok,c,path,t,fr,eq,rfl,aux⟩

theorem converted {stop final : Post.Config} {yes : Bool}
    (h : Scheduled p o s header launch z child)
    (ok : Post.validate p z (Post.selected yes) = some (stop,final)) (rs : Race.Tape) :
    let sys := Race.system p tape o
    let v := later z rs
    let j := Post.selected yes
    sys.dispatch (Mutex.Accept.back v j) = .next (Post.suspended v j stop) ∧
      sys.dispatch (Post.suspended v j stop) = .fault .limit := by
  intro sys v j
  have post := (Post.fromSpawn h yes ok).1
  let u := Mutex.Accept.back v j
  have slots : u.aux = (Post.issuedTo j).slots := congrArg HostSpawn.Snapshot.slots post.reply
  have counter : counterAct p root.budget o u 3 = none := by
    unfold counterAct
    rw [slots]
    exact Post.noCounter (z := u) (Post.site55 (z := u) post.path)
  have id : u.ctrl.live.fid = 10 := h.callerId
  have cost : u.ctrl.ticks = 62 := post.started
  have moved : Post.convert p u = some (Post.suspended v j stop) := by
    have mu : u.aux 12 = some (.shared (.mutex 1)) := by rw [slots]; rfl
    have atom : u.aux 17 = some (.shared (.atomic 2)) := by rw [slots]; rfl
    have free : parentClear u.aux = true := by rw [slots]; rfl
    have ordinary : parentData u.data = true := h.memory
    simp only [Post.convert,mu,atom,id,free,ordinary,Bool.and_true]
    cases yes <;> exact resumed post.prefixRun rs
  refine ⟨?_,Choices.cutoff (z := v) post.path⟩
  change Choices.route _ u ((Mutex.combined p o (rest p (locateAt p o))).dispatch u) = _
  simp only [Mutex.combined,slots,counter]
  change Choices.route _ u (rest p (locateAt p o) u) = _
  simp [rest,cost,id,moved,Choices.route]

#print axioms offer
#print axioms resumed
#print axioms converted
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
