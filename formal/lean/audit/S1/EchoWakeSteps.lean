import EchoWake

/-! Blocking is the only additional step. Erasing the metadata from
    every other action gives a step of the task semantics. -/

namespace Makoto.S1.EchoWake
open Schema Tasks Raw.Full EchoCounter
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {d : Context} {s r : Scene} {z : Stage} {u : ServicePool}
  {f : Site → Stmt} {i tag : Nat} {q : Frame}

theorem sameFrame (z : Stage) (n : Nat) : localFrame n (post z) = localFrame n z := by
  cases z <;> rfl

theorem projects (start : Active d s) (step : Move d s r) :
    (s.pool = r.pool ∧ s.stage = .park false ∧ r.stage = .waiting) ∨
    Step d.machine (.running s.pool) (.running r.pool) := by
  have live := start.2
  cases step with
  | load found =>
    right
    exact .schedule live ((transition (a := .poll) (k := fun _ v => .test d.limit v)
      (m := d.machine) rfl found).mpr rfl)
  | @test u v b =>
    right
    apply Step.schedule live
    change Fire d.machine u mainId d.tag
      (.next (if checkLoad d.entry d.limit v then .stop else .park d.limit)) _
    simp only [decideAt]
    split <;> exact .next
  | consume | wake =>
    right
    exact .schedule live (.host (x := unit) trivial)
  | block => exact .inl ⟨rfl,rfl,rfl⟩
  | serve _ worker found =>
    right
    exact .schedule worker ((transition (a := .service) (k := fun _ _ => .notify)
      (m := d.machine) rfl found).mpr rfl)
  | signal _ worker => exact .inr (.schedule worker (.host (x := unit) trivial))
  | finish ne worker => exact .inr (.schedule worker (.finish ne))

theorem preserves (start : Active d s) (step : Move d s r) : Active d r := by
  constructor
  · rcases projects start step with ⟨same,_⟩ | scheduled
    · rw [← same]
      exact start.1
    · exact .step start.1 scheduled
  have live := start.2
  cases step with
  | load => exact continued
  | test | consume | wake => simp [parent,Pool.resume,Table.put]
  | block => exact live
  | serve ne _ _ =>
    simpa [served,after,Pool.resume,Pool.replaceCell,Table.put,Ne.symm ne] using live
  | signal ne _ =>
    simpa [Pool.resume,Table.put,Ne.symm ne,sameFrame] using live
  | finish ne _ =>
    simpa [retire,Table.put,Ne.symm ne] using live

theorem counter (ok : Valid d f) (active : Active d s) :
    ∃ x, s.pool.cells.read d.id = some ⟨.atomic,d.cell,word x⟩ := by
  obtain ⟨_,_,xs,_,_,_,found,_⟩ := record d.entry d.limit d.cell ok.2.1 ok.2.2 active.1
  exact ⟨total xs,found⟩

theorem numbered (ok : Valid d f) (active : Active d s)
    (live : s.pool.tasks.read i = some (.live tag q)) :
    i < s.pool.tasks.next ∧ job.legal i q := by
  obtain ⟨_,_,_,_,valid,_⟩ := record d.entry d.limit d.cell ok.2.1 ok.2.2 active.1
  exact ⟨(valid.ready live).1,(valid.ready live).2.1⟩

def Worker (u : ServicePool) :=
  ∃ i tag q, i ≠ mainId ∧ u.tasks.read i = some (.live tag q) ∧ (q = .serve ∨ q = .notify)

def needs (d : Context) : Stage → Prop
  | .test v false => checkLoad d.entry d.limit v = false
  | .park false | .waiting => True
  | _ => False

def Safe (d : Context) (s : Scene) := Active d s ∧ (needs d s.stage → Worker s.pool)

theorem outstanding (ok : Valid d f) {b : Bool} {x : Int}
    (active : Active d ⟨u,.load b⟩)
    (found : u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩)
    (stale : checkLoad d.entry d.limit (word x) = false) : Worker u := by
  obtain ⟨_,_,_,_,_,_,read,check,_⟩ :=
    atLoad (l := d.limit) ok.1 ok.2.1 ok.2.2 active.1 active.2
  rw [found] at read
  have eq := congrArg Tasks.Cell.value (Option.some.inj read)
  dsimp only at eq
  rw [← eq,stale] at check
  have owed : ¬settled job u.tasks := fun clear => Bool.false_ne_true (check.mpr clear)
  apply Classical.byContradiction
  intro none
  apply owed
  intro i t z live
  have legal := (numbered ok active live).2
  cases z with
  | serve => exact False.elim (none ⟨i,t,.serve,legal,live,.inl rfl⟩)
  | refused =>
    have eq : i = mainId := legal
    subst i
    have poll := active.2
    simp only [localFrame,live] at poll
    cases poll
  | _ => rfl

#print axioms projects
#print axioms outstanding
end Makoto.S1.EchoWake
