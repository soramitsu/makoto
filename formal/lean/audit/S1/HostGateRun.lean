import HostCapacityEntry
import GateEntryResult

/-! Lift the fixed-depth Gate execution proofs to the full source
    contract domain. The selected slots include the nonzero predicate. -/
namespace Makoto.S1.HostLive.StaticFlow.GateRun
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program}

abbrev slots := [6,5,8]

def schedule (p : Schema.Program) :=
  selection p slots && Capacity.quiet p &&
    (p.fns[5]?.any fun f => f.body.any (Ceiling.scan p 96 1)) &&
    (p.fns[6]?.any fun f => f.body.any (Ceiling.scan p 96 2))

variable {f g h : Func} {sp gp mp : GateRaw.Spans} {selected : List Nat}

/-- The drawing loop needs its byte predicate but no enclosing entry. -/
theorem drawSafe [Meaning] (d : GateRaw.Typed.Decl p f g sp gp)
    (hosts : GateRaw.Drive.bodyless p = true) (diverges : f.mayDiverge = true)
    (post : f.ensures = []) (sel : selection p selected = true) (inside : 5 ∈ selected)
    (quiet : Capacity.quiet p = true) (lower : Ceiling.scan p 96 1 (GateRaw.drawCode sp) = true) :
    GateCover.Result p 5 := by
  have beginDraw := (GateRaw.begins d.toShape 0).1
  rw [← Raw.initial Raw.machine] at beginDraw
  obtain ⟨z,entered,_⟩ := Option.map_eq_some_iff.mp beginDraw
  apply Capacity.liftSafety (depth := 2) sel inside quiet d.main d.draw
    diverges d.args post entered d.start (by decide) lower
  intro obs w tape steps n
  have safe := GateRaw.Entry.everyDraw d hosts entered obs w tape steps n
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ n z
      ⟨Calls.boot f 5 GateRaw.initial ⟨steps,2⟩,w,tape⟩ with
  | rejected => rw [ran] at safe; exact safe
  | success => trivial

theorem mainSafe [Meaning] (d : GateRaw.Typed.Decl p f g sp gp)
    (main : GateRaw.Entry.Main p f h mp) (hosts : GateRaw.Drive.bodyless p = true)
    (sel : selection p selected = true) (inside : 6 ∈ selected)
    (quiet : Capacity.quiet p = true) (upper : Ceiling.scan p 96 2 (GateRaw.Entry.code mp) = true) :
    GateCover.Result p 6 := by
  have beginMain := (GateRaw.Entry.opening main 0).1
  rw [← Raw.initial Raw.machine] at beginMain
  obtain ⟨c,first,_⟩ := Option.map_eq_some_iff.mp beginMain
  apply Capacity.liftSafety (depth := 3) sel inside quiet main.main main.body
    main.diverge main.params main.post first main.start (by decide) upper
  intro obs w tape steps n
  have safe := GateRaw.Entry.every d main hosts first obs w tape steps n
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p h ⟨steps,3⟩ n c
      ⟨Calls.boot h 6 GateRaw.Entry.blank ⟨steps,3⟩,w,tape⟩ with
  | rejected => rw [ran] at safe; exact safe
  | success => trivial

theorem both [Meaning] {bs : List UInt8}
    (ok : GateRaw.Entry.verify bs = true)
    (unique : ∀ q, Represents bs q ↔ q = p)
    (cover : GateCover.Cover p) (test : schedule p = true) :
    GateCover.Result p 5 ∧ GateCover.Result p 6 := by
  obtain ⟨q,f,g,h,sp,gp,mp,eq,d,hosts,main⟩ := GateRaw.Entry.identify ok
  have same := (unique q).mp ((eq q).mpr rfl)
  subst q
  obtain ⟨_,draw⟩ := cover.draw
  have idx := draw.fn
  rw [d.main] at idx
  cases idx
  simp only [schedule,d.main,d.draw,main.main,main.body,Option.any_some,Bool.and_eq_true] at test
  obtain ⟨⟨⟨selected,quiet⟩,lower⟩,upper⟩ := test
  exact ⟨drawSafe d hosts draw.divergence draw.ensures selected (by simp [slots]) quiet lower,
    mainSafe d main hosts selected (by simp [slots]) quiet upper⟩

#print axioms drawSafe
#print axioms mainSafe
#print axioms both
end Makoto.S1.HostLive.StaticFlow.GateRun
