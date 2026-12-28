import HostDepthPackage

/-! The released retry loop permits divergence. Its two helper
    bodies have independently checked termination thresholds. -/
namespace Makoto.S1.GateRaw.Bundle.Depth
open Schema Raw.Full HostLive HostReserve HostReserve.VC.Package.Depth
set_option autoImplicit false
set_option maxHeartbeats 4000000

def bound (i : Nat) : Nat := if i = 5 then 1 else if i = 6 then 2 else 0

def checks (p : Schema.Program) : Bool :=
  Bridge.declarations p && Machine.VC.Depth.quiet p && Drive.bodyless p &&
    p.fns.zipIdx.all fun (f,i) =>
      (if i = 5 ∨ i = 6 then f.params.isEmpty else true) &&
      f.body.all (Raw.Ceiling.scan p 64 (bound i))

def verify (bs : List UInt8) : Bool := (Release.decode bs).any (fun p => check p && checks p)

variable [Goal.Meaning] {bs : List UInt8} {p : Schema.Program}
  {f h : Func} {draw main : Raw.Config Raw.Window}

theorem drawRef (ok : Checked p f h draw main) : reference p 5 f draw initial 2 := by
  intro obs steps n w rs
  have safe := ok.allDraw obs w rs steps n
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ n draw
      ⟨Calls.boot f 5 initial ⟨steps,2⟩,w,rs⟩ with
  | rejected => rw [ran] at safe; exact ⟨safe,rfl⟩
  | success =>
    intro clause mem
    rw [ok.drawDecl.2.1] at mem
    contradiction

theorem mainRef (ok : Checked p f h draw main) : reference p 6 h main Entry.blank 3 := by
  intro obs steps n w rs
  have safe := ok.allMain obs w rs steps n
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p h ⟨steps,3⟩ n main
      ⟨Calls.boot h 6 Entry.blank ⟨steps,3⟩,w,rs⟩ with
  | rejected => rw [ran] at safe; exact ⟨safe,rfl⟩
  | success =>
    intro clause mem
    rw [ok.mainDecl.2.1] at mem
    contradiction

theorem complete (ok : Checked p f h draw main) (extra : checks p = true) (next : Nat) :
    VC.Package.AllGoals p next := by
  simp only [checks,Bool.and_eq_true,List.all_eq_true] at extra
  obtain ⟨⟨⟨decl,no⟩,hosts⟩,each⟩ := extra
  intro i g code idx body args good pre input
  have hit := each (g,i) (List.mk_mem_zipIdx_iff_getElem?.mpr idx)
  simp only [body,Option.all_some] at hit
  by_cases draw' : i = 5
  · subst i
    rw [ok.drawFn] at idx
    cases idx
    exact hostRow (depth := 2) decl no hosts ok.drawFn body hit.2 (by decide)
      ok.startDraw ok.drawFrame (by simpa using hit.1) ok.drawDecl.2.2.1 (drawRef ok) good
  by_cases main' : i = 6
  · subst i
    rw [ok.mainFn] at idx
    cases idx
    exact hostRow (depth := 3) decl no hosts ok.mainFn body hit.2 (by decide)
      ok.startMain ok.mainFrame (by simpa using hit.1) ok.mainDecl.2.2.1 (mainRef ok) good
  exact scalarRow decl no hosts idx body (by simpa [bound,draw',main'] using hit.2)
    (ok.otherBodies i g code idx body draw' main') good pre

theorem sound (ok : verify bs = true) :
    ∃ p f h draw main, (∀ q, Raw.Represents bs q ↔ q = p) ∧ Checked p f h draw main ∧
      ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  cases dec : Release.decode bs with
  | none => simp [verify,dec] at ok
  | some p =>
    simp only [verify,dec,Option.any_some,Bool.and_eq_true] at ok
    have read : Raw.decodeAll bs = some p := by
      simpa only [Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using dec
    obtain ⟨q,f,h,draw,main,unique,checked⟩ := Bundle.sound (bs := bs)
      (by simp [Bundle.verify,dec,ok.1])
    have eq := (unique p).mp (Raw.represents read)
    subst q
    exact ⟨p,f,h,draw,main,unique,checked,fun next =>
      let goals := complete checked ok.2 next
      ⟨goals,VC.Package.equivalent.mp goals⟩⟩

#print axioms complete
#print axioms sound
end Makoto.S1.GateRaw.Bundle.Depth
