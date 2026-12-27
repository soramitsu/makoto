import GateFixedResult
import DataScalarReplay

/-! A single canonical read for the two host executions, the remaining
    closed bodies and all scalar contract examples. No external body
    count, list of examples or polarity bit is supplied. -/
namespace Makoto.S1.GateRaw.Bundle
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

def check (p : Schema.Program) : Bool :=
  Release.shapeOK p && Entry.checkMain p && Goal.ExampleGoals.Scalar.declarations p &&
    p.fns.zipIdx.all fun (f,i) =>
      if i = 5 then f.requires.isEmpty && f.ensures.isEmpty && f.mayDiverge && decide (f.effects = [.Rand])
      else if i = 6 then true
      else if f.body.isSome then Goal.ScalarReplay.checked p f else true

def verify (bs : List UInt8) : Bool := (Release.decode bs).any check

def Others [Goal.Meaning] (p : Schema.Program) : Prop :=
  ∀ i f code, p.fns[i]? = some f → f.body = some code → i ≠ 5 → i ≠ 6 →
    Goal.ScalarReplay.Settled p i f code

structure Checked [Goal.Meaning] (p : Schema.Program) (f h : Func)
    (draw main : Raw.Config Raw.Window) : Prop where
  entry : p.entry = some 6
  drawFn : p.fns[5]? = some f
  mainFn : p.fns[6]? = some h
  startDraw : Raw.beginAt Raw.machine p 5 = some draw
  startMain : Raw.beginAt Raw.machine p 6 = some main
  drawFrame : Calls.prepare p f [] = some initial
  mainFrame : Calls.prepare p h [] = some Entry.blank
  drawDecl : f.requires = [] ∧ f.ensures = [] ∧ f.mayDiverge = true ∧ f.effects = [.Rand]
  mainDecl : h.requires = [] ∧ h.ensures = [] ∧ h.mayDiverge = true ∧ h.effects = [.Io,.Rand]
  drawReturns : Release.MayReturn p f draw
  mainReturns : Entry.Success p f h main
  allDraw : Entry.EveryDraw p f draw
  allMain : Entry.Every p h main
  fixed : ∀ (obs : Obs) (w : World) (tape : Machine.Tape obs),
    Entry.Fixed.Criterion (Entry.Fixed.result p f 5 2 initial draw w tape)
      (Entry.Fixed.result p h 6 3 Entry.blank main w tape) w tape
  otherBodies : Others p
  examples : Goal.ExampleGoals.Scalar.Verified p
  declarations : p.specFns = [] ∧ p.lemmas = []

theorem sound [Goal.Meaning] {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f h draw main, (∀ q, Raw.Represents bs q ↔ q = p) ∧ Checked p f h draw main := by
  unfold verify at ok
  cases dec : Release.decode bs with
  | none => simp [dec] at ok
  | some p =>
    simp only [dec,Option.any_some,check,Goal.ExampleGoals.Scalar.declarations,
      Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,and_assoc] at ok
    obtain ⟨drawOK,entryOK,specs,lemmas,examples,all⟩ := ok
    have unique : ∀ q, Raw.Represents bs q ↔ q = p := by
      have read : Raw.decodeAll bs = Release.decode bs := by
        simp only [Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
      exact Raw.uniqueAt (read.trans dec)
    have gate : Entry.verify bs = true := by simp [Entry.verify,dec,entryOK,drawOK]
    have draw : Release.verify bs = true := by simp [Release.verify,dec,drawOK]
    obtain ⟨p',f,h,c,same,entry,fn,mn,start,frame,_,fx,div,pre,post,every,returns,_⟩ := Entry.sound gate
    obtain ⟨q,g,z,other,idx,opened,init,completed,_⟩ := Release.sound draw
    have eq := (unique p').mp ((same p').mpr rfl)
    have eq' := (unique q).mp ((other q).mpr rfl)
    subst p' q
    rw [fn] at idx
    cases idx
    obtain ⟨f',g',sp,gp,decl,hosts⟩ := Release.shape drawOK
    have found := decl.main
    rw [fn] at found
    cases found
    obtain ⟨_,_,m⟩ := Entry.shape decl entryOK
    have foundMain := m.main
    rw [mn] at foundMain
    cases foundMain
    have drawDecl := all (f,5) (List.mk_mem_zipIdx_iff_getElem?.mpr fn)
    refine ⟨p,f,h,z,c,unique,entry,fn,mn,opened,start,init,frame,?_,⟨pre,post,div,fx⟩,completed,
      returns,Entry.everyDraw decl hosts opened,every,(fun _ => Entry.Fixed.criterion decl m hosts opened start),
      ?_,Goal.ExampleGoals.Scalar.verified (List.all_eq_true.mpr examples),specs,lemmas⟩
    · simpa [and_assoc] using drawDecl
    · intro i x code where' body a b
      have row := all (x,i) (List.mk_mem_zipIdx_iff_getElem?.mpr where')
      exact Goal.ScalarReplay.settled where' body (by simpa [a,b,body] using row)

#print axioms sound
end Makoto.S1.GateRaw.Bundle
