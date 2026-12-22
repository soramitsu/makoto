import LoanLengthsMerged
import LoanLengthsMeaning

/-! At the actual relay suffix, the binder x4_p is backed by slot 0.
cw6_0 is the referent posted by the second call. The intervening index
installation keeps the complete record unchanged. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Merged
open Fixture Example Sequence Sequence.Demo
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 14000000

def dst : Place := ⟨0,[.field 1,.field 0]⟩
def src : Place := ⟨0,[.field 0,.field 0]⟩
def writeCheck := Op.index 5 1
def readCheck := Op.index 6 2
def relayNames : Scope where
  title := "main::relay"
  names i := if i = 0 then some "p" else none
  version _ := 4

theorem binders :
    ticket12.raw.binders[10]? = some "x4_p" ∧ ticket13.raw.binders[10]? = some "x4_p" ∧
    ticket12.raw.binders[9]? = some "cw6_0" ∧ ticket13.raw.binders[9]? = some "cw6_0" ∧
    ticket12.raw.root = 10 ∧ ticket13.raw.root = 10 ∧
    ticket12.raw.via = [9] ∧ ticket13.raw.via = [9] := by decide +kernel

structure SupportedSuffix (out s : Frame) : Prop where
  bound : ∃ x, s 0 = some x ∧ out 0 = some x
  writeGoal : Realized ticket12 s dst layout12 limit12 (handoff ticket12 s dst 9 out 0)
  writeStep : execute ⟨7,7⟩ s (writeCheck.cmd dst) = .ok (writeCheck.stage s)
  retained : writeCheck.stage s 0 = out 0
  readGoal : Realized ticket13 (writeCheck.stage s) src layout13 limit13
    (handoff ticket13 (writeCheck.stage s) src 9 out 0)
  readStep : execute ⟨7,8⟩ (writeCheck.stage s) (readCheck.cmd src) =
    .ok (readCheck.stage (writeCheck.stage s))

private theorem approvedWrite (t : Ticket)
    (h : t.check "main::relay#s7.bounds.1" "x4_p" layout12 limit12 = some ()) :
    writeCheck.admit good.types relaySig relayNames 7 dst t = some () := h

private theorem approvedRead (t : Ticket)
    (h : t.check "main::relay#s8.bounds.1" "x4_p" layout13 limit13 = some ()) :
    readCheck.admit good.types relaySig relayNames 8 src t = some () := h

theorem grounded {x y u v : Row} {out : Frame} {value : Value}
    (back : Return fanPlan (second x y u v) out (restored x y u v))
    (typed : Valid good.types relaySig.slots (restored x y u v))
    (posted : out 0 = some value) :
    SupportedSuffix out (restored x y u v) := by
  have dstLoan : whole 0 dst.root ∈ fanPlan.loans := List.mem_cons_self
  have srcLoan : whole 0 src.root ∈ fanPlan.loans := List.mem_cons_self
  have live := returnedValue back dstLoan posted
  obtain ⟨_,writeGoal⟩ := afterReturn (p := dst) (j := 9) grant12 rfl typed back dstLoan posted rfl rfl
  have approved : writeCheck.admit good.types relaySig relayNames 7 dst ticket12 = some () :=
    approvedWrite _ grant12
  obtain ⟨writeStep,after,_⟩ := executed approved typed rfl rfl ⟨7,7⟩
  obtain ⟨_,readGoal⟩ := afterReturn (p := src) (j := 9) grant13 rfl after back srcLoan posted rfl rfl
  have secondOK : readCheck.admit good.types relaySig relayNames 8 src ticket13 = some () :=
    approvedRead _ grant13
  obtain ⟨readStep,_⟩ := executed secondOK after rfl rfl ⟨7,8⟩
  exact ⟨⟨value,live,posted⟩,writeGoal,writeStep,live.trans posted.symm,readGoal,readStep⟩

def Grounded (s t : Frame) :=
  ∃ x y u v firstOut out,
    s = middle x y u v ∧
    Return fanPlan (middle x y u v) firstOut (first x y u v) ∧
    Regions.Core.run 7 between (first x y u v) = some (second x y u v) ∧
    Return fanPlan (second x y u v) out (restored x y u v) ∧
    Final good 6 (header (caller 2 2)) (arguments fanPlan (second x y u v)) out ∧
    SupportedSuffix out (restored x y u v) ∧
    Regions.Core.run 7 (Sequence.Demo.after 1) (restored x y u v) = some t

theorem everyReturn {s t : Frame} (init : Starts good.toWorld relaySig s)
    (final : Final good 7 relaySig s t) : Grounded s t := by
  obtain ⟨x,y,u,v,rfl⟩ := relayInputs init
  have ran := final.steps
  change Steps good 7 relaySig (relayBlock 1) (middle x y u v) t at ran
  cases ran with
  | call before target _ _ _ called returned rest =>
    cases before
    cases target
    obtain ⟨valid,_,actual⟩ := continuation (i := 7) (f := relaySig)
      total init.valid rfl rfl called returned
    have snap : forecast good fanPlan (middle x y u v) = some (first x y u v) := by rfl
    cases snap.symm.trans actual
    cases rest with
    | call prep lookup _ _ entry child back suffix =>
      obtain ⟨walk,ready,_⟩ := scanned (code := between) (loans := relaySig.formals)
        (t := second x y u v) valid rfl 7
      cases walk.symm.trans prep
      cases lookup
      obtain ⟨typed,finalChild,reply⟩ := continuation (i := 7) (f := relaySig)
        total ready rfl rfl child back
      have next : forecast good fanPlan (second x y u v) = some (restored x y u v) := by rfl
      cases next.symm.trans reply
      obtain ⟨argument,live⟩ := entry.live 0 List.mem_cons_self
      obtain ⟨_,posted,_⟩ := finalChild.returns.shape (param 0 true) List.mem_cons_self argument live
      cases suffix with
      | done last => exact ⟨x,y,u,v,_,_,rfl,returned,walk,back,finalChild,grounded back typed posted,last⟩

theorem actual {s : Frame} (init : Starts good.toWorld relaySig s) :
    ∃ t, Final good 7 relaySig s t ∧ Grounded s t ∧
      ∀ order, Allowed order → simulate good order 3 7 s = some t := by
  obtain ⟨_,t,final,_⟩ := total.2.2 7 relaySig rfl s init
  exact ⟨t,final,everyReturn init final,fun _ perm => final.replay rfl perm (by decide)⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths.Merged
