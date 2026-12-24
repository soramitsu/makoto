import NestedLoanProgramClaims
import NestedLoanCall

/-! Execute all the local commands as checked S1 instructions. An
absent frame or an unsuccessful instruction remains a fault. -/
namespace Makoto.S1.Loans.Nested.Fixture.Bridge
open Regions.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Body := Code (Option Frame) Value

def step (id n : Nat) (cmd : Local) : Option Frame → Except Fault (Option Frame)
  | none => .error ⟨id,n,"invalid-frame",1⟩
  | some s => (execute ⟨id,n⟩ s cmd).map some

def emit (id : Nat) : Regions.Core.Locals → Body → Body
  | [], tail => tail
  | (n,cmd) :: rest, tail => .seq (.act (.checked (step id n cmd))) (emit id rest tail)

theorem wp_emit {env : Environment} {caller : Caller} {tail : Body}
    {id : Nat} {ls : Regions.Core.Locals} {s t : Frame} {post : Post (Option Frame) Value}
    (done : run id ls s = some t) (ok : wp env caller tail post (some t)) :
    wp env caller (emit id ls tail) post (some s) := by
  induction ls generalizing s with
  | nil => cases done; exact ok
  | cons a rest ih =>
    obtain ⟨n,cmd⟩ := a
    rw [run] at done
    cases h : execute ⟨id,n⟩ s cmd with
    | error => rw [h] at done; contradiction
    | ok u =>
      rw [h] at done
      rw [emit,wp,wp_checked]
      exact ⟨some u,by rw [step,h]; rfl,ih done⟩

def args (a d : List UInt8) (b c : UInt8) : Frame :=
  Mixed.install [(0,.array (a.map byte)),(1,byte b),(2,byte c),(3,.array (d.map byte))]

def HelperPre (copy : Bool) (s : Option Frame) :=
  ∃ a d b c, s = some (args a d b c) ∧ Fits a ∧ Fits d ∧ Required copy a d

def HelperResult (copy : Bool) (a d : List UInt8) (t : Frame) :=
  t 0 = some (.array ((if copy then d.take 1 ++ a.drop 1 else a).map byte)) ∧
  t 1 = some (byte 8) ∧ t 2 = some (byte 9) ∧ t 3 = some (.array (d.map byte))

private theorem readable (xs : List UInt8) : allowedAll .read (xs.map byte) = true := by
  induction xs with
  | nil => rfl
  | cons x xs rest =>
    change (true && allowedAll .read (xs.map byte)) = true
    rw [rest]; rfl

theorem checkedZero {s : Frame} {id n src dst : Nat} {xs : List UInt8}
    (slot : s src = some (.array (xs.map byte))) (lower : 0 < xs.length) :
    execute ⟨id,n⟩ s (.bounds dst (usize 0) ⟨src,[]⟩) =
      .ok (setSlot s dst (some (.num .usize 0))) := by
  have viewSlot : readView s ⟨src,[]⟩ =
      some ⟨.array (xs.map byte),some⟩ := by
    simp [readView,view,slot,descend,Value.allowed,readable]
  have arg : operand s (usize 0) = some (.scalar (.num .usize 0),s) := rfl
  simp [execute,arg,need,viewSlot,Value.elems,Bind.bind,Except.bind,List.ne_nil_of_length_pos lower]
  rfl

theorem helperRun (copy : Bool) (a d : List UInt8) (b c : UInt8)
    (fa : Fits a) (fd : Fits d) (pre : Required copy a d) :
    ∃ t, run plan.id (code copy 2 2).helper (args a d b c) = some t ∧
      HelperResult copy a d t := by
  cases copy with
  | false =>
    exact ⟨setSlot (setSlot (args a d b c) 1 (some (byte 8))) 2 (some (byte 9)),
      rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    obtain ⟨first,second⟩ := helperBounds a d b c fa fd pre
    let s := args a d b c
    let u := setSlot s 4 (some (.num .usize 0))
    let v := setSlot u 5 (some (.num .usize 0))
    have readA := checkedZero (s := s) (id := plan.id) (n := 0) (src := 0)
      (dst := 4) rfl first
    have readD := checkedZero (s := u) (id := plan.id) (n := 1) (src := 3)
      (dst := 5) rfl second
    dsimp only [u,s] at readA readD
    simp only [code,if_true,run,readA,readD]
    cases a with
    | nil => cases first
    | cons x xs =>
      cases d with
      | nil => cases second
      | cons y ys =>
        let w := setSlot v 6 (some (byte y))
        let t := setSlot w 0 (some (.array (byte y :: xs.map byte)))
        exact ⟨setSlot (setSlot t 1 (some (byte 8))) 2 (some (byte 9)),
          rfl,rfl,rfl,rfl,rfl⟩

end Makoto.S1.Loans.Nested.Fixture.Bridge
