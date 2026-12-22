import LoanSummaryPut
import LoanLengthsFamily

/-! The two fan returns are abstract. Both must satisfy the fan
contract on the *actual* argument supplied to that call. Reinstating
only its returned root recovers the full saved caller each time. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open Sequence Sequence.Demo Example Fixture Lengths Lengths.Use Lengths.Merged
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 65536

variable {k : Nat}

def relayEnd (k : Nat) (x y u v : Row) : Frame :=
  let saved := Use.load.stage ((Use.late k).stage (restored x y u v))
  setSlot (setSlot saved 7 (some (byte 8))) 0 (some (answer k y u v))

theorem relay (claims : Claims.Obligations k) (pack : Batch) (x y u v : Row) :
    obligations (effects k) (atIndex k) 7 relaySig (oracle pack 7)
      (effects k 7 relaySig (middle x y u v)) (relayBlock k) (middle x y u v) := by
  rw [relayBlock,obligations]
  refine ⟨middle x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro out t child back
  have root : out 0 = some (Fixture.output true u v) := child
  have resumed : t = first x y u v := single back root
  subst t
  rw [obligations]
  refine ⟨second x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro next r called reply
  have written : next 0 = some
      (Fixture.output true (SourceValues.left u v) (SourceValues.changed y v)) := called
  have newState : r = restored x y u v := single reply written
  subst r
  refine ⟨relayEnd k x y u v,?_,⟨rfl,rfl⟩⟩
  have small := Use.necessary claims
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem outerValue {x y u v : Row} {out t : Frame}
    (post : effects k 7 relaySig (middle x y u v) out)
    (back : Return transfer (selected x y u v) out t) :
    t 0 = some (.array [payload x y,answer k y u v]) := by
  have root : out 0 = some (answer k y u v) := post.1
  let representative : Frame := fun _ => some (answer k y u v)
  have agree : ∀ l ∈ transfer.loans, l.exclusive = true → representative l.formal = out l.formal := by
    intro l mem ex
    simp only [transfer,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact root.symm
    · contradiction
  have read := congrArg (fun r => r.bind (fun w => w 0)) (installed back agree)
  exact read.symm

theorem dispatch (claims : Claims.Obligations k) (pack : Batch) (x y u v : Row) :
    obligations (effects k) (atIndex k) 8 (header (dispatcher 0)) (oracle pack 8)
      (effects k 8 (header (dispatcher 0)) (outerInput x y u v))
      ((atIndex k).code 8) (outerInput x y u v) := by
  have cert := Use.dispatch claims x y u v
  refine ⟨selected x y u v,relaySig,rfl,rfl,dispatchCall (k := k) cert,?_⟩
  intro out t reply back
  change effects k 7 relaySig (arguments transfer (selected x y u v)) out at reply
  rw [cert.passed] at reply
  exact ⟨t,rfl,outerValue reply back⟩

theorem closed (claims : Claims.Obligations k) (pack : Batch) :
    Closed (effects k) (atIndex k) (oracle pack) := by
  intro i f lookup s init
  match i with
  | 5 =>
    cases lookup
    exact leaf claims pack init
  | 6 =>
    cases lookup
    obtain ⟨x,y,rfl⟩ := callerInputs (copy := true) (reheader (d := (atIndex k).toWorld) init rfl)
    exact fan claims pack x y
  | 7 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := relayInputs (sameTable (d := (atIndex k).toWorld) rfl init)
    exact relay claims pack x y u v
  | 8 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs (reheader (d := (atIndex k).toWorld) init rfl)
    exact dispatch claims pack x y u v
  | 9 => cases lookup; exact ⟨s,rfl,rfl⟩
  | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction

theorem precise (complete : Guarantee (effects k) (atIndex k)) (x y u v : Row) :
    ∃ t, Result (effects k) (atIndex k) 8 (header (dispatcher 0)) (outerInput x y u v) t ∧
      t 0 = some (.array [payload x y,answer k y u v]) := by
  obtain ⟨t,result⟩ := complete.returns 8 (header (dispatcher 0)) rfl _ (initiated k x y u v)
  exact ⟨t,result,result.summary⟩

end Makoto.S1.Loans.Nested.Borrow.Summary
