import LoanSummaryValues
import LoanLengthsAll

/-! The put contract is proved directly on its own local instructions.
Both slice lengths may vary independently. No particular fan caller is
required and no child summary is assumed. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open Sequence Sequence.Demo Example Fixture Lengths Lengths.Use Lengths.Merged
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536

variable {k : Nat} {s : Frame}

theorem leaf (claims : Claims.Obligations k) (pack : Batch)
    (init : Starts (atIndex k).toWorld (header (helper true)) s) :
    obligations (effects k) (atIndex k) 5 (header (helper true)) (oracle pack 5)
      (effects k 5 (header (helper true)) s) ((atIndex k).code 5) s := by
  have start := reheader (e := world true) init rfl
  obtain ⟨a,d,b,c,eq,ta,td,pos⟩ := helperInputs start
  obtain ⟨aa,rfl⟩ := represented ta
  obtain ⟨dd,rfl⟩ := represented td
  obtain ⟨left,right⟩ := pos rfl
  have pa : aa ≠ [] := by simpa using left
  have pd : dd ≠ [] := by simpa using right
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil pa
  obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil pd
  subst s
  let f := header (helper true)
  let t := data (x::xs) (y::ys) b c
  let u := zeroA.stage t
  let v := zeroD.stage u
  have tests : advance types f.slots f.formals t (zeroA.cmd ⟨0,[]⟩) = some u ∧
      advance types f.slots f.formals u (zeroD.cmd ⟨3,[]⟩) = some v := by
    by_cases sized : SourceValues.Small (x::xs) ∧ SourceValues.Small (y::ys)
    · have both := Use.put claims b c sized.1 sized.2 pa pd
      exact ⟨both.left.tested,both.right.tested⟩
    · exact ⟨indexZero (s := t) (n := 4) (i := 0) ta rfl rfl rfl rfl,
        indexZero (s := u) (n := 5) (i := 3) td rfl rfl rfl rfl⟩
  let loaded := setSlot v 6 (some (byte y))
  let changed := setSlot loaded 0 (some (.array (byte y :: xs.map byte)))
  let out := setSlot (setSlot changed 1 (some (byte 8))) 2 (some (byte 9))
  refine ⟨out,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  change (advance types f.slots f.formals t (zeroA.cmd ⟨0,[]⟩)).bind
    (Calls.run types f (oracle pack 5) ((helper true).setup.drop 1)) = some out
  rw [tests.1,Option.bind_some]
  change (advance types f.slots f.formals u (zeroD.cmd ⟨3,[]⟩)).bind
    (Calls.run types f (oracle pack 5) ((helper true).setup.drop 2)) = some out
  rw [tests.2,Option.bind_some]
  rfl

/-- The canonical reply is only a representative for return. Child
scratch slots, which are not in the summary, do not leak into fan. -/
def putReply (x y : Row) := data [y.a,x.b] [y.a,y.b] 8 9

theorem putReturn {x y : Row} {out t : Frame}
    (reply : effects k 5 (header (helper true)) (callArgs x y) out)
    (back : Return plan (saved x y) out t) :
    t 0 = some (Fixture.output true x y) := by
  obtain ⟨a,b,c,_⟩ := reply
  have agree : ∀ l ∈ plan.loans, l.exclusive = true → putReply x y l.formal = out l.formal := by
    intro l mem ex
    simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact a.symm
    · exact b.symm
    · exact c.symm
    · contradiction
  have read := congrArg (fun r => r.bind (fun w => w 0)) (installed back agree)
  exact read.symm

theorem fan (claims : Claims.Obligations k) (pack : Batch) (x y : Row) :
    obligations (effects k) (atIndex k) 6 (header (caller 2 2)) (oracle pack 6)
      (effects k 6 (header (caller 2 2)) (input x y)) ((atIndex k).code 6) (input x y) := by
  have cert := Use.fan claims x y
  refine ⟨saved x y,header (helper true),rfl,rfl,fanCall (k := k) cert,?_⟩
  intro out t reply back
  exact ⟨t,rfl,putReturn reply back⟩

end Makoto.S1.Loans.Nested.Borrow.Summary
