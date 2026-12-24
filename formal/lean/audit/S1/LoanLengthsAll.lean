import LoanLengthsOuter

/-! Discharge the sequence preconditions using the complete set of
source obligations. In the mathematical frame model an isolated put
entry can exceed the size of a machine word. For such entries the
source domain is inapplicable and the local dynamic proof is retained.
Calls from fan always use two elements and satisfy the source domain. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Use
open Sequence Sequence.Demo Sequence.Certificates.Link Example Fixture
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

variable {k : Nat} {ts : Table} {f : Proc} {s u : Frame} {p : Place} {op : Op}
  {n : Nat} {rest : Regions.Core.Locals}

theorem checkedThen (tested : Transport.Checked ts f s p op)
    (next : scan ts f.slots f.formals rest (op.stage s) = some u) :
    scan ts f.slots f.formals ((n,op.cmd p)::rest) s = some u := by
  rw [scan,tested.tested,Option.bind_some]
  exact next

theorem checkedLast (tested : Transport.Checked ts f s p op)
    (next : (scan ts f.slots f.formals rest (op.stage s)).isSome = true) :
    (scan ts f.slots f.formals ((n,op.cmd p)::rest) s).isSome = true := by
  rw [scan,tested.tested,Option.bind_some]
  exact next

theorem represented {xs : List Value} (typed : Typed types (.Slice u8) (.array xs)) :
    ∃ ys, xs = List.map byte ys := by
  cases typed with
  | slice ok =>
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨b,rfl⟩ := Example.octet (ok x List.mem_cons_self)
      obtain ⟨ys,rfl⟩ := ih (fun t mem => ok t (List.mem_cons_of_mem _ mem))
      exact ⟨b::ys,rfl⟩

theorem helperChecked (claims : Claims.Obligations k) (init : Starts (atIndex k).toWorld
    (header (helper true)) s) :
    conditions (atIndex k) 5 (header (helper true)) ((atIndex k).code 5) s := by
  change (scan types (helper true).slots (helper true).formals (helper true).setup s).isSome = true
  have input := reheader (e := world true) init rfl
  obtain ⟨a,d,b,c,eq,ta,td,positive⟩ := helperInputs input
  obtain ⟨aa,rfl⟩ := represented ta
  obtain ⟨dd,rfl⟩ := represented td
  by_cases sized : SourceValues.Small aa ∧ SourceValues.Small dd
  · obtain ⟨left,right⟩ := positive rfl
    have pa : aa ≠ [] := by simpa using left
    have pd : dd ≠ [] := by simpa using right
    have checked := put claims b c sized.1 sized.2 pa pd
    subst s
    have tail : (scan types (header (helper true)).slots (header (helper true)).formals
        ((helper true).setup.drop 2) (zeroD.stage (zeroA.stage (data aa dd b c)))).isSome = true := by
      cases aa <;> cases dd <;> first | contradiction | rfl
    exact checkedLast (n := 0) checked.left (checkedLast (n := 1) checked.right tail)
  · have prior := leaf input
    change (scan types (helper true).slots (helper true).formals (helper true).setup s).isSome = true at prior
    exact prior

theorem fanChecked (claims : Claims.Obligations k) (x y : Row) :
    conditions (atIndex k) 6 (header (caller 2 2)) ((atIndex k).code 6) (input x y) := by
  have cert := fan claims x y
  refine ⟨saved x y,header (helper true),?_,rfl,fanCall (k := k) cert,fun _ _ => rfl⟩
  exact checkedThen (n := 0) cert.first (checkedThen (n := 1) cert.next
    (checkedThen (n := 2) (rest := []) cert.last rfl))

theorem relayChecked (claims : Claims.Obligations k) (x y u v : Row) :
    conditions (atIndex k) 7 relaySig (relayBlock k) (middle x y u v) := by
  have cert := relay claims x y u v
  rw [relayBlock,conditions]
  refine ⟨middle x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro t h
  have snap : forecast (atIndex k) fanPlan (middle x y u v) = some (first x y u v) := by rfl
  cases snap.symm.trans h
  rw [conditions]
  refine ⟨second x y u v,header (caller 2 2),?_,rfl,rfl,?_⟩
  · exact checkedThen (n := 3) (rest := between.drop 3) cert.check1 rfl
  · intro q h
    have resume : forecast (atIndex k) fanPlan (second x y u v) = some (restored x y u v) := by rfl
    cases resume.symm.trans h
    have finish : (scan types relaySig.slots relaySig.formals ((after k).drop 2)
        (load.stage ((late k).stage (restored x y u v)))).isSome = true := by
      have small := cert.small
      have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact checkedLast (n := 7) cert.check2 (checkedLast (n := 8) cert.check3 finish)

theorem dispatchChecked (claims : Claims.Obligations k) (x y u v : Row) :
    conditions (atIndex k) 8 (header (dispatcher 0)) ((atIndex k).code 8) (outerInput x y u v) := by
  have cert := dispatch claims x y u v
  refine ⟨selected x y u v,relaySig,?_,rfl,dispatchCall (k := k) cert,fun _ _ => rfl⟩
  exact checkedThen (n := 0) cert.first (checkedThen (n := 1) (rest := []) cert.next rfl)

theorem covers (claims : Claims.Obligations k) : Sequence.Covers (atIndex k) := by
  intro i f lookup s init
  match i with
  | 5 =>
    change some (header (helper true)) = some f at lookup
    cases lookup
    exact helperChecked claims init
  | 6 =>
    change some (header (caller 2 2)) = some f at lookup
    cases lookup
    obtain ⟨x,y,rfl⟩ := callerInputs (copy := true) (reheader (d := (atIndex k).toWorld) init rfl)
    exact fanChecked claims x y
  | 7 =>
    change some relaySig = some f at lookup
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := relayInputs (sameTable (d := (atIndex k).toWorld) rfl init)
    change conditions (atIndex k) 7 relaySig (relayBlock k) _
    exact relayChecked claims x y u v
  | 8 =>
    change some (header (dispatcher 0)) = some f at lookup
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs (reheader (d := (atIndex k).toWorld) init rfl)
    exact dispatchChecked claims x y u v
  | 9 => cases lookup; rfl
  | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction

theorem viaObligations (claims : Claims.Obligations k) : Sequence.Entire (atIndex k) :=
  Sequence.entire (covers claims)

theorem released :
    Combined.Bound16 ∧
    Windows.CoreBytes.Projected Combined.packedCore Schema.decode Merged.p ∧
    (∀ q, Windows.CoreBytes.Projected Combined.packedCore Schema.decode q →
      Merged.graph q = some (series 1)) ∧
    Calls.Certified (Merged.carve Merged.p) good (Merged.oracle Merged.batch) ∧
    Sequence.Covers good ∧ Sequence.Entire good ∧
    ∀ s t, Starts good.toWorld relaySig s → Final good 7 relaySig s t → Merged.Grounded s t := by
  have claims := Combined.bound.obligations
  refine ⟨Combined.bound,Merged.projected,?_,Merged.allSites,covers claims,viaObligations claims,
    fun _ _ => Merged.everyReturn⟩
  intro q read
  cases Merged.projected.unique read
  exact Merged.received

end Makoto.S1.Loans.Nested.Borrow.Lengths.Use
