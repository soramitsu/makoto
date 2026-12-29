import HostReaderEnter

/-! A caller can use the same credential reader several times and
    still branch or perform other host operations between calls. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Reader
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i : Nat} {f g : Func}
  {b : Raw.Budget} {args : List Full.Value} {slots : List Nat} {obs : Machine.Obs}
  {input : Calls.Oracle} {w : Effects.World} {code body : Block} {rows : List Obligation}

theorem checks {limit : Bool}
    (selected : selection p slots = true) (inside : 6 ∈ slots) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (ok : chain p (byCredential 6) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (bundle : TlsRows.Bundle p) (reader : TlsRows.Caller p g body rows)
    (decl : Credential.declared g = true) (test : accepts p body = true) (depth : 0 < b.depth) :
    Checks slots p i f code args input obs w b limit (allowance 17 code) (promises args) := by
  let H := allowance 17 code
  let I := timed p (byCredential 6) f i args b input 17 H
  refine ⟨live p g I H,?_,?_,?_⟩
  · intro s prep
    left; left
    apply restart
    · rw [machine.init]; exact ok
    · trivial
    · rw [machine.init]; exact initial s prep
    · simp [machine.init,room,H,allowance,ticks,pendingTicks]
  · rintro _ c m u _ ((here | loan) | leaf)
    · exact hasTime here
    · exact loan.early
    · exact leaf.time
  intro c m world inv state fresh rs
  rcases state with (⟨z,here,has⟩ | loan) | leaf
  · rcases single selected idx agree inv here fresh rs with done | transfer
    · exact timedStep (fun _ _ _ proof => Or.inl (Or.inl proof)) has done
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,tested,stack,left⟩ := transfer
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ z := by
      obtain ⟨r,l,_,stack',eq,_,length,_⟩ := here
      simp only [pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      simpa only [rest,paths] using length.2
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    apply enter (spine := spine) selected inside idx reader decl test depth inv rfl rfl found
      allowed left enough fresh rs
    intro u k world' early pending
    apply restart
    · rw [after]; exact tested
    · exact stack
    · rw [after]; exact pending
    · rw [after]; exact remaining _ early
  · exact step selected reader.fn reader.params bundle agree inv loan fresh rs
  · exact timedChildStep selected inv leaf fresh rs

#print axioms checks
end Makoto.S1.HostLive.StaticFlow.Sequence.Reader
