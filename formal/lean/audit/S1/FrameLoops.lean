import FrameActions

/-! The pre-head phase costs one tick. Testing the loop condition,
    entering the body and advancing back to the top cost none. -/
namespace NativeProof.Frames
open CoreExec RuntimeControl RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Program} {depth g : Nat} {k : Next} {r : Return} {s : Slots}
    {h b : List TStmt} {o : TOp}

theorem top (after : blocks p depth h (heads p depth h o b k r) r s g) :
    loops p depth h o b k r s (g+1) := by
  intro height enough
  cases height with
  | zero => omega
  | succ n =>
    obtain ⟨receipt,ran,post⟩ := after n (by omega)
    cases receipt with
    | returned v t m proof =>
      obtain ⟨bound,done⟩ := post
      refine ⟨.returned v t m (.headReturn proof), ?_, by omega, done⟩
      simp [loop,ticked,ran]
    | normal t m proof =>
      obtain ⟨bound,⟨no,stopped⟩|⟨yes,go⟩⟩ := post
      · refine ⟨.normal t m (.stop proof no), ?_, by omega, stopped⟩
        simp [loop,ticked,ran]
        split <;> simp_all <;> rename_i wrong <;> cases no.symm.trans wrong
      obtain ⟨receipt,body,post⟩ := go n (by omega)
      cases receipt with
      | returned v u j path =>
        obtain ⟨bound',done⟩ := post
        refine ⟨.returned v u j (.bodyReturn proof yes path), ?_, by omega, done⟩
        simp [loop,ticked,ran]
        split <;> simp_all <;> rename_i wrong <;> cases yes.symm.trans wrong
      | normal u j path =>
        obtain ⟨bound',again⟩ := post
        obtain ⟨receipt,more,post⟩ := again n (by omega)
        cases receipt with
        | normal z i rest =>
          obtain ⟨last,done⟩ := post
          refine ⟨.normal z i (.more proof yes path rest), ?_, by omega, done⟩
          simp [loop,ticked,ran]
          split <;> simp_all <;> rename_i wrong <;> cases yes.symm.trans wrong
        | returned w z i rest =>
          obtain ⟨last,done⟩ := post
          refine ⟨.returned w z i (.more proof yes path rest), ?_, by omega, done⟩
          simp [loop,ticked,ran]
          split <;> simp_all <;> rename_i wrong <;> cases yes.symm.trans wrong

end NativeProof.Frames
