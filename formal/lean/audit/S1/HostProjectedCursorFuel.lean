import HostProjectedCursorMirror

/-! For fixed initial memory the first successful fuel is exactly
    the number of recorded answers. Additional fuel gives the same
    output, control state and history, without another effect. -/
namespace Makoto.S1.Raw.Full.Recorded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S V E : Type} {cur : Cursor C} {m : Engine S V E} {p : Program}
    {f : Func} {b : Budget} {n i : Nat} {c z : Config C} {s t : S} {d : Reply S V}
    {out : Answer C S V}

theorem restart {j k : Nat} (path : Live cur m p f b i c s z t)
    (same : drive cur m p f b j z t = drive cur m p f b k z t) :
    drive cur m p f b (i+j) c s = drive cur m p f b (i+k) c s := by
  induction path with
  | here => simpa using same
  | more go _ ih =>
    obtain ⟨effect,shape,status,empty⟩ := go
    have room := unspent (.inl status)
    simp only [Nat.succ_add,drive,room,Bool.false_eq_true,if_false,effect,
      shape,if_true,status,empty]
    rw [ih same]

theorem enough {k : Nat} (ok : drive cur m p f b n c s = .success out)
    (large : out.choices.length ≤ k) :
    drive cur m p f b k c s = .success out := by
  obtain ⟨pos,short,_,read⟩ := indexed ok
  let j := out.choices.length - 1
  have last : j+1 = out.choices.length := by unfold j; omega
  obtain ⟨z,t,reply,cut,stepAt⟩ := read j (by omega)
  obtain ⟨_,_,room,hit,shape,next⟩ := stepAt
  obtain ⟨_,status,result,_,_,finish⟩ := next.resolve_left (fun run => by omega)
  have lift : ∀ a b', drive cur m p f b (a+1) z t = drive cur m p f b (b'+1) z t := by
    intro a b'
    simp only [drive,room,Bool.false_eq_true,if_false,hit,shape,if_true,status,result,finish]
  have lifted := restart cut.1 (lift (k-out.choices.length) (n-out.choices.length))
  rwa [show j + (k - out.choices.length + 1) = k by omega,
    show j + (n - out.choices.length + 1) = n by omega,ok] at lifted

#print axioms restart
#print axioms enough
end Makoto.S1.Raw.Full.Recorded
