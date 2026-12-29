import DataErasedVarintPublicVerify

/-! Feed the reader the exact bytes from the writer, at the same
    arbitrary starting offset. Either reader mode must recover the
    input, even with arbitrary trailing bytes inside the read limit. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

variable {bs xs ys : List UInt8} {p : Program} {w r : Func} {wc rc : Block}
    {fuel a e : Nat} {u : UInt64} {c : Bool}

theorem readsWritten (shape : Shape (octets ys) a (encodingEnd a u))
    (minimal : Minimal (octets ys) a (encodingEnd a u))
    (value : eval (octets ys) a (encodingEnd a u) 0 = u.toNat)
    (space : encodingEnd a u ≤ e) (c : Bool) :
    AcceptedInput ys e a c ∧
    (stop (octets ys) (.int a) e (a+10)).num+1 = encodingEnd a u := by
  have size : encodingEnd a u - a ≤ 10 := by
    have bound := Varint.bound u.toNat
    unfold encodingEnd
    omega
  have max : eval (octets ys) a (encodingEnd a u) 0 ≤ 18446744073709551615 := by
    have range := u.toNat_lt
    omega
  have strict := accepts shape minimal space size max
  constructor
  · cases c
    · exact ⟨strict.1,.inl (.inl (by simp [Image.bool]))⟩
    · exact strict
  rw [stopAt shape space (by omega),Image.numInt]
  omega

def Pair (bs : List UInt8) (p : Program) (r : Func) (rc : Block) (xs : List UInt8)
    (e a : Nat) (u : UInt64) (first : Calls.Good) : Prop :=
  first.value = Full.number (encodingEnd a u) .Usize ∧ ∃ ys : List UInt8,
    slot first.memory.live.store 0 = buffer ys ∧
    Wrote (octets xs) (octets ys) a (encodingEnd a u) ∧
    ∀ c : Bool, Entry bs p 8 r rc (readArgs ys e a c) (fun second =>
      second.value = .node (.variant 3 0) [Full.number u.toNat .U64] ∧
      slot second.memory.live.store 2 = first.value)

theorem roundtrip (ok : inspect bs fuel = some (p,w,wc,r,rc))
    (small : xs.length < 2^64) (space : encodingEnd a u ≤ e) (end' : e ≤ xs.length) :
    Entry bs p 7 w wc (putArgs xs a u) (Pair bs p r rc xs e a u) := by
  have capacity : encodingEnd a u ≤ xs.length := by omega
  obtain ⟨unique,index,body,d,t,ready⟩ := putVarint ok small capacity
  refine ⟨unique,index,body,d,t,fun b depth steps n height => ?_⟩
  obtain ⟨first,run,⟨result,ys,data,same,shape,min,value⟩,post,safe⟩ := ready b depth steps n height
  refine ⟨first,run,⟨result,ys,data,same,fun c => ?_⟩,post,safe⟩
  have positive := (Varint.bound u.toNat).1
  have offset : a ≤ e := by unfold encodingEnd at space;omega
  have len : ys.length = xs.length := by simpa [octets] using same.1
  obtain ⟨good,next⟩ := readsWritten shape min value space c
  obtain ⟨id',index',body',d',t',ready'⟩ :=
    readVarint (xs := ys) (c := c) ok (by omega) offset (by omega)
  refine ⟨id',index',body',d',t',fun b' depth' steps' n' height' => ?_⟩
  obtain ⟨second,exec,actual,promise,sound⟩ := ready' b' depth' steps' n' height'
  rcases actual with ⟨_,hit,pos,_⟩|⟨bad,_⟩
  · rw [next,value] at hit
    rw [next,← result] at pos
    exact ⟨second,exec,⟨hit,pos⟩,promise,sound⟩
  exact (bad good).elim

#print axioms readsWritten
#print axioms roundtrip
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
