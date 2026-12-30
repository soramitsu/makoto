import DataErasedTableFailures
import DataErasedVarintPublicVerify

/-! A public varint call that returns early still satisfies its original
    contract. The alternative is a resource failure at exactly the same
    position as in the retained table. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7100000
attribute [local instance] wire

def OutcomeAt (bs : List UInt8) (p : Program) (i : Nat) (f : Func)
    (args : List Value) (b : Budget) (n : Nat) (post : Calls.Good → Prop) :=
  Transcript (Calls.entryAt (bs.length+1) bs i args b n)
    (Calls.enter (project p) i args b n) ∧
  ((∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
      post out ∧ Promises p f args out.memory.live.store out.value ∧
      Calls.Ensures p i args b n out) ∨
    ∃ site ticks, Calls.entryAt (bs.length+1) bs i args b n = .rejected .limit site ticks)

variable {bs xs : List UInt8} {p : Program} {w r : Func} {wc rc : Block}
    {fuel a e : Nat} {u : UInt64} {c : Bool} {i : Nat} {f : Func} {body : Block}
    {args : List Value} {post : Calls.Good → Prop}

theorem anyBudget (ok : inspect bs fuel = some (p,w,wc,r,rc))
    (enabled : keep i = true) (slot : p.fns[i]? = some f) (code : f.body = some body)
    (good : Static.Admissible p f args) (pre : Requires (project p) (Table.layout f) args)
    (b : Budget) (n : Nat)
    (transfer : ∀ out, Calls.Ensures p i args b n out →
      Promises (project p) (Table.layout f) args out.memory.live.store out.value →
      post out ∧ Promises p f args out.memory.live.store out.value) :
    OutcomeAt bs p i f args b n post := by
  obtain ⟨_,_,_,verified⟩ := (checked ok).verified
  obtain ⟨_,_,generated,valid⟩ := closure verified
  have read : decodeAt (bs.length+1) bs = some p := by
    simp only [verify,check,Erased.generate,exactRead,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at verified
    change decodeAll bs = some p
    grind only
  obtain ⟨link,result⟩ := Table.fromBytesAt read Calls.sureLend generated valid enabled slot code good pre b n
  refine ⟨link,?_⟩
  rcases result with ⟨out,done,table,runtime⟩ | limit
  · obtain ⟨returned,promise⟩ := transfer out runtime table
    exact .inl ⟨out,done,returned,promise,runtime⟩
  exact .inr limit

theorem anyPut (ok : inspect bs fuel = some (p,w,wc,r,rc))
    (small : xs.length < 2^64) (space : encodingEnd a u ≤ xs.length) (b : Budget) (n : Nat) :
    OutcomeAt bs p 7 w (putArgs xs a u) b n (WroteValue xs a u) := by
  have seen := checked ok
  obtain ⟨good,ready⟩ := putReady (a := a) (u := u) seen.putTable seen.wide small space
  refine anyBudget ok (by decide) seen.putSlot seen.putBody good ready b n ?_
  intro out runtime table
  have proof := (written (args := putArgs xs a u) (s := out.memory.live.store)
    (out := out.value) seen.putTable).mp table
  exact ⟨bytesWritten seen.put seen.putSlot runtime proof,(written seen.put).mpr proof⟩

theorem anyRead (ok : inspect bs fuel = some (p,w,wc,r,rc))
    (small : xs.length < 2^64) (start : a ≤ e) (end' : e ≤ xs.length)
    (b : Budget) (n : Nat) :
    OutcomeAt bs p 8 r (readArgs xs e a c) b n (ReadValue xs e a c) := by
  have seen := checked ok
  obtain ⟨good,ready⟩ := readReady (c := c) seen.readTable seen.wide small start end'
  refine anyBudget ok (by decide) seen.readSlot seen.readBody good ready b n ?_
  intro out runtime table
  have proof := (readBack (args := readArgs xs e a c) (s := out.memory.live.store)
    (out := out.value) seen.readTable).mp table
  obtain ⟨value,post⟩ := bytesRead seen.read seen.readSlot seen.result runtime proof
  exact ⟨value,(readBack seen.read).mpr post⟩

#print axioms anyBudget
#print axioms anyPut
#print axioms anyRead
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
