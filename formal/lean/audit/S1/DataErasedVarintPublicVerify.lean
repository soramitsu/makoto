import DataErasedVarintPublicBytes

/-! The same six verified functions now expose independent entry points
    for any legal public slice, offset, payload and reader mode. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

def Entry (bs : List UInt8) (p : Program) (i : Nat) (f : Func) (code : Block)
    (args : List Value) (post : Calls.Good → Prop) :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧ f.body = some code ∧
  ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
    rank b (Interleaved.first i code) < n →
    ∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧
      post out ∧ Promises p f args out.memory.live.store out.value ∧
      Calls.Ensures p i args b n out

variable {bs xs : List UInt8} {p : Program} {w r : Func} {wc rc : Block}
    {fuel a e : Nat} {u : UInt64} {c : Bool}

structure Checked (bs : List UInt8) (fuel : Nat) (p : Program) (w : Func) (wc : Block)
    (r : Func) (rc : Block) : Prop where
  verified : ∃ f code rows, Varint.verify bs fuel = some (p,f,code,rows)
  putSlot : p.fns[7]? = some w
  putBody : w.body = some wc
  readSlot : p.fns[8]? = some r
  readBody : r.body = some rc
  result : resultType p = true
  wide : Goal.wide (project p) = true
  put : writer p w = true
  putTable : writer (project p) w = true
  read : reader p r = true
  readTable : reader (project p) r = true

theorem checked (ok : inspect bs fuel = some (p,w,wc,r,rc)) :
    Checked bs fuel p w wc r rc := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,code,rows⟩,verified,w,wslot,wc,wbody,r,rslot,rc,rbody,_,
    ⟨⟨⟨⟨⟨result,big⟩,put⟩,putTable⟩,read⟩,readTable⟩,rfl,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨⟨f,code,rows,verified⟩,wslot,wbody,rslot,rbody,result,big,put,putTable,read,readTable⟩

theorem putVarint (ok : inspect bs fuel = some (p,w,wc,r,rc))
    (small : xs.length < 2^64) (space : encodingEnd a u ≤ xs.length) :
    Entry bs p 7 w wc (putArgs xs a u) (WroteValue xs a u) := by
  have seen := checked ok
  obtain ⟨_,_,_,verified⟩ := seen.verified
  obtain ⟨good,ready⟩ := putReady (a := a) (u := u) seen.putTable seen.wide small space
  have finite : w.mayDiverge = false := (of_decide_eq_true
    ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp seen.put).1).1).2.2.1
  obtain ⟨d,t,run⟩ := member verified (by decide) seen.putSlot seen.putBody finite good ready
  refine ⟨(closure verified).1,seen.putSlot,seen.putBody,d,t,fun b depth time n height => ?_⟩
  obtain ⟨out,exec,spec,runtime⟩ := run b depth time n height
  have proof := (written (args := putArgs xs a u) (s := out.memory.live.store)
    (out := out.value) seen.putTable).mp spec
  exact ⟨out,exec,bytesWritten seen.put seen.putSlot runtime proof,
    (written seen.put).mpr proof,runtime⟩

theorem readVarint (ok : inspect bs fuel = some (p,w,wc,r,rc))
    (small : xs.length < 2^64) (start : a ≤ e) (end' : e ≤ xs.length) :
    Entry bs p 8 r rc (readArgs xs e a c) (ReadValue xs e a c) := by
  have seen := checked ok
  obtain ⟨_,_,_,verified⟩ := seen.verified
  obtain ⟨good,ready⟩ := readReady (c := c) seen.readTable seen.wide small start end'
  have finite : r.mayDiverge = false := (of_decide_eq_true
    ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp seen.read).1).1).2.2.1
  obtain ⟨d,t,run⟩ := member verified (by decide) seen.readSlot seen.readBody finite good ready
  refine ⟨(closure verified).1,seen.readSlot,seen.readBody,d,t,fun b depth time n height => ?_⟩
  obtain ⟨out,exec,spec,runtime⟩ := run b depth time n height
  have proof := (readBack (args := readArgs xs e a c) (s := out.memory.live.store)
    (out := out.value) seen.readTable).mp spec
  obtain ⟨value,post⟩ := bytesRead seen.read seen.readSlot seen.result runtime proof
  exact ⟨out,exec,value,(readBack seen.read).mpr post,runtime⟩

#print axioms checked
#print axioms putVarint
#print axioms readVarint
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
