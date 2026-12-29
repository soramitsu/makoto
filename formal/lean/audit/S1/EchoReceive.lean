import EchoBuffer
import HostBuffers
import HostStep

/-! The offset input in serve_connection. Any admitted reply can
    replace the entire suffix. Only the first status bytes of that
    suffix become visible, and none do on an error or end of input. -/
namespace Makoto.S1.Raw.Full.Goal.EchoReceive
open Schema HostLive HostBuffers EchoBuffer
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6144

def bytes (xs : List Int) : Host.Bytes := xs.map fun z => ⟨z.toNat % 256,by omega⟩

def args : List Arg :=
  [.Value (.Copy 0),.Mut ⟨4,[]⟩,.Value (.Copy 5),.Value (.Copy 10),
   .Value (.Const (.Int "18446744073709551615" .U64))]

def kind : StmtKind := .Call (some 11) (.Fn 29) args []

def site (fd : Int) (bs : Host.Bytes) (u : Nat) : HostLive.Site :=
  ⟨.Recv,11,29,[.scalar .I64 fd,.buffer 4 bs,.scalar .Usize u,
    .scalar .Usize (4096-u : Nat),.scalar .U64 18446744073709551615],some 4,bs⟩

def output (fd : Int) (bs : Host.Bytes) (u : Nat) (r : Host.Reply) :=
  Host.applyReply (site fd bs u).call (site fd bs u).initial r

structure Received (xs : List Int) (u : Nat) (r : Host.Reply) (ys : List Int) : Prop where
  status : -4095 ≤ r.status ∧ r.status ≤ 4096 - (u : Int)
  length : r.written.length = 4096 - u
  whole : ys = EchoBuffer.view xs u ++ integers r.written
  ready : EchoBuffer.Ready ys (u + r.status.toNat)
  preserved : EchoBuffer.view ys u = EchoBuffer.view xs u
  appended : EchoBuffer.view ys (u + r.status.toNat) = EchoBuffer.view xs u ++ (integers r.written).take r.status.toNat

variable {xs ys : List Int} {fd : Int} {bs : Host.Bytes} {u : Nat} {r : Host.Reply}
  {obs : Host.Observe Inputs}

theorem integers_bytes (ok : EchoParse.Bytes xs) : integers (bytes xs) = xs := by
  rw [integers,bytes,List.map_map]
  apply List.map_congr_left (g := id) (l := xs) _ |>.trans (List.map_id _)
  intro z mem
  have h := EchoParse.byte ok mem
  change decide (0 ≤ z ∧ z < 2^8) = true at h
  have range := of_decide_eq_true h
  change (↑(z.toNat % 256) : Int) = z
  rw [Nat.mod_eq_of_lt (by omega),Int.toNat_of_nonneg range.1]

theorem encode_bytes (ok : EchoParse.Bytes xs) : HostLive.encode (bytes xs) = EchoParse.input xs := by
  conv => rhs; rw [← integers_bytes ok]
  simp [HostLive.encode,EchoParse.input,integers,List.map_map,Function.comp_def]

theorem start (fd : Int) (bs : Host.Bytes) (u : Nat) : (site fd bs u).call.start = u := by
  change (Int.ofNat u).toNat = u
  rfl

theorem count (fd : Int) (bs : Host.Bytes) (u : Nat) : (site fd bs u).call.n = 4096-u := by
  change (Int.ofNat (4096-u)).toNat = 4096-u
  rfl

theorem window (ready : EchoBuffer.Ready (integers bs) u)
    (ok : Host.Admitted obs (site fd bs u).call (site fd bs u).initial r) :
    Received (integers bs) u r (integers (output fd bs u r).buf) := by
  have bound := ready.fits
  have size : bs.length = 4096 := by simpa only [integers,List.length_map] using ready.sized
  have endpoints : Host.bounds (site fd bs u).call (site fd bs u).initial = ((u : Int),4096) := by
    change (((site fd bs u).call.start : Int),((site fd bs u).call.start : Int) + (site fd bs u).call.n) =
      ((u : Int),4096)
    rw [start,count]
    exact Prod.ext rfl (by dsimp; omega)
  have inside : Host.Inside (Host.bounds (site fd bs u).call (site fd bs u).initial)
      (site fd bs u).initial.buf.length := by
    rw [endpoints]
    change 0 ≤ (u : Int) ∧ (u : Int) ≤ 4096 ∧ 4096 ≤ (bs.length : Int)
    omega
  have len := (if_pos inside).mp ok.2.1
  rw [endpoints] at len
  have width : r.written.length = 4096-u := by dsimp at len; omega
  have permitted : -4095 ≤ r.status ∧ r.status ≤ 4096 - (u : Int) := by
    have h : (-4095 ≤ r.status ∧ r.status ≤ -1) ∨
        (0 ≤ r.status ∧ r.status ≤ (site fd bs u).call.n) := ok.1.2
    rw [count] at h
    omega
  have splice : (output fd bs u r).buf = bs.take u ++ r.written := by
    rw [output,Host.applyReply,if_pos inside,endpoints]
    change bs.take (Int.ofNat u).toNat ++ r.written ++ bs.drop 4096 = _
    rw [List.drop_eq_nil_of_le (show bs.length ≤ 4096 by omega),List.append_nil]
    rfl
  have full : integers (output fd bs u r).buf = EchoBuffer.view (integers bs) u ++ integers r.written := by
    simp [splice,integers,EchoBuffer.view,List.map_take]
  refine ⟨permitted,width,full,⟨?_,byteRange _,by omega⟩,?_,?_⟩
  · rw [full,List.length_append,ready.length,integers,List.length_map,width]
    omega
  · rw [full]
    exact (show List.take u _ = _ from by simpa only [ready.length] using
      (List.take_append_length (l₁ := EchoBuffer.view (integers bs) u) (l₂ := integers r.written)))
  · rw [full]
    change List.take (u+r.status.toNat) _ = _
    rw [List.take_append,ready.length,List.take_of_length_le (by rw [ready.length]; omega)]
    simp

theorem Received.stopped (h : Received xs u r ys) (stop : r.status ≤ 0) :
    EchoBuffer.Ready ys u ∧ EchoBuffer.view ys u = EchoBuffer.view xs u := by
  exact ⟨by simpa only [Int.toNat_eq_zero.mpr stop,Nat.add_zero] using h.ready,h.preserved⟩

theorem Received.positive (h : Received xs u r ys) (more : 0 < r.status) :
    0 < r.status.toNat ∧ u + r.status.toNat ≤ 4096 ∧
    ((integers r.written).take r.status.toNat).length = r.status.toNat := by
  have fit := h.ready.fits
  refine ⟨by omega,fit,?_⟩
  rw [List.length_take,integers,List.length_map,h.length]
  omega

#print axioms window
#print axioms integers_bytes
#print axioms Received.positive
end Makoto.S1.Raw.Full.Goal.EchoReceive
