import EchoReceiveTrace

/-! A receive round in the entered worker. The branch advice is the
    sign test computed from the actual returned status, and the machine
    passes the updated byte array and count to the inner loop. -/
namespace Makoto.S1.Raw.Full.Goal.EchoReceive
open Schema HostLive HostBuffers
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Result (fd : Int) (bs : Host.Bytes) (u : Nat) (r : Host.Reply) (out : Store) : Prop where
  window : Received (integers bs) u r (integers (output fd bs u r).buf)
  array : out.locals[4]? = some (HostLive.encode (output fd bs u r).buf)
  used : out.locals[5]? = some (number (u+r.status.toNat : Nat) .Usize)
  got : 0 < r.status → out.locals[16]? = some (number r.status.toNat .U64)
  free : Free out

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s : Store} {fd : Int} {bs : Host.Bytes}
  {u : Nat} {obs : Machine.Obs}

theorem execute (who : Caller p f m) (input : InputsOK s fd bs u) (span : Schema.Span)
    (w : Effects.World) (rs : Machine.Tape obs) :
    let a := site fd bs u
    let r := (rs 0 a).val
    ∃ out, Trace p (path span (decide (r.status ≤ 0))) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m out,Host.charge a.call.op w,Machine.tail rs⟩ ∧ Result fd bs u r out := by
  intro a r
  let n := r.status.toNat
  let t := output fd bs u r
  let recvd := HostLive.write (space s u) 11 (some 4) t
  let local12 := put recvd 12 (number r.status .I64)
  let local13 := put local12 13 (bit (decide (r.status ≤ 0)))
  have h10 : Free (space s u) := input.toFree.put _ (numberFree ..)
  obtain ⟨host,done,seen⟩ := receive who input w rs
  have h11 : Free recvd := freeAfter h10 done
  have h12 : Free local12 := h11.put _ (numberFree ..)
  have h13 : Free local13 := h12.put _ (bitFree ..)
  have slot11 : recvd.locals[11]? = some (number r.status .I64) := done.status
  have slot12 : local12.locals[12]? = some (number r.status .I64) := putAt h11 (by decide) _
  have slot13 : local13.locals[13]? = some (bit (decide (r.status ≤ 0))) := putAt h12 (by decide) _
  have array : local13.locals[4]? = some (HostLive.encode t.buf) := by
    unfold local13
    rw [putOther (by decide : 13 ≠ 4)]
    unfold local12
    rw [putOther (by decide : 12 ≠ 4)]
    exact done.buffer 4 rfl
  have used : local13.locals[5]? = some (number u .Usize) := by
    unfold local13 local12
    rw [putOther (by decide : 13 ≠ 5),putOther (by decide : 12 ≠ 5)]
    exact (done.other 5 (by decide) (by decide)).trans
      ((putOther (by decide : 10 ≠ 5)).trans input.used)
  have branch := choose f slot13 [⟨.Break 0,15,span⟩] []
  by_cases stopNow : r.status ≤ 0
  · refine ⟨local13,?_,seen,array,?_,by omega,h13⟩
    · rw [decide_eq_true stopNow]
      rw [decide_eq_true stopNow] at branch
      exact .step (ordinary who rfl (makeSpace f input)) <| .step host <|
        .step (ordinary who rfl (copyStatus f h11 slot11)) <|
        .step (ordinary who rfl (test f h12 slot12)) <| .step (ordinary who rfl branch) <|
        .step (ordinary who rfl (show Full.perform f local13 (.Break 0) = .ok {data := local13} from rfl))
          (.done _)
    · simpa only [Int.toNat_eq_zero.mpr stopNow,Nat.add_zero] using used
  · have positive : 0 < r.status := by omega
    have bounds : 0 < r.status ∧ r.status ≤ 4096 := by
      have hi : r.status ≤ 4096 - (u : Int) := seen.status.2
      omega
    let local14 := put local13 14 (number n .Usize)
    let local15 := put local14 15 (number (u+n : Nat) .Usize)
    let local5 := put local15 5 (number (u+n : Nat) .Usize)
    let local16 := put local5 16 (number n .U64)
    have h14 : Free local14 := h13.put _ (numberFree ..)
    have h15 : Free local15 := h14.put _ (numberFree ..)
    have h5 : Free local5 := h15.put _ (numberFree ..)
    have first : local13.locals[12]? = some (number r.status .I64) :=
      (putOther (by decide : 13 ≠ 12)).trans slot12
    have copy14 : local14.locals[14]? = some (number n .Usize) := putAt h13 (by decide) _
    have copy15 : local15.locals[15]? = some (number (u+n : Nat) .Usize) := putAt h14 (by decide) _
    have before : local14.locals[5]? = some (number u .Usize) :=
      (putOther (by decide : 14 ≠ 5)).trans used
    have last : local5.locals[12]? = some (number r.status .I64) := by
      unfold local5 local15 local14
      rw [putOther (by decide : 5 ≠ 12),putOther (by decide : 15 ≠ 12),putOther (by decide : 14 ≠ 12)]
      exact first
    refine ⟨local16,?_,seen,?_,?_,fun _ => putAt h5 (by decide) _,h5.put _ (numberFree ..)⟩
    · rw [decide_eq_false stopNow]
      rw [decide_eq_false stopNow] at branch
      exact .step (ordinary who rfl (makeSpace f input)) <| .step host <|
        .step (ordinary who rfl (copyStatus f h11 slot11)) <|
        .step (ordinary who rfl (test f h12 slot12)) <| .step (ordinary who rfl branch) <|
        .step (ordinary who rfl (cast f h13 first bounds (by decide : 14 ≤ 16) (.inl rfl))) <|
        .step (ordinary who rfl (add f h14 before copy14 seen.ready.fits)) <|
        .step (assignment who h15 copy15) <|
        .step (ordinary who rfl (cast f h5 last bounds (by decide : 16 ≤ 16) (.inr rfl))) (.done _)
    · unfold local16 local5 local15 local14
      rw [putOther (by decide : 16 ≠ 4),putOther (by decide : 5 ≠ 4),
        putOther (by decide : 15 ≠ 4),putOther (by decide : 14 ≠ 4)]
      exact array
    · exact (putOther (by decide : 16 ≠ 5)).trans (putAt h15 (by decide) _)

#print axioms execute
end Makoto.S1.Raw.Full.Goal.EchoReceive
