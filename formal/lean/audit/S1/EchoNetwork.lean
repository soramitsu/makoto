import EchoWorkerRound

/-! A bounded projection of the connection handler to its network
    calls. There is a record event for every positive receive, even
    when its last send returns a short count. No global fairness or
    mutex schedule is assumed by this projection. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Record where
  received : List Int
  acknowledged : List Int
  frames : Nat

def Record.fits (r : Record) :=
  0 < r.received.length ∧ r.received.length ≤ 4096 ∧
  r.acknowledged.length ≤ 4096 ∧ r.frames ≤ 4096

def record {obs : Machine.Obs} (w : IOState obs) (conn : Int) (xs : List Int) (u : Nat)
    (out : EchoBuffer.Result (IOState obs)) : Record :=
  ⟨accepted (reply w conn xs u),out.sent,out.attempts⟩

inductive Network {obs : Machine.Obs} (p : Schema.Program) (conn : Int) (input : Calls.Oracle)
    (send : EchoBuffer.Send (IOState obs)) :
    Nat → IOState obs → List Int → Nat → List Record → IOState obs → Prop where
  | limit {w xs u} : Network p conn input send 0 w xs u [] w
  | filled {n w xs} : Network p conn input send (n+1) w xs 4096 [] w
  | closed {n w xs u} : u < 4096 → (reply w conn xs u).status ≤ 0 →
      Network p conn input send (n+1) w xs u [] (after w conn xs u)
  | stop {n w xs u out} : u < 4096 → Batch p conn w xs u input send out → out.stop = true →
      Network p conn input send (n+1) w xs u [record w conn xs u out] out.world
  | more {n w xs u out rs t} : u < 4096 → Batch p conn w xs u input send out → out.stop = false →
      Network p conn input send n out.world out.buffer out.used rs t →
      Network p conn input send (n+1) w xs u (record w conn xs u out::rs) t

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {xs : List Int} {u : Nat}
    {conn : Int} {bound : Nat} {b : Raw.Budget} {fuel : Nat}
    {w t : IOState obs} {rs : List Record} {out : EchoBuffer.Result (IOState obs)}
    {n : Nat} {input : Calls.Oracle} {send : EchoBuffer.Send (IOState obs)}

theorem network (proof : EchoProgram.Release p) (ok : EchoSend.Guarantee p f bound)
    (signed : Data.inRange .I64 conn = true)
    (depth : 0 < b.depth) (steps : bound ≤ b.steps) (enough : 10 * bound + 4 ≤ fuel)
    (base : Meaning) (input : Calls.Oracle) (n : Nat) (w : IOState obs) (ready : EchoBuffer.Ready xs u) :
    ∃ rs t, Network p conn input (Writes p f conn base obs input b fuel) n w xs u rs t := by
  induction n generalizing w xs u with
  | zero => exact ⟨_,_,.limit⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le ready.fits with room | eq
    · by_cases positive : 0 < (reply w conn xs u).status
      · obtain ⟨out,ran⟩ := batch proof ok signed depth steps enough base input ready positive
        cases done : out.stop with
        | true => exact ⟨_,_,.stop room ran done⟩
        | false =>
          obtain ⟨rs,t,tail⟩ := ih out.world ran.account.2.2.2.2.2.1
          exact ⟨_,_,.more room ran done tail⟩
      · exact ⟨_,_,.closed room (by omega)⟩
    · subst u
      exact ⟨_,_,.filled⟩

theorem Batch.fits (run : Batch p conn w xs u input send out) : (record w conn xs u out).fits := by
  obtain ⟨pos,room,frames,count,_⟩ := run.account
  simp only [Record.fits,record]
  omega

structure Accounted (xs : List Int) (u n : Nat) (rs : List Record) : Prop where
  bounded : rs.length ≤ n
  fits : ∀ r ∈ rs, r.fits
  ordered : ∃ suffix, rs.flatMap Record.acknowledged ++ suffix =
    EchoBuffer.view xs u ++ rs.flatMap Record.received

theorem Network.accounted (run : Network p conn input send n w xs u rs t) : Accounted xs u n rs := by
  induction run with
  | limit | filled | closed => exact ⟨Nat.zero_le _,by simp,by simp⟩
  | @stop n w xs u out _ batch _ =>
    obtain ⟨_,_,_,_,front,_⟩ := batch.account
    let all := EchoBuffer.view xs u ++ accepted (reply w conn xs u)
    refine ⟨by simp,by simpa using batch.fits,⟨all.drop out.sent.length,?_⟩⟩
    simp only [List.flatMap_cons,List.flatMap_nil,record,List.append_nil]
    exact (congrArg (· ++ all.drop out.sent.length) front).trans (List.take_append_drop _ all)
  | @more n w xs u out rs t _ batch again _ ih =>
    obtain ⟨_,_,_,_,_,_,resume⟩ := batch.account
    obtain ⟨_,_,exactBytes⟩ := resume again
    obtain ⟨bound,ok,suffix,tail⟩ := ih
    refine ⟨Nat.succ_le_succ bound,?_,⟨suffix,?_⟩⟩
    · exact List.forall_mem_cons.mpr ⟨batch.fits,ok⟩
    · simp only [List.flatMap_cons,record]
      rw [List.append_assoc,tail,← List.append_assoc,exactBytes,List.append_assoc]

theorem Accounted.total (ready : EchoBuffer.Ready xs u) (proof : Accounted xs u n rs) :
    (rs.flatMap Record.acknowledged).length ≤ u + (rs.flatMap Record.received).length := by
  obtain ⟨_,same⟩ := proof.ordered
  have eq := congrArg List.length same
  rw [List.length_append,List.length_append,ready.length] at eq
  omega

#print axioms network
#print axioms Network.accounted
#print axioms Accounted.total
end Makoto.S1.HostLive.StaticFlow.Worker
