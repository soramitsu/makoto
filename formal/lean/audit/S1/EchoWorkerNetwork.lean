import EchoNetwork

/-! Join the projection to the decoded sender, worker loop and budget.
    The service bound counts receive rounds, not machine ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def initial : List Int := List.replicate 4096 0

theorem empty : EchoBuffer.Ready initial 0 := by
  refine ⟨List.length_replicate,?_,Nat.zero_le _⟩
  intro i lo hi
  unfold Makoto.Seq.len at hi
  have bound : i.toNat < initial.length := by omega
  rw [← Int.toNat_of_nonneg lo,EchoBuffer.index _ _ bound]
  have elem : initial[i.toNat] = 0 := List.getElem_replicate bound
  rw [elem]
  decide

def rounds (f : Func) : Bool :=
  match f.body with
  | some (⟨.Let 4 (.Repeat (.Const (.Int "0" .U8)) 4096),0,_⟩ ::
      ⟨.Let 5 (.Use (.Const (.Int "0" .Usize))),1,_⟩ ::
      ⟨.Let 6 (.Use (.Const (.Int "0" .U64))),2,_⟩ ::
      ⟨.While [⟨.Let 7 (.Binary .Lt (.Copy 6) (.Const (.Int "1000000" .U64))),4,_⟩]
        (.Copy 7) _ _ outer _,3,_⟩ :: _) =>
    match outer with
    | ⟨.Let 8 (.Binary .Add (.Copy 6) (.Const (.Int "1" .U64))),5,_⟩ ::
      ⟨.Assign ⟨6,[]⟩ (.Copy 8),6,_⟩ ::
      ⟨.Let 9 (.Binary .Eq (.Copy 5) (.Const (.Int "4096" .Usize))),7,_⟩ ::
      ⟨.If (.Copy 9) [⟨.Break 0,9,_⟩] [],8,_⟩ :: _ =>
      match outer.drop 13 with
      | [⟨.Let 17 (.Use (.Const (.Int "0" .U64))),20,_⟩,⟨.Let 18 (.Use (.Const (.Bool false))),21,_⟩,
         ⟨_,22,_⟩,⟨.WithLock none ⟨1,[.Deref]⟩ 13 [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩],47,_⟩,
         ⟨.If (.Copy 18) [⟨.Break 0,49,_⟩] [],48,_⟩] => true
      | _ => false
    | _ => false
  | _ => false

def verify (bs : List UInt8) :=
  EchoProgram.release bs && EchoSend.verify bs &&
    (WindowRows.decode bs).any fun p => check p && p.fns[7]?.any rounds

def Projected (p : Schema.Program) (sender : Func) (bound : Nat) :=
  ∀ conn, Data.inRange .I64 conn = true → ∀ b : Raw.Budget, 0 < b.depth → bound ≤ b.steps →
  ∀ fuel, 10 * bound + 4 ≤ fuel → ∀ base obs input (w : IOState obs),
  ∃ rs t, Network p conn input (Writes p sender conn base obs input b fuel) 1000000 w initial 0 rs t ∧
    Accounted initial 0 1000000 rs ∧
    (rs.flatMap Record.acknowledged).length ≤ (rs.flatMap Record.received).length

theorem checked {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f body sender code rows, (∀ q, Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
      Loop p f body ∧ rounds f = true ∧ SendRows.Certificate p 5 sender code rows ∧
      Projected p sender (Repeat.duration code + 1) := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨e,s⟩,p,read,yes,f,slot,header⟩ := ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨q,same,proof⟩ := EchoProgram.certified e
  obtain ⟨r,g,code,rows,repr,cert,_,sender⟩ := EchoSend.total s
  have idp := (same p).mp (represents decoded)
  have idr := (repr p).mp (represents decoded)
  subst q
  subst r
  obtain ⟨h,body,loop⟩ := verified yes
  cases Option.some.inj (slot.symm.trans loop.worker)
  refine ⟨p,f,body,g,code,rows,same,proof,loop,header,cert,?_⟩
  intro conn signed b depth steps fuel enough base obs input w
  obtain ⟨rs,t,run⟩ := network proof sender signed depth steps enough base input 1000000 w empty
  exact ⟨rs,t,run,run.accounted,by simpa using run.accounted.total empty⟩

#print axioms checked
end Makoto.S1.HostLive.StaticFlow.Worker
