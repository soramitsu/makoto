import HostEchoSendInput
import HostIntegerEntry

/-! The actual sender returns a byte count for every admissible tape.
    Preserve the decoded contract and the execution trace guarantees. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoSend
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def verify (bs : List UInt8) : Bool :=
  (WindowRows.decode bs).any fun p =>
    SendRows.acceptsLoop p 5 SendRows.echo && p.fns[5]?.any (check p)

def Returned [Meaning] (p : Schema.Program) (f : Func)
    (conn : Int) (xs : List Int) (k : Nat) (input : Calls.Oracle) (obs : Machine.Obs)
    (w : Effects.World) (b : Raw.Budget) (fuel : Nat) (tape : Machine.Tape obs) (sent : Nat) : Prop :=
  ∃ c t out, Raw.beginAt machine p 5 = some c ∧
    Calls.prepare p f (args conn xs k) = some t ∧
    drive machine (Machine.engine obs) p f b fuel c ⟨Calls.boot f 5 t b input,w,tape⟩ = .success out ∧
    Full.Correct machine (Machine.engine obs) p f b c ⟨Calls.boot f 5 t b input,w,tape⟩ out ∧
    out.value = number sent .Usize ∧
    (image (Goal.slot out.memory.calls.live.store 3)).children[1]? = some (.int sent) ∧
    Promises p f (args conn xs k) out.memory.calls.live.store out.value

variable {p : Schema.Program} {f : Func} {conn : Int} {xs : List Int} {k : Nat}
  {obs : Machine.Obs} {high : Nat}

theorem run [Meaning] (idx : p.fns[5]? = some f) (ok : check p f = true)
    (correct : Repeat.Correct p 5 high obs) (signed : Data.inRange .I64 conn = true)
    (bytes : EchoParse.Bytes xs) (size : xs.length = 4096) (len : k ≤ 4096)
    (input : Calls.Oracle) (w : Effects.World) (b : Raw.Budget) (depth : 0 < b.depth)
    (steps : high ≤ b.steps) (fuel : Nat) (enough : 10 * high + 4 ≤ fuel)
    (tape : Machine.Tape obs) :
    ∃ sent, sent ≤ k ∧ Returned p f conn xs k input obs w b fuel tape sent := by
  obtain ⟨good,pre⟩ := ready ok signed bytes size len
  obtain ⟨_,g,c,t,found,start,prep,all⟩ :=
    correct f idx _ good pre input w b depth false fuel (fun _ => ⟨steps,enough⟩)
  cases Option.some.inj (found.symm.trans idx)
  specialize all tape
  dsimp only at all
  split at all
  · cases all.2
  · rename_i out result
    obtain ⟨trace,post⟩ := all
    obtain ⟨sent,value,limit,ack⟩ := bounded ok (IntegerEntry.returned idx result) post
    exact ⟨sent,limit,c,t,out,start,prep,result,trace,value,ack,post⟩

def Guarantee (p : Schema.Program) (f : Func) (high : Nat) : Prop :=
  ∀ (conn : Int) (xs : List Int) (k : Nat), Data.inRange .I64 conn = true → EchoParse.Bytes xs →
    xs.length = 4096 → k ≤ 4096 →
    ∀ (base : Meaning) (obs : Machine.Obs) (input : Calls.Oracle) (w : Effects.World)
      (b : Raw.Budget), 0 < b.depth → high ≤ b.steps →
      ∀ fuel : Nat, 10 * high + 4 ≤ fuel → ∀ tape : Machine.Tape obs,
        ∃ sent, sent ≤ k ∧ @Returned (HostQuestions.Fixed.extend p obs base)
          p f conn xs k input obs w b fuel tape sent

theorem total {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f code rows, (∀ q, Represents bs q ↔ q = p) ∧
      SendRows.Certificate p 5 f code rows ∧ check p f = true ∧
      Guarantee p f (Repeat.duration code + 1) := by
  obtain ⟨p,read,both⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨accept,shape⟩ := Bool.and_eq_true_iff.mp both
  have pass : SendRows.loopBytes bs 5 SendRows.echo = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,accept⟩
  obtain ⟨q,f,code,rows,repr,cert,_,correct⟩ := SendRows.certified pass
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  cases (repr p).mp (represents decoded)
  rw [cert.fn,Option.any_some] at shape
  refine ⟨p,f,code,rows,repr,cert,shape,?_⟩
  intro conn xs k signed bytes size len base obs input w b depth steps fuel enough tape
  letI := HostQuestions.Fixed.extend p obs base
  exact run cert.fn shape (correct base obs) signed bytes size len input w b depth steps fuel enough tape

#print axioms run
#print axioms total
end Makoto.S1.HostLive.StaticFlow.EchoSend
