import HostReturnSlots
import EchoFrameCallRun
import EchoWorkerSend

/-! Link an actual standalone send to the mutable value restored at
    worker slot 26. The count in field one of this record is the same
    Usize value installed at the call's destination. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def reportOK (p : Schema.Program) (g : Func) :=
  EchoSend.check p g && Static.free p false 2 (.Struct 0)

variable {p : Schema.Program} {f g : Func} {obs : Machine.Obs}
  {xs : List Int} {fd : Int} {base : Meaning} {input : Calls.Oracle}
  {w z : IOState obs} {k sent u acc fuel : Nat} {b : Raw.Budget}
  {s t : Store} {v : Full.Value} {m : Calls.State}

theorem reportSignature (valid : reportOK p g = true) :
    3 ∈ Calls.mutsOf g ∧ ∀ d, g.locals[3]? = some d → d.ty = .Struct 0 := by
  simp only [reportOK,EchoSend.check,Bool.and_eq_true] at valid
  have sig := valid.1.1.1.2
  unfold EchoSend.signature at sig
  split at sig <;> try contradiction
  rename_i params decl _
  simp only [Calls.mutsOf,params,decl]
  exact ⟨by decide,fun _ h => by cases h; rfl⟩

theorem collect (slot : s.locals[3]? = some v) (live : v.live = true) :
    Calls.collect [1] [(3,some ⟨26,[]⟩)] s =
      some ([(some ⟨26,[]⟩,v)],EchoReceive.put s 3 empty) := by
  have inside : 3 < s.locals.length := List.getElem?_eq_some_iff.mp slot |>.choose
  simp only [Calls.collect,Full.take,Full.partly,Full.cut,locate,resolve,slot]
  simp [Full.get,guard,Store.replace,Full.patch,inside,live,EchoReceive.put]

def Progress (p : Schema.Program) (g : Func) (fd : Int) (base : Meaning)
    (obs : Machine.Obs) (input : Calls.Oracle) (b : Raw.Budget) (fuel : Nat)
    (w : IOState obs) (xs : List Int) (k : Nat) (z : IOState obs) (sent : Nat)
    (v : Full.Value) : Prop :=
  letI := HostQuestions.Fixed.extend p obs base
  ∃ c t out, Raw.beginAt machine p 5 = some c ∧
    Calls.prepare p g (EchoSend.args fd xs k) = some t ∧
    drive machine (Machine.engine obs) p g b fuel c ⟨Calls.boot g 5 t b input,w.world,w.tape⟩ = .success out ∧
    Full.Correct machine (Machine.engine obs) p g b c ⟨Calls.boot g 5 t b input,w.world,w.tape⟩ out ∧
    z = ⟨out.memory.world,out.memory.tape⟩ ∧ out.value = number sent .Usize ∧
    (image v).children[1]? = some (.int sent) ∧ v.live = true ∧ v.owners = [] ∧
    out.memory.calls.live.store.locals[3]? = some v ∧
    Calls.collect [1] [(3,some ⟨26,[]⟩)] out.memory.calls.live.store =
      some ([(some ⟨26,[]⟩,v)],EchoReceive.put out.memory.calls.live.store 3 empty) ∧
    Promises p g (EchoSend.args fd xs k) out.memory.calls.live.store out.value

theorem recover (fn : p.fns[5]? = some g) (ok : reportOK p g = true)
    (ran : Writes p g fd base obs input b fuel w xs k z sent) :
    ∃ v, Progress p g fd base obs input b fuel w xs k z sent v ∧
      v.live = true ∧ v.owners = [] ∧ (image v).children[1]? = some (.int sent) := by
  obtain ⟨c,t,out,entry,store,run,trace,world,result,ack,post⟩ := ran
  obtain ⟨mutable,typed⟩ := reportSignature ok
  obtain ⟨_,_,_,v,d,slot,live,localInfo,has⟩ := ReturnSlots.returned fn run mutable
  rw [typed d localInfo] at has
  have free := Static.freeOwners (Bool.and_eq_true_iff.mp ok).2 has
  simp only [Goal.slot,slot,Option.getD_some] at ack
  exact ⟨v,⟨c,t,out,entry,store,run,trace,world,result,ack,live,free,slot,collect slot live,post⟩,
    live,free,ack⟩

theorem restored (fn : p.fns[5]? = some g) (ok : reportOK p g = true)
    (who : EchoReceive.Caller p f m) (start : EchoFrameCall.Start s fd xs u acc)
    (decision : EchoFrameCall.Decision s t xs u k)
    (inside : k ≤ u) (pending : sent ≤ k)
    (ran : Writes p g fd base obs m.input b fuel w xs k z sent) :
    ∃ v, Progress p g fd base obs m.input b fuel w xs k z sent v ∧
      Calls.resume {m.live with store := EchoReceive.put t 26 empty} (some 27) [(some ⟨26,[]⟩,v)]
        (number sent .Usize) = some (EchoFrameCall.restored t v sent) ∧
      EchoWriteback.Entry (EchoFrameCall.restored t v sent) xs u k sent acc ∧
      (EchoFrameCall.restored t v sent).locals[0]? = some (number fd .I64) ∧
      (EchoFrameCall.restored t v sent).locals[26]? = some v ∧
      (image v).children[1]? = some (.int sent) := by
  obtain ⟨v,result,live,free,ack⟩ := recover fn ok ran
  obtain ⟨answer,next,conn,record⟩ := EchoFrameCall.senderReady who start decision inside pending live free
  exact ⟨v,result,answer,next,conn,record,ack⟩

#print axioms recover
#print axioms restored
end Makoto.S1.HostLive.StaticFlow.Worker
