import HostCellPrefixFrame

/-! A single parser continuation. A zero result runs the buffered
    worker arm. Other returned lengths take the existing complete-line
    dispatcher. The no-room sentinel is unreachable on this clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def verified (p : Schema.Program) : Bool := Minimum.verified p && Buffer.check p && inspect p

def action (p : Schema.Program) (q : Positive.Suspended) : Act :=
  match Parser.action p q with
  | .next v =>
    if (store v).locals[22]? == some (number 0 .Usize) then
      match Buffer.run p 4 v.ctrl v.data.host with
      | some (.cutoff ..) => .fault .limit
      | some (.done c m) => Buffer.lock p (Buffer.update v c m)
      | none => .fault .invalid
    else Complete.invoke p (PostCount.action p) v
  | other => other

abbrev machine (p : Schema.Program) := Positive.host p grant (action p)

def Long (p : Schema.Program) (w : Start) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (q : Positive.Suspended) : Prop :=
  3 ≤ Positive.used w ∧ action p q = .fault .limit ∧
    ∃ c m, Parser.execute p q = some (.limit c m) ∧
      Parser.Valid (Parser.context w body inner t) (Parser.returned w t) (.limit c m) ∧
      c.ticks = 64 ∧ place Raw.machine c.live.stack = 11

def Short (p : Schema.Program) (w : Start) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (q : Positive.Suspended) (v : Start) : Prop :=
  Parser.action p q = .next v ∧ Parser.Restored w body inner t v ∧
    Parser.length w = 0 ∧ (store v).locals[22]? = some (number 0 .Usize) ∧
    ((Positive.used w = 1 ∧ v.ctrl.ticks = 50) ∨ (Positive.used w = 2 ∧ v.ctrl.ticks = 63))

variable {p : Schema.Program} {f frame sender : Func} {w v z child : Start} {t : Store}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {code : Raw.Block} {q : Positive.Suspended}
    {bs : List UInt8} {chain : Chain} {next : Span} {sp : EchoFrameCall.Spans} {a : Table}


theorem parser (ok : inspect p = true)
    (read : Positive.Read w t) (entry : Positive.Entry p w body frame inner code t q)
    (miss : 10 ∉ Positive.prefixBytes w)
    (out : Parser.Outcome p w body inner t q) :
    Long p w body inner t q ∨ ∃ v, Short p w body inner t q v := by
  rcases out with ⟨fault,c,m,stop,valid⟩|⟨v,done,live⟩
  · rcases clocked ok read entry miss stop with
      ⟨_,_,_,bad,_⟩|⟨_,_,_,bad,_⟩|⟨big,_,_,eq,tick,site⟩
    · contradiction
    · contradiction
    · cases eq
      exact .inl ⟨big,by rw [action,fault],c,m,stop,valid,tick,site⟩
  have times : (Positive.used w = 1 ∧ v.ctrl.ticks = 50) ∨
      (Positive.used w = 2 ∧ v.ctrl.ticks = 63) := by
    unfold Parser.action at done
    split at done <;> try contradiction
    rename_i c m ran
    cases done
    rcases clocked ok read entry miss ran with
      ⟨one,_,_,eq,tick⟩|⟨two,_,_,eq,tick⟩|⟨_,_,_,bad,_⟩
    · cases eq; exact .inl ⟨one,tick⟩
    · cases eq; exact .inr ⟨two,tick⟩
    · contradiction
  have small : Positive.used w < 4096 := by rcases times with h|h <;> omega
  have no := (Buffer.incomplete read).mpr ⟨small,miss⟩
  exact .inr ⟨v,done,live,no,by simp [live.answer,no],times⟩

theorem complete (read : Positive.Read w t) (hit : 10 ∈ Positive.prefixBytes w)
    (out : Parser.Outcome p w body inner t q) :
    action p q = Complete.action p (PostCount.action p) q := by
  rcases out with ⟨fault,_⟩|⟨v,done,live⟩
  · rw [action,Complete.action,fault]
  have ne : Parser.length w ≠ 0 := (Complete.line read hit).nonzero
  have different : (store v).locals[22]? ≠ some (number 0 .Usize) := by
    rw [live.answer]
    simp [number,ne]
  simp only [action,Complete.action,done,beq_iff_eq,if_neg different]

#print axioms parser
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
