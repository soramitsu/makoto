import HostDepthProof
import HostOrdinary

/-! Single-frame proofs supply both safety and return conditions,
    including at depth one and with arbitrary unused console input. -/
namespace Makoto.S1.HostLive.Machine.VC.Depth
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable {s t : Calls.State} {d e : Calls.Change} {p : Schema.Program} {f g : Func}
  {c : Raw.Config Raw.Window} {i : Nat} {k : StmtKind}
  {b b' : Raw.Budget} {obs : Obs} {w : Effects.World} {n : Nat}

variable {code : Raw.Block} {args : List Raw.Full.Value} {input : Calls.Oracle} {limit : Bool}

theorem noFrames {room : Nat} (ok : Raw.Ceiling.scan p n 0 code = true) :
    Raw.Ceiling.scan p n room code = true := by
  induction n generalizing code with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Ceiling.scan,List.all_eq_true] at ok ⊢
    intro stmt mem
    specialize ok stmt mem
    cases kind : stmt.kind <;> simp only [kind] at ok ⊢ <;> try rfl
    case Call _ callee _ _ => cases callee; split at ok <;> simp_all
    case WithLock => split at ok <;> simp_all
    case If | While =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨ih x,ih y⟩
    case Switch => exact List.all_eq_true.mpr fun a mem => ih (List.all_eq_true.mp ok a mem)

variable [Raw.Full.Goal.Meaning]

def promises (args : List Raw.Full.Value) : Contract :=
  fun p f _ m _ v => Raw.Full.Goal.Promises p f args m.live.store v

theorem respectsPromises : respects (promises args p f) := by
  intro _ _ _ _ _ eq h
  unfold promises at *
  rw [← eq.1]
  exact h

def single (p : Schema.Program) (f : Func) (args : List Raw.Full.Value)
    (limit : Bool) : Raw.Full.Result → Prop
  | .success out => Raw.Full.Goal.Promises p f args out.memory out.value
  | .rejected why .. => why = .limit ∧ limit = true

theorem scalar (no : quiet p = true) (hosts : NoHostBodies p = true)
    (idx : p.fns[i]? = some f) (body : f.body = some code)
    (scan : Raw.Ceiling.scan p 64 0 code = true)
    (pos : 0 < b.depth) (ok : single p f args limit (Raw.Full.enter p i args b n)) :
    conditions p i args input obs w b n limit (promises args) := by
  let z : Raw.Config Raw.Window := ⟨Raw.start Raw.machine i code,[],0⟩
  have first : Raw.beginAt Raw.machine p i = some z := by simp [Raw.beginAt,idx,body,z]
  simp only [Raw.Full.enter,Nat.ne_of_gt pos,ite_false,idx,first] at ok
  cases ready : init p f args with
  | none => simp [ready,single] at ok
  | some m =>
    simp only [ready] at ok
    have plain := Calls.initPlain ready
    have opened : initial p i args = some (f,z,m) := by
      simp [initial,idx,first,Calls.prepareSame plain,ready]
    refine ⟨pos,?_⟩
    rw [opened]
    have cap := Raw.Ceiling.initial pos idx body (noFrames scan) first
    apply transfer (b := b) (s := Calls.boot f i m b)
      (t := Calls.boot f i m b input) no hosts rfl respectsPromises cap
      (.inr cap) (Calls.bootSynced pos first) (Calls.bootSynced pos first) ⟨rfl,rfl⟩
    rw [Calls.bootLone plain]
    apply lift hosts
    unfold accepts
    have same := Calls.agrees (g := f) (b := b) (n := n) (c := z) (m := m) idx
    cases r : drive Raw.machine Raw.Full.engine p f b n z m with
    | success out =>
      rw [r] at ok
      rw [same.1 out r]
      exact ok
    | rejected why site ticks =>
      rw [r,single] at ok
      rw [same.2 why site ticks (by simp [ok.1]) r]
      exact ok

#print axioms scalar
end Makoto.S1.HostLive.Machine.VC.Depth
