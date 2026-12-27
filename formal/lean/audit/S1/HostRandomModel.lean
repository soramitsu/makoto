import HostStaticWrite
import HostRandomStart

/-! The symbolic successor for a checked Random call depends on the
    statement alone. A following call can reuse any pre-existing ready
    argument, as well as the result and updated output. -/
namespace Makoto.S1.HostLive.RandomReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def afterCall (st : Static.St) : StmtKind → Static.St
  | .Call (some dst) (.Fn _) [.Mut ⟨j,[]⟩,.Value _] [] => StaticWrite.after st dst (some j)
  | _ => st

variable {p : Schema.Program} {f : Func} {st : Static.St} {s out : Store} {k : StmtKind}
  {obs : Host.Observe Inputs} {r : Host.Reply} {w u : Effects.World}
  {dst j n : Nat} {slot : Option Nat} {o : Schema.Operand}

theorem stillOutput (ok : output f st j = true) :
    output f (StaticWrite.after st dst slot) j = true := by
  obtain ⟨live,decl⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨StaticWrite.stillReady live,decl⟩

theorem stillScalar {t : IntTy} (ok : scalar f st t o = true) :
    scalar f (StaticWrite.after st dst slot) t o = true := by
  unfold scalar at ok
  split at ok <;> try contradiction
  · obtain ⟨live,decl⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨StaticWrite.stillReady live,decl⟩
  · exact ok

theorem stillChecked (ok : check p f st k = true) :
    check p f (StaticWrite.after st dst slot) k = true := by
  unfold check at ok
  split at ok <;> try contradiction
  obtain ⟨left,extent⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rest,buf⟩ := Bool.and_eq_true_iff.mp left
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rest,stillOutput buf⟩,stillScalar extent⟩

theorem stillSafe (ok : ticketSafe k s = true) (same : out.tickets = s.tickets) :
    ticketSafe k out = true := by
  unfold ticketSafe at ok
  split at ok <;> try contradiction
  simpa only [ticketSafe,clear,same] using ok

/-- The static result is computed without inspecting any host reply.
    Both the check and its ticket condition hold again, also on errors. -/
theorem stepModels (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    Static.Models p f (afterCall st k) out ∧ out.tickets = s.tickets ∧
    check p f (afterCall st k) k = true ∧ ticketSafe k out = true := by
  have checked := ok
  unfold check at ok
  split at ok <;> try contradiction
  rename_i dst i j o
  obtain ⟨_,_,prep⟩ := prepareCall ok model tickets
  obtain ⟨next,same⟩ := StaticWrite.stepModels model prep done
  exact ⟨next,same,stillChecked (dst := dst) (slot := some j) checked,stillSafe tickets same⟩

theorem prepareAgain (ok : check p f st k = true) (model : Static.Models p f st s)
    (tickets : ticketSafe k s = true)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    ∃ a, HostLive.prepare p f out k = some a ∧ a.op = .Random := by
  obtain ⟨next,_,checked,safe⟩ := stepModels ok model tickets done
  exact prepareOfCheck checked next safe

/-- For this parameterless initialization, neither input modeling nor
    ticket safety has to be assumed. This covers the setup and the
    first completed call, independently of the subsequent control flow. -/
theorem firstTransition (ok : start p f n k = true)
    (obs : Host.Observe Inputs) (w : Effects.World) :
    Full.init p f [] = some (blank f) ∧
    Full.perform f (blank f) (setup n) = .ok {data := seeded f n} ∧
    ∃ st, Static.atomic p f (Static.begin f) (setup n) = some st ∧
      (∃ r out u, HostLive.step p f k obs (seeded f n) w r = some (out,u)) ∧
      ∀ r out u, HostLive.step p f k obs (seeded f n) w r = some (out,u) →
        Static.Models p f (afterCall st k) out ∧ out.tickets = [] ∧
        ∃ a, HostLive.prepare p f out k = some a ∧ a.op = .Random := by
  obtain ⟨init,ran,st,_,found,model,checked,tickets,_⟩ := firstCall ok
  refine ⟨init,ran,st,found,progress checked model tickets obs w,?_⟩
  intro r out u done
  obtain ⟨next,same,still,safe⟩ := stepModels checked model tickets done
  exact ⟨next,same,prepareOfCheck still next safe⟩

#print axioms stillChecked
#print axioms stepModels
#print axioms prepareAgain
#print axioms firstTransition
end Makoto.S1.HostLive.RandomReady
