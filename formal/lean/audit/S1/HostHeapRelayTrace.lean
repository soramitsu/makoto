import HostHeapRelayReceipt

/-! Zip the actual advice and ownership histories with their control
    cursors. Every reached direct call with a destination has either
    a Core body or a receipt for the primitive it performed. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Answered (p : Schema.Program) (a : Interface) (o : Heap.Oracle)
    (c : Config Window) (s t : Scope) :=
  ∀ x k y d i args ghosts site sp, c.live.stack = .block x::k →
    machine.fetch x = some (⟨.Call (some d) (.Fn i) args ghosts,site,sp⟩,y) →
    (∃ g code, p.fns[i]? = some g ∧ g.body = some code) ∨
      Witness p a o s.mem t.mem d i args ghosts

def Recorded (p : Schema.Program) (a : Interface) (o : Heap.Oracle) (b : Budget) :
    Config Window → Scope → List Advice → List Scope → Prop
  | _,_,[],[] => True
  | c,s,adv::advs,t::tail =>
    Answered p a o c s t ∧ Recorded p a o b (step machine p b adv c).state t advs tail
  | _,_,_,_ => False

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s : Scope} {c : Config Window} {r : Reply Scope Full.Value} {fuel : Nat} {b : Budget}
    {out : Answer Window Scope Full.Value}

theorem answered (ran : effectAt machine (engine a o) p f s c.live.stack = .ok r) :
    Answered p a o c s r.data := by
  intro x k y d i args ghosts site sp pos found
  rw [pos,effectAt,found] at ran
  change perform a o p f s (.Call (some d) (.Fn i) args ghosts) = .ok r at ran
  by_cases user : (p.fns[i]?).any (fun g => g.body.isSome) = true
  · obtain ⟨g,atG,code,body⟩ := (show ∃ g, p.fns[i]? = some g ∧ ∃ code,
        g.body = some code by simpa only [Option.any_eq_true,Option.isSome_iff_exists] using user)
    exact .inl ⟨g,code,atG,body⟩
  right
  have plain : route p (.Call (some d) (.Fn i) args ghosts) = none := by
    unfold route
    split <;> try rfl
    rename_i eq
    cases eq
    exact if_neg user
  simp only [perform,plain,Alias.perform,Shared.perform] at ran
  split at ran <;> try contradiction
  rename_i t did
  cases ran
  exact primitive did

theorem recorded (ran : drive machine (engine a o) p f b fuel c s = .success out) :
    Recorded p a o b c s out.choices out.history := by
  induction fuel generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i reply issued
    have one := answered issued
    dsimp only at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    · cases next : drive machine (engine a o) p f b n
        (step machine p b reply.advice c).state reply.data with
      | rejected => rw [next] at ran; contradiction
      | success tail =>
        rw [next] at ran
        cases ran
        exact ⟨one,ih next⟩
    split at ran <;> try contradiction
    cases ran
    exact ⟨one,trivial⟩

theorem receipts {limit : Nat} {q : VC.Input} (ran : enter p a limit q o = .success out) :
    ∃ f c store, p.fns[q.fid]? = some f ∧ Raw.beginAt machine p q.fid = some c ∧
      Calls.prepare p f q.args = some store ∧
      Recorded p a o q.budget c (home (initial store q.next q.fuel)) out.choices out.history := by
  unfold enter at ran
  split at ran <;> try contradiction
  rename_i f c idx start
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  rename_i store ready
  exact ⟨f,c,store,idx,start,ready,recorded ran⟩

#print axioms answered
#print axioms recorded
#print axioms receipts
end Makoto.S1.HostReserve.Shared.Relay
