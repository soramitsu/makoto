import WindowsPrefixCoverage

/-! The finite table covers every stream, including every choice of
    input after EOF. Its width is a checked upper bound on consumption,
    never an instruction to truncate an execution. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan prepare)
open Invocation (Request)

variable {bs : List UInt8} {q : Request} {k : Plan} {limit width cap : Nat}
    {es : List Evidence}

def AllGoals (bs : List UInt8) (q : Request) (k : Plan) (width : Nat) : Prop :=
  ∀ xs ∈ words width, Domain.AllGoals bs (requestAt q xs) k

theorem sound (ok : verify bs q limit width cap es = some k) : Domain.Correct bs q k := by
  apply Domain.allInputs (q := q) (verified.mp ok).1
  intro i
  obtain ⟨_,_,_,_,hit⟩ := coverage ok i
  exact (Domain.replayIff.mp hit).1

theorem complete (good : Domain.Correct bs q k) (ok : prepare bs q.depth limit = some k) :
    AllGoals bs q k width := by
  intro xs _
  apply Domain.complete (q := requestAt q xs) ok
  intro m law args legal req i
  exact good m law args legal req i

theorem equivalent (ok : prepare bs q.depth limit = some k)
    (made : record k q width cap = some es) :
    AllGoals bs q k width ↔ Domain.Correct bs q k :=
  ⟨fun valid => sound (es := es) (width := width) (cap := cap) (limit := limit)
    (replayIff.mpr ⟨ok,made,valid⟩),fun c => complete c ok⟩

theorem fromBytes : verify bs q limit width cap es = some k ↔
    prepare bs q.depth limit = some k ∧ record k q width cap = some es ∧
      Domain.Correct bs q k := by
  constructor
  · intro hit
    obtain ⟨built,made,_⟩ := replayIff.mp hit
    exact ⟨built,made,sound hit⟩
  rintro ⟨ok,made,good⟩
  exact replayIff.mpr ⟨ok,made,complete good ok⟩

theorem atCall (ok : verify bs q limit width cap es = some k) (i : Calls.Oracle)
    {m : Goal.Meaning} {args : Domain.Tuple} (admit : Static.Admissible k.core k.fn args)
    (req : @Goal.Requires m k.core k.fn args) :
    ∃ e ∈ es, Agree width (oracle e.bytes) i ∧
      (∀ d ∈ es, Agree width (oracle d.bytes) i → d = e) ∧
      ∃ u ∈ e.rows, u.args = args ∧ (∀ v ∈ e.rows, v.args = args → v = u) ∧
        ∃ a, Invocation.verify bs {{q with input := i} with args := args} u.grant u.refusal = some a := by
  obtain ⟨e,mem,same,unique,hit⟩ := coverage ok i
  exact ⟨e,mem,same,unique,Domain.replayedAt (m := m) (q := {q with input := i}) (xs := args) hit admit req⟩

#print axioms sound
#print axioms complete
#print axioms equivalent
#print axioms fromBytes
#print axioms atCall
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
