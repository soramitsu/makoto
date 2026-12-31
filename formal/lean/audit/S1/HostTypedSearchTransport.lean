import HostTypedSearchVectors
import HostTypedSearchSource

/-! Complete, canonical evidence for the Lean searcher. It contains
    no source terms, goal lists, claim verdicts or search decisions.
    Replay reads the original Core anew and rebuilds all obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery.Wire
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Raw.Full.Goal.Ranked.LexRank
open Raw.Full.Goal.Ranked.LexRank.Symbolic
open Guarded.Weighted
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText

def ordering : Format Raw.Full.Goal.Ranked.LexRank.Groups.Rule :=
  (natural.pair (natural.collect.pair natural)).convert
    (fun r => (r.group,r.positions,r.phase)) (fun (i,ps,k) => ⟨i,ps,k⟩) (fun _ => rfl)

def form : Format Form :=
  (integer.pair integer.collect).convert (fun f => (f.bias,f.weights))
    (fun (b,ws) => ⟨b,ws⟩) (fun _ => rfl)

def cut : Format Cut :=
  (integer.collect.pair integer).convert (fun c => (c.weights,c.divisor))
    (fun (ws,d) => ⟨ws,d⟩) (fun _ => rfl)

def proof : Format Derivation :=
  (cut.collect.pair (cut.collect.pair cut.collect)).convert
    (fun r => (r.bound,r.base,r.successor))
    (fun (a,b,c) => ⟨a,b,c⟩) (fun _ => rfl)

def certificate : Format Combinations.Certificate :=
  (proof.collect.pair cut.collect.collect).convert
    (fun c => (c.bodies,c.claims)) (fun (bs,cs) => ⟨bs,cs⟩) (fun _ => rfl)

def proposal : Format Proposal :=
  (ordering.collect.pair (form.collect.pair (integer.collect.collect.pair certificate))).convert
    (fun z => (z.scheme,z.hints,z.witnesses,z.certificate))
    (fun (u,h,w,c) => ⟨u,h,w,c⟩) (fun _ => rfl)

def serialize := proposal.write

def parse (bytes : Octets) : Option Proposal := do
  let (z,rest) ← proposal.read bytes
  if rest = [] ∧ serialize z = bytes then return z else none

def produce (bs : Octets) (d limit : Nat) : Option Octets :=
  (search bs d limit).map serialize

def check (bs : Octets) (b d : Nat) (bytes : Octets) := do
  let z ← parse bytes
  replay bs b d z

variable {z : Proposal} {bs bytes : Octets} {b d limit : Nat} {p : Schema.Program} {t : Packet}

theorem roundtrip (z : Proposal) : parse (serialize z) = some z := by
  have exactRead := proposal.exactRead z []
  rw [List.append_nil] at exactRead
  simp [parse,serialize,exactRead]

theorem canonical : parse bytes = some z ↔ serialize z = bytes := by
  constructor
  · intro hit
    obtain ⟨⟨choice,rest⟩,_,ok⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at ok
    split at ok
    · rename_i eq
      cases ok
      exact eq.2
    contradiction
  rintro rfl
  exact roundtrip _

theorem trailing (z : Proposal) (b : UInt8) (tail : Octets) :
    parse (serialize z ++ b::tail) = none := by
  simp [parse,serialize,proposal.exactRead]

theorem accepted : check bs b d bytes = some (p,t) ↔
    ∃ z, serialize z = bytes ∧ replay bs b d z = some (p,t) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,canonical]

theorem restored (bs : Octets) (b d limit : Nat) :
    (produce bs d limit).bind (check bs b d) = verify bs b d limit := by
  unfold produce verify
  cases h : search bs d limit with
  | none => rfl
  | some z => simp [check,roundtrip]

theorem valid (pass : check bs b d bytes = some (p,t)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p = some t ∧ AllGoals p t ∧
    Raw.Full.Goal.Ranked.Correct p ∧
    (∀ m, Raw.Full.Goal.Follows p m →
      @Cooperative.Network.Typed.Contracts.Correct m p) ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨_,_,hit⟩ := accepted.mp pass
  obtain ⟨same,made,_,_,_,_,all,_⟩ := Combinations.source hit
  exact ⟨same,made,all,Combinations.correct hit⟩

#print axioms roundtrip
#print axioms canonical
#print axioms trailing
#print axioms accepted
#print axioms restored
#print axioms valid
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery.Wire
