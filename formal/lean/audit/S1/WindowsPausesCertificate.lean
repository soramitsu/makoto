import WindowsPausesContract

/-! A successful replay is equivalent to exact regeneration and
    correctness for every legal call and every input stream. The
    bounded argument product is only needed for executable replay. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan Tuple)
open Invocation (Request)
variable {k limit cap : Nat} {d : Plan} {q : Request} {args : Tuple} {bs : List UInt8}
    {t : Transcript} {ts : List Transcript}

theorem collectIff (ready : Domain.Ready bs q.depth d) :
    collect k d q cap true args = some t ↔
      collect k d q cap false args = some t ∧ EveryInput k bs q args := by
  constructor
  · intro checked
    obtain ⟨es,hit,_,eq⟩ := collected.mp checked
    refine ⟨collected.mpr ⟨es,hit,nofun,eq⟩,?_⟩
    intro i
    obtain ⟨_,_,_,_,_,a,ok⟩ := replayAt ready checked i
    obtain ⟨made,_,_,good⟩ := verified.mp ok
    exact ⟨a,made,(equivalent made).mpr good⟩
  rintro ⟨made,good⟩
  obtain ⟨es,hit,_,eq⟩ := collected.mp made
  refine collected.mpr ⟨es,hit,?_,eq⟩
  intro _ e mem
  obtain ⟨_,used,_⟩ := (visited hit).2 e mem
  obtain ⟨a,atRow,_,_,pass⟩ := sampled.mp used
  obtain ⟨v,t,valid⟩ := good (Prefix.oracle e.1)
  have translated := (readyRow (q := request q args e.1) ready).symm.trans atRow
  have same : v = a := Option.some.inj (t.symm.trans translated)
  subst v
  exact pass.trans ((validity translated).mpr valid)

theorem fromBytes : replay k bs q limit cap ts = some d ↔
    Domain.prepare bs q.depth limit = some d ∧ record k d q cap = some ts ∧ Contract k bs q d := by
  rw [replayed]
  refine and_congr_right fun ok => ?_
  rw [← finiteCalls ok]
  exact Prefix.traversal (fun _ _ => collectIff (Domain.ready ok))

theorem construct (ok : Domain.prepare bs q.depth limit = some d)
    (large : nodes (Prefix.limitFor q) ≤ cap) (good : Contract k bs q d) :
    ∃ ts, replay k bs q limit cap ts = some d := by
  have table : ∃ ts, record k d q cap = some ts := by
    apply Prefix.existsRows.mpr
    intro args mem
    have total : ∀ x, ∃ n a, sample k d q args x = some (n,a) ∧ n ≤ Prefix.limitFor q := by
      intro x
      obtain ⟨a,t,_⟩ := (finiteCalls ok).mpr good args mem (Prefix.oracle x)
      have atRow := (readyRow (k := k) (q := request q args x) (Domain.ready ok)).trans t
      obtain ⟨n,used,le⟩ := bound atRow
      exact ⟨n,_,sampled.mpr ⟨a,atRow,used,rfl,rfl⟩,le⟩
    have size : weight (Prefix.limitFor q) [[]] ≤ cap := by simpa [weight] using large
    obtain ⟨es,hit⟩ := sufficientNodes total size
    exact ⟨_,collected.mpr ⟨es,hit,nofun,rfl⟩⟩
  obtain ⟨ts,made⟩ := table
  exact ⟨ts,fromBytes.mpr ⟨ok,made,good⟩⟩

theorem existsReplay (ok : Domain.prepare bs q.depth limit = some d) :
    (∃ cap ts, replay k bs q limit cap ts = some d) ↔ Questions k bs q d := by
  constructor
  · rintro ⟨cap,ts,hit⟩
    exact necessary (fromBytes.mp hit).2.2
  intro all
  exact ⟨_,construct ok (Nat.le_refl _) (allCalls (Domain.ready ok) all)⟩

#print axioms collectIff
#print axioms fromBytes
#print axioms construct
#print axioms existsReplay
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
