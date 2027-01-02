import WindowsPrefixUniversal

/-! When the input domain is executable and the word cap is sufficient,
    derive existence of the complete replay table. The actual checker
    also accepts shorter tables when the observed reads justify them. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan)
open Invocation (Request)

variable {bs : List UInt8} {q : Request} {k : Plan} {limit width cap : Nat}

theorem construct (ok : Domain.prepare bs q.depth limit = some k)
    (large : limitFor q ≤ width) (fit : 257^width ≤ cap)
    (goals : AllGoals bs q k width) :
    ∃ es, verify bs q limit width cap es = some k := by
  have table : ∃ es, (words width).mapM (issue k q width false) = some es := by
    apply existsRows.mpr
    intro xs mem
    have rows : ∃ ys, k.inputs.mapM (sample k (requestAt q xs) width false) = some ys := by
      apply existsRows.mpr
      intro args inside
      obtain ⟨a,t,_⟩ := goals xs mem args inside
      have atRow := (Domain.sameRow (q := requestAt q xs) ok args).trans t
      exact ⟨⟨args,a.grant,a.refusal⟩,sampled.mpr ⟨a,atRow,sufficient atRow large,rfl,rfl⟩⟩
    obtain ⟨ys,made⟩ := rows
    exact ⟨⟨xs,ys⟩,issued.mpr ⟨rfl,made⟩⟩
  obtain ⟨es,hit⟩ := table
  exact ⟨es,replayIff.mpr ⟨ok,built.mpr ⟨fit,hit⟩,goals⟩⟩

theorem existsReplay (ok : Domain.prepare bs q.depth limit = some k)
    (large : limitFor q ≤ width) (fit : 257^width ≤ cap) :
    (∃ es, verify bs q limit width cap es = some k) ↔ Domain.Correct bs q k := by
  constructor
  · rintro ⟨es,hit⟩
    exact sound hit
  intro good
  exact construct ok large fit (complete good ok)

theorem anyWidth (ok : Domain.prepare bs q.depth limit = some k) :
    (∃ width cap es, verify bs q limit width cap es = some k) ↔
      Questions bs q k (limitFor q) := by
  constructor
  · rintro ⟨_,_,_,hit⟩
    exact questions (sound hit)
  intro goals
  exact ⟨limitFor q,257^limitFor q,
    construct ok (Nat.le_refl _) (Nat.le_refl _) ((finiteCalls ok).mpr goals)⟩

#print axioms construct
#print axioms existsReplay
#print axioms anyWidth
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
