import HostFlowDynamicOfudaReplay

/-! Keep the ordinal through all three views. Identify the generated
    line, the selected Ofuda obligation and that line's proof bytes.
    A correct proof at another index cannot discharge the current line. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Ofuda
open NativeProof EvidenceReplay

variable {p : Schema.Program} {t : Packet} {bs file : Bytes} {rows : List Bytes}
    {ids : List Nat} {depth budget : Nat} {h : Header} {ls : List Line}
    {i : Nat} {r : Entry}

theorem certAt (ok : headers h rows = true) (pos : h.entries[i]? = some r) :
    ∃ raw c, rows[i]? = some raw ∧ EvidenceRead.read raw = some c ∧
      EvidenceWire.canonical c = some raw ∧ c.toExpected = h.ask r := by
  simp only [headers,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cs,parsed,agree⟩ := ok
  have asked : (cs.map Cert.toExpected)[i]? = some (h.ask r) := by
    rw [agree,List.getElem?_map,pos]
    rfl
  rw [List.getElem?_map] at asked
  obtain ⟨c,atCert,same⟩ := Option.map_eq_some_iff.mp asked
  have yes : i < rows.length := by
    rw [← (indexed parsed).size]
    exact (List.getElem?_eq_some_iff.mp atCert).choose
  have atRaw := List.getElem?_eq_getElem yes
  obtain ⟨_,other,pass⟩ := (indexed parsed).indexed i _ atRaw
  cases Option.some.inj (atCert.symm.trans other)
  exact ⟨_,c,atRaw,pass,EvidenceRead.exact_bytes _ _ pass,same⟩

theorem rowAt {raw : Bytes} {g : Ukehi.Claim} {gs : List Ukehi.Claim}
    {profile : String} {base : Bytes} (yes : rowsPass p profile base rows gs = true)
    (atRaw : rows[i]? = some raw) (pub : gs[i]? = some g) :
    replayClaim p profile base raw g = true := by
  induction rows generalizing i gs with
  | nil => simp at atRaw
  | cons x more ih =>
    cases gs with
    | nil => simp at pub
    | cons y tail =>
      rw [rowsPass,Bool.and_eq_true] at yes
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at atRaw pub
        subst x y
        exact yes.1
      | succ n => exact ih yes.2 (i := n) atRaw pub

theorem atPosition (ok : verify bs file rows depth budget = some (p,t,ids,h,ls))
    (pos : h.entries[i]? = some r) :
    ∃ k g raw c, ls[i]? = some (k,g) ∧ k.id = r.id ∧ k.cls = r.cls ∧
      (published t)[i]? = some g ∧ rows[i]? = some raw ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      c.toExpected = h.ask r ∧ replayClaim p h.profile h.base raw g = true ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨_,wire,checked,receipt⟩ := verified.mp ok
  have gen := (Automatic.independent receipt).2.1
  obtain ⟨_,⟨_,_,align⟩,agree⟩ := bound gen checked
  have hit := congrArg (fun xs => xs[i]?) agree
  simp only [List.getElem?_map,pos,Option.map_some] at hit
  obtain ⟨⟨k,g⟩,here,eq⟩ := Option.map_eq_some_iff.mp hit
  have pub : (published t)[i]? = some g := by
    rw [← align.terms,List.getElem?_map,here]
    rfl
  obtain ⟨raw,c,atRaw,parsed,encoded,header⟩ := certAt wire pos
  have yes := rowAt (Automatic.rechecked.mp receipt).2 atRaw pub
  exact ⟨k,g,raw,c,here,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2,pub,atRaw,parsed,
    encoded,header,yes,(claimValidity yes).2⟩

#print axioms certAt
#print axioms rowAt
#print axioms atPosition
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
