import HostMixedReceiptTable

/-! Keep the position inside each function when assembling the rules-v2 stream.
    Empty bodies take no receipt positions. Identical-looking questions are
    distinguished by the original site, class and occurrence within the item. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.PublicBodies
open NativeProof EvidenceReplay

def offset (t : Packet) (k : Nat) : Nat :=
  (t.specs.flatMap id).length + ((t.functions.take k).flatMap Prod.snd).length

def entry (f : Func) (qs : List Ukehi.Question) (j : Nat) (q : Ukehi.Question) : Ukehi.Line :=
  (label "function" (name f.name) (((qs.map draft).take j).map Prod.fst).reverse (draft q).1,
    .obligation q.obligation)

theorem joinedAt {α : Type} {xs : List α} {i : Nat} {x : α}
    (hit : xs[i]? = some x) (before after : List α) :
    (before ++ xs ++ after)[before.length + i]? = some x := by
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  exact hit

theorem emittedAt {ns : List String} {rs : List (List Draft)}
    {owner : String} {ds : List Draft} {j k : Nat} {d : Draft}
    (whereName : ns[k]? = some owner) (whereRow : rs[k]? = some ds)
    (whereDraft : ds[j]? = some d) :
    (emit "function" ns rs)[((rs.take k).flatMap id).length + j]? =
      some (label "function" owner (((ds.take j).map Prod.fst).reverse) d.1,d.2) := by
  induction k generalizing ns rs with
  | zero =>
    cases ns with
    | nil => simp at whereName
    | cons n ns =>
      cases rs with
      | nil => simp at whereRow
      | cons r rs =>
        cases Option.some.inj whereName
        cases Option.some.inj whereRow
        have first := numberAt "function" owner [] ds whereDraft
        rw [List.append_nil] at first
        change (number "function" owner [] ds ++ emit "function" ns rs)[0+j]? = _
        rw [Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).choose]
        exact first
  | succ k ih =>
    cases ns with
    | nil => simp at whereName
    | cons n ns =>
      cases rs with
      | nil => simp at whereRow
      | cons r rs =>
        have size : (number "function" n [] r).length = r.length := by
          simpa only [List.length_map] using congrArg List.length (numberClaims "function" n [] r)
        rw [List.take_succ_cons,List.flatMap_cons,List.length_append,Nat.add_assoc]
        change (number "function" n [] r ++ emit "function" ns rs)[r.length + _]? = _
        rw [← size,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
        exact ih (ns := ns) (rs := rs) whereName whereRow

variable {p : Schema.Program} {t : Packet} {rs : List Ukehi.Row}
    {k i j : Nat} {f : Func} {qs : List Ukehi.Question} {q : Ukehi.Question}

theorem exactPosition (gen : generate p = some t)
    (tagged : (bodies p).mapM (decorate p) = some rs)
    (whereBody : (bodies p)[k]? = some (f,i)) (whereRow : rs[k]? = some (i,qs))
    (whereGoal : qs[j]? = some q) :
    (stream p t rs)[offset t k + j]? = some (entry f qs j q) := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at gen
  obtain ⟨_,fs,specs,ss,_,_,_,_,rfl⟩ := gen
  have agree := Option.some.inj (fs.symm.trans (erased tagged))
  have point := emittedAt (ns := (owners p).map Prod.snd)
    (rs := rs.map (·.2.map draft)) (k := k) (owner := name f.name)
    (ds := qs.map draft) (j := j) (d := draft q)
    (by simp only [owners,List.getElem?_map,whereBody];rfl)
    (by simp only [List.getElem?_map,whereRow];rfl)
    (by simp only [List.getElem?_map,whereGoal];rfl)
  have size := congrArg List.length (emitClaims "spec_fn"
    (owners := p.specFns.map fun s => name s.name)
    (rows := specs.map (·.map draft)) (by simp [(indexed ss).size]))
  simp only [List.length_map,List.length_flatMap,List.map_map,Function.comp_def] at size
  unfold stream offset
  simp only [agree,← List.map_take,List.length_flatMap,List.map_map,Function.comp_def,
    strip,List.length_map,id_eq] at point ⊢
  rw [Nat.add_assoc,← size]
  simp only [entry,← List.map_take,List.map_map,Function.comp_def]
  exact joinedAt point _ _

end Receipts.PublicBodies

#print axioms Receipts.PublicBodies.joinedAt
#print axioms Receipts.PublicBodies.emittedAt
#print axioms Receipts.PublicBodies.exactPosition
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
