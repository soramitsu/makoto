import DataErasedMoneyAgreement

/-! Combine the checked pattern rules. All proofs quantify over the
    meaning of specification functions. The unproved questions remain
    in the original order, including every law the execution uses. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000

def leadingDigit (v : Nat → Term) : Rule :=
  let n := v 2
  let x := v 4
  let again := (v 9).eq .yes
  let done := (v 9).eq .no
  let guards := [(v 9).eq (.test false (.bin .ge n (.int 10))),.bin .or again done,
    again.imp (nonzero (v 12)),again.imp ((v 13).eq (v 12)),done.imp ((v 13).eq (v 8))]
  let firstDigit := [writes (v 1) n (v 0),(n.lt (.int 10)).imp ((width n).eq (.int 1)),
    (v 3).eq (minus (v 1) 1),x.eq (v 3),x.lt (.len (v 0)),
    (v 5).eq (modBy n 10),(v 6).eq (v 5),(v 7).eq (ascii (v 6)),
    (v 8).eq (.set false (v 0) x (v 7))]
  ⟨⟨guards ++ firstDigit,(positive n).imp (nonzero (v 13)),[]⟩,by
    intro m p ρ _ h
    dsimp +zetaDelta at h ⊢
    simp [writes,space,Term.yes,Term.no,positive,nonzero,first,minus,modBy,ascii,numeric] at h ⊢
    obtain ⟨test,either,known,run,stop,⟨_,size⟩,short,endAt,idx,fits,mod',x,byte,e⟩ := h
    intro pos
    rcases either with ok | no
    · rw [run ok]
      exact known ok
    · have small : ((v 2).val p ρ).num < 10 := by
        rw [test,Shapes.judgedNo] at no
        exact Int.lt_of_not_ge no
      rw [idx,endAt,size,short small] at fits e
      simp only [Image.numInt,Int.sub_self] at fits e
      rw [stop no,e]
      change Little.cell (replace _ 0 _) 0 ≠ _
      rw [Little.atIndex (by omega) fits]
      simp [byte,x,mod',Image.int]
      omega⟩

def noZero (g : Obligation) := (leadingDigit (Shapes.slot g)).val.applies g

variable [Meaning] {p : Program} {g : Obligation}

theorem leadingByte (ok : noZero g = true) : g.Valid p :=
  Shapes.Pattern.sound ((leadingDigit _).property _) ok

def proved (g : Obligation) := accepts g || sizes g || finals g || prefixes g || reads g ||
  preserved g || noZero g || Subrange.accepts g || decide (g.claim ∈ g.hyps)

theorem sound (ok : proved g = true) : g.Valid p := by
  simp only [proved,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
  · exact valid h
  · exact sized h
  · exact result h
  · exact bounded h
  · exact verified h
  · exact preservation h
  · exact leadingByte h
  · exact Subrange.valid h
  · exact fun _ _ facts => facts _ h

def eligible (i : Nat) (g : Obligation) :=
  (i == 10 || i == 16) && decide (g.cls ≠ .lemmaLaw) && proved g

def remove (item : Nat × List Obligation) :=
  (item.1,item.2.filter fun g => !eligible item.1 g)

def remaining (rows : Rows) := rows.map remove

theorem complete {rows : Rows} (rest : All p (remaining rows)) : All p rows := by
  intro item mem goal inside
  cases check : eligible item.1 goal with
  | true => exact sound (Bool.and_eq_true_iff.mp check).2
  | false =>
    exact rest _ (List.mem_map_of_mem (f := remove) mem)
      goal (List.mem_filter.mpr ⟨inside,by simp [check]⟩)

#print axioms sound
#print axioms complete
#print axioms leadingDigit
#print axioms leadingByte
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
