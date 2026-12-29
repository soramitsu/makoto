import DataErasedMoneyPrefix
import DataErasedLittleWrites

/-! The decimal point and two ASCII digits are written at consecutive
    positions. A snapshot of the prefix has the same three cells. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5800000

def change (xs : List Image) (i : Int) (a b : Image) :=
  replace (replace (replace xs i (.int 46)) (i+1) a) (i+2) b

variable {xs : List Image} {i j : Int} {a b : Image}

theorem keeps (pos : 0 ≤ i) (inView : 0 ≤ j) (out : j < i ∨ i+3 ≤ j) :
    Little.cell (change xs i a b) j = Little.cell xs j := by
  rw [change,Little.other (by omega) inView (by omega),
    Little.other (by omega) inView (by omega),Little.other pos inView (by omega)]

theorem beforeEnd {k : Int} (lo : 0 ≤ j) (hi : j < k) :
    Little.cell (slice xs 0 k) j = Little.cell xs j := by
  have at' : j.toNat < k.toNat := by omega
  simp [Little.cell,slice,nth,lo,List.getElem?_take_of_lt at']

theorem cells (pos : 0 ≤ i) (fits : i+3 ≤ xs.length) :
    let s := slice (change xs i a b) 0 (i+3)
    Little.cell s i = .int 46 ∧ Little.cell s (i+1) = a ∧ Little.cell s (i+2) = b := by
  dsimp
  rw [beforeEnd pos (by omega),beforeEnd (by omega) (by omega),beforeEnd (by omega) (by omega)]
  unfold change
  refine ⟨?_,?_,?_⟩
  · rw [Little.other (by omega) pos (by omega),Little.other (by omega) pos (by omega),
      Little.atIndex pos (by omega)]
  · rw [Little.other (by omega) (by omega) (by omega),Little.atIndex (by omega) (by
      simp only [Subrange.unchanged];omega)]
  · rw [Little.atIndex (by omega) (by simp only [Subrange.unchanged];omega)]

def updates (v : Nat → Term) : List Term :=
  [word (v 6),(v 10).eq (v 6),(v 11).eq (.set false (v 8) (v 10) (.int 46)),
   (v 12).eq (plus (v 6) 1),(v 13).eq (v 12),(v 17).eq (.set false (v 11) (v 13) (v 16)),
   (v 18).eq (plus (v 6) 2),(v 19).eq (v 18),(v 19).lt (.len (v 17)),
   (v 23).eq (.set false (v 17) (v 19) (v 22))]

variable [Meaning] {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem updated (facts : ∀ t ∈ updates v, t.holds p ρ) :
    0 ≤ ((v 6).val p ρ).num ∧
    ((v 6).val p ρ).num+3 ≤ ((v 8).val p ρ).children.length ∧
    ((v 23).val p ρ).children =
      change ((v 8).val p ρ).children ((v 6).val p ρ).num ((v 16).val p ρ) ((v 22).val p ρ) := by
  simp [updates,word,unsigned,plus,numeric] at facts
  obtain ⟨⟨pos,_⟩,i,first,j,t,second,k,u,fit,third⟩ := facts
  rw [u,k,second,first] at fit
  simp only [Image.numInt,Image.childrenNode,Subrange.unchanged] at fit
  refine ⟨pos,by omega,?_⟩
  rw [third,second,first,u,k,t,j,i]
  rfl

theorem actual (facts : ∀ t ∈ (v 24).eq (fields (v 23) (plus (v 6) 3)) :: updates v, t.holds p ρ) :
    let xs := ((v 24).val p ρ).children
    let w := ((v 6).val p ρ).num
    Little.cell xs w = .int 46 ∧ Little.cell xs (w+1) = (v 16).val p ρ ∧
      Little.cell xs (w+2) = (v 22).val p ρ := by
  obtain ⟨eq,h⟩ := List.forall_mem_cons.mp facts
  obtain ⟨lo,hi,e⟩ := updated h
  simp [fields,plus,numeric,e] at eq
  dsimp only
  rw [eq]
  exact cells lo hi

def read (s t : Term) := Term.get (.Int .U8) s t

theorem pointer (s t : Term) :
    (read s t).val p ρ = Little.cell (s.val p ρ).children (t.val p ρ).num := rfl

def written (v : Nat → Term) : List Rule :=
  let s := v 24
  let w := v 6
  let leading := Term.bin .or (w.eq (.int 1)) (nonzero s)
  let values := s.eq (fields (v 23) (plus w 3)) :: updates v
  let decimalFacts := [(v 14).eq (divBy (v 3) 10),(v 15).eq (v 14),(v 16).eq (ascii (v 15)),
    (v 20).eq (modBy (v 3) 10),(v 21).eq (v 20),(v 22).eq (ascii (v 21))]
  let firstByte := (read s (plus w 1)).eq (ascii (divBy (v 3) 10))
  let lastByte := (read s (plus w 2)).eq (ascii (modBy (v 3) 10))
  [⟨⟨leading :: values,leading.and ((read s w).eq (.int 46)),[]⟩,by
      intro m p ρ _ h
      obtain ⟨goal,rest⟩ := List.forall_mem_cons.mp h
      exact ⟨goal,(actual rest).1⟩⟩,
   ⟨⟨decimalFacts ++ values,firstByte.and lastByte,[]⟩,by
      intro m p ρ _ h
      obtain ⟨eqs,rest⟩ := List.forall_mem_append.mp h
      obtain ⟨x,y⟩ := (actual rest).2
      dsimp +zetaDelta at eqs ⊢
      simp [ascii,divBy,modBy,numeric] at eqs
      simp [pointer,plus,divBy,modBy,ascii,numeric,x,y]
      grind only [Image.numInt]⟩]

def reads (g : Obligation) := (written (Shapes.slot g)).any fun q => q.val.applies g

theorem verified {g : Obligation} (ok : reads g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound (q.property _) yes

#print axioms keeps
#print axioms beforeEnd
#print axioms cells
#print axioms updated
#print axioms actual
#print axioms written
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
