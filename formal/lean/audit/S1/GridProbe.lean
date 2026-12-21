import GridChecks
import ForestProbe

/-! A successful allocation at the chosen site supplies its payload.
Read off both checked additions before realizing the range aliases.
No premise of the other arm is needed. -/
namespace Makoto.S1.Grid
open Projection
open Forest (Cursor Lengths)
open Multi (Cell Fills fills_cons fills_append scalar)
open Cross (Vars Facts asNum required)
open Chain (pick)

variable {ρ : Env} {ns : List Nat} {g : Call} {s : Cursor} {i j r t u site n k : Nat}
  {a : Arg} {hs : Facts} {vs : Vars}

def Arg.probe (a : Arg) (n k : Nat) : List Cell :=
  [scalar (a.lo.atPoint n k),scalar (a.hi.atPoint n k),
   scalar (a.lo.atPoint n k),scalar (a.hi.atPoint n k)]

theorem Arg.realize (good : Valid (a.rows i j r u t site vs hs))
    (pre : Holds ρ hs) (pt : Point ρ i j n k)
    (lay : Fills ρ u (a.probe n k)) : Holds ρ (a.facts i j r u) := by
  simp only [probe,fills_cons,Cell.read,scalar] at lay
  obtain ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨w,_⟩,_⟩ := lay
  simp only [rows,valid_cons,valid_nil,and_true] at good
  obtain ⟨first,second,order,bound⟩ := good
  have lo := (word_iff _ _ (a.lo.term i j)).mp (first ρ pre)
  rw [Index.eval_term _ pt] at lo
  have left : Holds ρ (asNum u (a.lo.term i j)) := by
    rw [Cross.asNum_iff,x,Index.eval_term _ pt]
    exact ⟨rfl,lo⟩
  have prefix₁ := holds_append.mpr ⟨pre,left⟩
  have hi := (word_iff _ _ (a.hi.term i j)).mp (second ρ prefix₁)
  rw [Index.eval_term _ pt] at hi
  have right : Holds ρ (asNum (u+1) (a.hi.term i j)) := by
    rw [Cross.asNum_iff,y,Index.eval_term _ pt]
    exact ⟨rfl,hi⟩
  have prefix₂ := holds_append.mpr ⟨prefix₁,right⟩
  have le : ρ.ints u ≤ ρ.ints (u+1) := order ρ prefix₂
  have endOk : ρ.ints (u+1) ≤ (ρ.lists r).length := bound ρ prefix₂
  rw [facts_iff pt,x,y,show ρ.ints (u+2) = _ from z,show ρ.ints (u+3) = _ from w]
  rw [x,y] at le
  rw [y] at endOk
  exact ⟨⟨⟨rfl,lo⟩,⟨rfl,hi⟩⟩,⟨rfl,lo⟩,⟨rfl,hi⟩,le,endOk⟩

theorem Arg.necessary (bounds : Holds ρ (a.facts i j r u)) (pt : Point ρ i j n k)
    (len : (ρ.lists r).length = Forest.size ns a.root)
    (nz : (required r (u+2)).eval ρ 0) : a.Fits ns n k := by
  have h := (facts_iff pt).mp bounds
  have lt : ρ.ints (u+2) < ρ.ints (u+3) :=
    (Cross.required_iff h.2.1.2.1 h.2.2.2.2).mp nz
  unfold Fits
  omega

def Call.probe (g : Call) (n k : Nat) : List Cell :=
  [scalar 0,scalar 0,scalar 0] ++ g.a.probe n k ++ g.b.probe n k ++ g.c.probe n k

theorem Call.rows_necessary (ord : g.Bounded ns.length)
    (good : Valid (g.rows s ns.length i j vs hs))
    (pre : Holds (pick ρ s.base) hs) (pt : Point ρ i j n k)
    (x : ρ.ints (ns.length+1) = 0) (lens : Lengths ρ ns s.root)
    (lay : Fills ρ s.base (g.probe n k)) : g.Fits ns n k := by
  simp only [rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at good
  obtain ⟨⟨⟨first,second⟩,third⟩,na,nb,nc⟩ := good
  simp only [probe,fills_append] at lay
  obtain ⟨⟨⟨prefix₀,a⟩,b⟩,c⟩ := lay
  have z := (fills_cons.mp (fills_cons.mp (fills_cons.mp prefix₀).2).2).1.1
  let τ := pick ρ s.base
  have start := holds_append.mpr ⟨pre,Forest.granted (s := s) x z⟩
  have p := Arg.realize first start pt a
  have p' := holds_append.mpr ⟨start,p⟩
  have q := Arg.realize second p' pt b
  have r := Arg.realize third (holds_append.mpr ⟨p',q⟩) pt c
  have all := holds_append.mpr ⟨start,holds_append.mpr ⟨holds_append.mpr ⟨p,q⟩,r⟩⟩
  exact ⟨Arg.necessary p pt (lens _ ord.1.1) (na τ all),
    Arg.necessary q pt (lens _ ord.2.1.1) (nb τ all),
    Arg.necessary r pt (lens _ ord.2.2.1.1) (nc τ all)⟩

end Makoto.S1.Grid
