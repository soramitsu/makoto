import DataErasedLittleWrites

/-! Recover the written value from the exact indexed equations. Selection
    is per question and checks each premise again on the regenerated row. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
attribute [local instance] words

theorem fourValue {s : Bytes} {a : Int} (start : 0 ≤ a) (end' : a+4 ≤ s.length) :
    value s a (a+4) 0 = (cell s a).num + 256 * ((cell s (a+1)).num +
      256 * ((cell s (a+2)).num + 256 * ((cell s (a+3)).num + 256 * 0))) := by
  rw [first start (by omega) end',first (by omega) (by omega) end',
    show a+1+1 = a+2 by omega,first (by omega) (by omega) end',
    show a+2+1 = a+3 by omega,first (by omega) (by omega) end',empty (by omega)]

def assembled (v : Nat → Term) :=
  let s := v 23
  let a := v 1
  (le0 s a (plus a 4)).eq (cons (get s a) (cons (get s (plus a 1))
    (cons (get s (plus a 2)) (cons (get s (plus a 3)) (.int 0)))))

def assemble (v : Nat → Term) : Rule :=
  ⟨⟨width v ++ updates v,assembled v,[]⟩,by
    intro p ρ _ facts
    simp [width,word,unsigned,updates,store,plus,add,room,numeric] at facts
    obtain ⟨pos,len,b,c,d,e⟩ := facts
    have fits : ((v 1).val p ρ).num + 4 ≤ ((v 23).val p ρ).children.length := by
      simpa [e,d,c,b,Image.children] using len
    simp only [assembled,le0,cons,readInt,Term.holdsEq,byte,plus,add,mul,base,
      Term.valBin,Term.valInt,numeric,Image.numInt]
    rw [fourValue pos.1 fits]⟩

def result4 (v : Nat → Term) : Rule :=
  let sums := [(v 2).eq (cons (v 7) (v 3)),(v 3).eq (cons (v 9) (v 4)),
    (v 4).eq (cons (v 11) (v 5))]
  let known := [assembled v,endAt v,(v 12).eq (v 5)]
  ⟨⟨known ++ cells v ++ sums,(le0 (v 23) (v 1) (v 24)).eq (v 2),[]⟩,by
    intro p ρ _ facts
    simp [known,assembled,endAt,cells,sums,cons,le0,readInt,base,plus,add,mul,numeric] at facts
    rw [Term.holdsEq,readInt]
    grind only [Image.numInt]⟩

def callee (v : Nat → Term) : List Rule :=
  digits v ++ fits (v 0) (v 1) ++ indexChecks v ++ finalSize v ++ reads v ++
    [preserved v,assemble v,result4 v]

def admits (g : Obligation) : Bool :=
  let v := Table.Shapes.slot g
  Universal.admits g || (rules v ++ callee v).any fun r => r.val.applies g

def complete (rows : Table.Rows) := rows.all fun item => item.2.all admits

theorem valid {p : Program} {g : Obligation} (ok : admits g = true) : g.Valid p := by
  rcases (Bool.or_eq_true _ _).mp ok with easy|matched
  · exact Universal.valid easy
  · exact selected matched

theorem allRows {p : Program} {rows : Table.Rows} (ok : complete rows = true) : Table.All p rows := by
  intro item member g inside
  exact valid (List.all_eq_true.mp (List.all_eq_true.mp ok item member) g inside)

#print axioms fourValue
#print axioms valid
#print axioms allRows
end Makoto.S1.Raw.Full.Goal.Erased.Little
