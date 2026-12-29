import DataErasedVarintRead

/-! Both match branches in the generated logical questions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

def keyTest (v : Nat → Term) :=
  let same := (v 21).eq .no
  [(v 20).eq (payload (v 19)),(v 21).eq (.test false ((v 17).ne (v 7))),
    same.imp ((v 23).eq (v 0)),same.imp ((v 24).eq (Little.mul (v 23) (.int 8))),
    same.imp ((v 25).eq (.test false ((v 20).ne (v 24)))),same.imp ((v 26).eq (v 25)),
    same.imp ((v 27).eq (v 26)),(v 27).eq .yes]

def valTest (v : Nat → Term) :=
  let same := (v 34).eq .yes
  let checks := [(v 33).eq (payload (v 32)),(v 34).eq (.test false ((v 33).eq (v 1))),
    same.imp ((v 35).eq (.test false ((v 30).eq (v 13)))),same.imp ((v 36).eq (v 35)),
    same.imp ((v 38).eq (v 36)),(v 39).eq (v 38),(v 41).eq (v 39)]
  ((checks.map (success (v 32)).imp) ++ [(v 42).eq (v 41),(v 45).eq (v 42)]).map
    (success (v 19)).imp

private theorem noDiff {a : Image} : judged (a ≠ a) = Image.bool false := by
  simp [judged,Image.bool]
private theorem same {a : Image} : judged (a = a) = Image.bool true := by
  simp [judged,Image.bool]

def never (v : Nat → Term) (other : Term) : Rule :=
  ⟨⟨left v other ++ keyTest v,Term.no.eq .yes,[]⟩,by
    intro p ρ _ facts
    obtain ⟨keys,checks⟩ := List.forall_mem_append.mp facts
    have h := keyRead keys
    simp only [keyTest,List.forall_mem_cons,Term.imp,Term.holdsImp,Term.holdsEq,Term.valTest,
      Term.holdsNe,Little.mul,Term.valBin,Term.valInt,numeric,Image.numInt,h.advanced,h.num,
      noDiff] at checks
    obtain ⟨x,flag,a,b,c,d,e,t,_⟩ := checks
    have same := a flag
    have mul := b flag
    have ne := c flag
    have eq := (e flag).trans ((d flag).trans ne)
    rw [x,mul,same,noDiff] at eq
    rw [eq] at t
    exact (show False from by cases t).elim⟩

def ready (v : Nat → Term) (other : Term) : Rule :=
  ⟨⟨left v other,fits (v 11) (v 17) (v 13),[]⟩,by
    intro p ρ _ facts
    have h := keyRead facts
    simp only [left,List.forall_mem_cons,List.forall_mem_append] at facts
    have both := facts.2.2
    simp only [readBoth,List.forall_mem_append] at both
    have value := (field both.2).value
    rw [fits,Term.holdsAnd,Term.holdsLe,Term.holdsLe,h.advanced]
    exact ⟨Int.le_of_lt value.1.1.1.2,value.1.1.2⟩⟩

def returns (v : Nat → Term) (one two : Term) : Rule :=
  ⟨⟨(left v one ++ right v two) ++ valTest v,(v 45).eq .yes,[]⟩,by
    intro p ρ _ facts
    obtain ⟨readers,checks⟩ := List.forall_mem_append.mp facts
    obtain ⟨first,second⟩ := List.forall_mem_append.mp readers
    have h := (keyRead first).yes
    have r := valReadBack first second
    have good := r.yes
    simp only [valTest,List.forall_mem_map,List.forall_mem_append,List.forall_mem_cons,
      Term.imp,Term.holdsImp,Term.holdsEq,Term.valTest,r.advanced,r.num] at checks
    obtain ⟨⟨x,flag,a,b,c,d,e,_⟩,f,t,_⟩ := checks
    have eq := x h good
    have test := flag h good
    rw [eq,same] at test
    have ret := (t h).trans ((f h).trans ((e h good).trans ((d h good).trans
      ((c h good test).trans ((b h good test).trans (a h good test))))))
    exact ret.trans (show judged True = Image.bool true by simp [judged,Image.bool])⟩

def fallback : Term → Option Term
  | .bin .imp _ (.bin .eq (.ite _ _ other) _) => some other
  | _ => none

def guarded : Term → Option Term
  | .bin .imp _ t => fallback t
  | _ => none

def reader (g : Obligation) : List Rule :=
  let v := localSlot g
  let first := (g.hyps.findSome? fallback).getD .nil
  let second := (g.hyps.findSome? guarded).getD .nil
  [never v first,ready v first,returns v first second]

def rules (g : Obligation) : List Rule :=
  let v := localSlot g
  keyFits v ++ bounds v ++ overflow v ++ keyRules v ++ laws v ++ quantified g ++ reader g

def admits (g : Obligation) := (rules g).any fun r => r.val.applies g

theorem valid {p : Program} {g : Obligation} (ok : admits g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Interleaved.Table.Shapes.Pattern.sound q.property yes

#print axioms returns
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased.Varint
