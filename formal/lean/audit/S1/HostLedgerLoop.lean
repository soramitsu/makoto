import HostLedgerRows

/-! The main function and both callers. The loop uses the returned
    length equality and its actual guard. The untouched third element
    follows from specializing the call's universal frame property. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def three (x y v : Int) := Term.node (.Array word 3) .list
  (.cons (.int x) (.cons (.int y) (.cons (.int v) .nil)))
def two (x y : Int) := Term.node (.Array word 2) .list (.cons (.int x) (.cons (.int y) .nil))
def before (n : Nat) := arr n 0
def after (n : Nat) := arr n 3
def kept (n : Nat) := [(Term.len (a 2)).eq (.len (before n)),(after n).eq (a 2)]

def pre : List Group :=
  [⟨[],[(before 3).eq (three 100 50 0)],[requires (before 3) (.int 0) (.int 2)]⟩,
   ⟨[],[(before 3).eq (three 5 6 7)],[requires (before 3) (.int 0) (.int 1)]⟩,
   ⟨[],[(before 2).eq (two 5 18446744073709551615)],[requires (before 2) (.int 0) (.int 1)]⟩]

def start : Group :=
  ⟨[],[(before 3).eq (three 100 50 0),(z 6).eq (.int 0)] ++ kept 3,
    [(z 6).le (.len (after 3)),requires (after 3) (.int 1) (.int 0)]⟩

def looping :=
  [(z 8).eq (.len (after 3)),(b 9).eq (.test false ((z 7).lt (z 8))),(b 9).eq .yes]

def bounds : Group := ⟨[],looping,[(z 7).lt (.len (after 3))]⟩

def iterate : Group :=
  ⟨[],looping ++ [(z 12).eq (z 7),(z 13).eq (add (z 12) (.int 1)),(z 14).eq (z 13)],
    [(z 14).le (.len (after 3)),((Term.int 0).le (sub (.len (after 3)) (z 7))).and
      ((sub (.len (after 3)) (z 14)).lt (sub (.len (after 3)) (z 7)))]⟩

def increment : Group :=
  ⟨[],looping ++ [(z 12).eq (z 7),(z 7).range .Usize,(before 3).eq (three 100 50 0)] ++ kept 3,
    [(add (z 12) (.int 1)).range .Usize]⟩

def returned (n : Nat) (amount : Int) :=
  [Term.bin .iff ((b 1).eq .yes) (enough (before n) (.int 0) (.int 1) (.int amount)),
    (b 4).eq (b 1),(b 5).eq (b 4)]

def preserved : Group :=
  ⟨[],[(before 3).eq (three 5 6 7),unchanged (before 3) (a 2) (.int 0) (.int 1)] ++
    kept 3 ++ returned 3 5,
    [(b 5).eq .yes,okIndex (after 3) (.int 2),(get (after 3) (.int 2)).eq (.int 7)]⟩

def refused : Group :=
  ⟨[],[(before 2).eq (two 5 18446744073709551615),
      (Term.not ((b 1).eq .yes)).imp ((a 2).eq (before 2))] ++ kept 2 ++ returned 2 1,
    [.not ((b 5).eq .yes),okIndex (after 2) (.int 0),(get (after 2) (.int 0)).eq (.int 5)]⟩

variable {p : Schema.Program} {ρ : Valuation} [Meaning]

theorem initial : ∀ u ∈ pre, u.Valid p := by
  intro u mem
  simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> intro ρ _ h
  all_goals
    simp only [cons,nil,Term.holdsEq,and_true] at h
    simp only [cons,nil,requires,Term.holdsAnd,Term.holdsLt,Term.holdsNe,Term.valLen,
      h,three,two,Term.valNode,Term.valCons,Term.valNil,Image.childrenNode,Term.valInt,
      Image.numInt,List.length_cons,List.length_nil]
    simp only [ne_eq,sameInt,and_true]
    omega

theorem entered : start.Valid p := by
  intro ρ _ h
  simp only [start,kept,append,cons,nil,Term.holdsEq,Term.valLen,Term.valInt,sameInt] at h
  obtain ⟨⟨literal,init,_⟩,size,copy,_⟩ := h
  simp only [start,cons,nil,requires,Term.holdsAnd,Term.holdsLt,Term.holdsNe,Term.holdsLe,
    Term.valLen,init,copy,Term.valInt,Image.numInt]
  rw [size,literal]
  simp only [three,Term.valNode,Term.valCons,Term.valNil,Image.childrenNode,
    List.length_cons,List.length_nil,ne_eq,sameInt,and_true]
  omega

theorem guarded (h : All p ρ looping) :
    ((z 7).val p ρ).num < ((after 3).val p ρ).children.length := by
  simp only [looping,cons,nil,Term.holdsEq,Term.valLen,Term.valTest,Term.holdsLt] at h
  obtain ⟨len,test,yes,_⟩ := h
  rw [test,len,Image.numInt] at yes
  exact testTrue.mp yes

theorem readSafe : bounds.Valid p := by
  intro ρ _ h
  exact cons.mpr ⟨guarded h, nil.mpr trivial⟩

theorem progresses : iterate.Valid p := by
  intro ρ _ h
  obtain ⟨loop,steps⟩ := append.mp h
  have lt := guarded loop
  simp only [cons,nil,Term.holdsEq,add,Term.valBin,Term.valInt,Image.numInt,numeric] at steps
  obtain ⟨copy,inc,put,_⟩ := steps
  simp only [iterate,cons,nil,Term.holdsAnd,Term.holdsLe,Term.holdsLt,sub,Term.valLen,
    Term.valBin,Term.valInt,put,inc,copy,Image.numInt,numeric,and_true]
  omega

theorem plusOne : increment.Valid p := by
  intro ρ _ h
  simp only [increment,kept,append] at h
  obtain ⟨⟨loop,steps⟩,ret⟩ := h
  have lt := guarded loop
  simp only [cons,nil,Term.holdsEq,Term.valLen,sameInt] at ret steps
  obtain ⟨size,copy,_⟩ := ret
  obtain ⟨old,range,literal,_⟩ := steps
  rw [copy] at lt
  have same : ((a 2).val p ρ).children.length = 3 := by
    have source : ((before 3).val p ρ).children.length = 3 := by rw [literal]; rfl
    omega
  rw [same] at lt
  simp only [increment,cons,nil,Term.range,Term.holdsAnd,Term.holdsLe,add,Term.valBin,
    Term.valInt,Image.numInt,old,numeric,and_true] at range ⊢
  have min : Goal.low .Usize = 0 := by decide
  have max : Goal.high .Usize = 18446744073709551615 := by decide
  rw [min,max] at range ⊢
  omega

theorem unchangedThird : preserved.Valid p := by
  intro ρ _ h
  simp only [preserved,returned,kept,append,cons,nil,Term.holdsEq,
    Term.holdsIff,Term.valLen,sameInt] at h
  obtain ⟨⟨⟨lit,frame,_⟩,size,copy,_⟩,test,move,read,_⟩ := h
  have len : ((a 2).val p ρ).children.length = 3 := by
    have first : ((before 3).val p ρ).children.length = 3 := by rw [lit]; rfl
    omega
  have ok : (enough (before 3) (.int 0) (.int 1) (.int 5)).holds p ρ := by
    simp only [enough,Term.holdsAnd,Term.holdsGe,Term.holdsLe,add,Term.valBin,get,Term.valGet,lit]
    change (5 : Int) ≥ 5 ∧ 6 + 5 ≤ 18446744073709551615
    decide
  have same := (Term.holdsAll.mp frame) (.int 2) .math
  simp only [Term.holdsImp,Term.holdsAnd,okIndex,Term.holdsLt,Term.holdsLe,Term.holdsEq,
    Term.holdsNe,get,a,before,arr,Term.valVar,Term.valLen,Term.valInt,Term.valGet,
    Valuation.with,reduceCtorEq,if_true,if_false,Image.numInt] at same
  simp only [a,Term.valVar] at len
  have fixed := same (by omega) (by simp [Image.int])
  simp only [before,arr,Term.valVar] at lit
  rw [lit] at fixed
  simp only [preserved,cons,nil,okIndex,Term.holdsAnd,Term.holdsLt,Term.holdsLe,
    get,Term.holdsEq,Term.valInt,Term.valLen,Term.valGet,copy,read,move,
    test.mpr ok,Image.numInt]
  exact ⟨trivial,⟨by decide,by exact show (2 : Int) < ((a 2).val p ρ).children.length from
    (by simp only [a,Term.valVar]; omega)⟩,fixed,trivial⟩

theorem tooLarge : refused.Valid p := by
  intro ρ _ h
  simp only [refused,returned,kept,append,cons,nil,Term.holdsImp,Term.holdsNot,
    Term.holdsEq,Term.holdsIff] at h
  obtain ⟨⟨⟨lit,frame,_⟩,_,copy,_⟩,test,move,read,_⟩ := h
  have bad : ¬(enough (before 2) (.int 0) (.int 1) (.int 1)).holds p ρ := by
    simp only [enough,Term.holdsAnd,Term.holdsGe,Term.holdsLe,add,Term.valBin,get,
      Term.valGet,lit]
    change ¬((5 : Int) ≥ 1 ∧ 18446744073709551615 + 1 ≤ 18446744073709551615)
    decide
  have denied := mt test.mp bad
  simp only [refused,cons,nil,okIndex,Term.holdsAnd,Term.holdsLt,Term.holdsLe,
    get,Term.holdsEq,Term.holdsNot,Term.valInt,Term.valLen,Term.valGet,copy,
    frame denied,lit,read,move,Image.numInt]
  exact ⟨denied,⟨by decide,show (0 : Int) < 2 by decide⟩,rfl,trivial⟩

def callers := pre ++ [start,bounds,iterate,increment,preserved,refused]

theorem callersValid : ∀ u ∈ callers, u.Valid p := by
  intro u mem
  simp only [callers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with hit | rfl | rfl | rfl | rfl | rfl | rfl
  · exact initial _ hit
  · exact entered
  · exact readSafe
  · exact progresses
  · exact plusOne
  · exact unchangedThird
  · exact tooLarge

#print axioms callersValid
end Makoto.S1.HostReserve.VC.Package.Ledger
