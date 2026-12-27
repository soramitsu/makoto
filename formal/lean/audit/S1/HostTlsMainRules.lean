import HostTlsDecimal
import HostUpgradeRules

/-! The port cast follows a pair of tests. Each slice endpoint uses the
    negative branch of a short-circuit check together with the length
    equation for the array filled by the host. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsMainRows
open Schema Raw Full Goal WindowRows
open UpgradeRows (flag size lower lowerValid)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def array (i width : Nat) : Term := .var (.free i (.Array (.Int .U8) width))

def extent (a : Term) (n : Nat) : Term :=
  let j := Term.var (.bound 0)
  (a.len.eq (.int n)).and (.all 0 .MathInt (((Term.int 0).le j).imp
    ((j.lt (.int n)).imp ((Term.get (.Int .U8) a j).range .U8))))

def lengths (a b c : Term) (n : Nat) : List Term :=
  [extent a n,b.len.eq a.len,c.eq b]

def index (i j k n pos : Nat) : Rule :=
  ⟨lengths (array i n) (bytes j) (array k n) n,(Term.int pos).lt (array k n).len⟩

def join (j : Nat) : UpgradeRows.Join :=
  ⟨flag j,flag (j+1),flag (j+2),flag (j+3),flag (j+4)⟩

def branch (j : Nat) (rhs : Term) : List Term :=
  let x := join j
  let neg := x.left.eq .no
  UpgradeRows.early x ++ [neg.imp (x.right.eq (.test false rhs)),
    neg.imp (x.no.eq x.right),neg.imp (x.result.eq x.no)]

section
variable {p : Schema.Program} [Meaning] {ρ : Valuation}

private theorem lengthEq {a b c : Term} {n : Nat}
    (all : ∀ h ∈ lengths a b c n, h.holds p ρ) :
    (c.len.val p ρ).num = (n : Int) := by
  simp only [lengths,extent,List.forall_mem_cons,Term.and,Term.eq,Term.holdsAnd,Term.holdsEq] at all
  obtain ⟨⟨len,_⟩,same,copy,_⟩ := all
  rw [Term.valLen,copy,← Term.valLen,same,len,Term.valInt,Image.numInt]

private theorem excluded {a : Term} (off : (Term.test false a).val p ρ = Term.no.val p ρ) :
    ¬ a.holds p ρ := by
  intro yes
  have truth := judgedYes.mpr yes
  rw [Term.valTest] at off
  rw [off] at truth
  simp [Term.no,Image.yes,Image.bool] at truth

private theorem joined {j : Nat} {rhs : Term}
    (all : ∀ h ∈ branch j rhs, h.holds p ρ)
    (off : ((flag (j+4)).eq .no).holds p ρ) :
    ((flag j).eq .no).holds p ρ ∧ ¬ rhs.holds p ρ := by
  simp only [branch,join,UpgradeRows.early,List.cons_append,
    List.nil_append,List.forall_mem_cons,Term.imp,Term.eq,Term.holdsImp,Term.holdsEq,Term.holdsOr] at all
  obtain ⟨choice,yes,copy,check,alias,linked,_⟩ := all
  change (flag (j+4)).val p ρ = Term.no.val p ρ at off
  rcases choice with on | neg
  · rw [copy on,yes on] at off
    simp [Term.yes,Term.no] at off
  · rw [linked neg,alias neg,check neg] at off
    exact ⟨neg,excluded off⟩

private theorem widen {a : Term} (lo : 0 ≤ (a.val p ρ).num)
    (signed : (a.range .I64).holds p ρ) : (a.range .Usize).holds p ρ := by
  rw [rangeHolds] at signed ⊢
  simp [Data.inRange,Data.bits,Data.signed] at signed ⊢
  omega

end

theorem indexValid (i j k n pos : Nat) (inRange : pos < n) : Valid (index i j k n pos) := by
  intro p m ρ all
  have eq := lengthEq (p := p) (ρ := ρ) (a := array i n) (b := bytes j) (c := array k n) (n := n) all
  change (pos : Int) < ((array k n).len.val p ρ).num
  omega

def port (t : Term) (j : Nat) : Rule :=
  ⟨[(flag j).eq (.test false (t.le (.int 0))),(flag (j+4)).eq .no] ++
      branch j (.bin .gt t (.int 65535)), t.range .U16⟩

theorem portValid (t : Term) (j : Nat) : Valid (port t j) := by
  intro p m ρ all
  simp only [port,List.mem_append,or_imp,forall_and,List.forall_mem_cons] at all
  obtain ⟨⟨first,last,_⟩,rest⟩ := all
  obtain ⟨left,hi⟩ := joined rest last
  have lo := excluded (a := t.le (.int 0)) (p := p) (ρ := ρ) (Eq.trans (Eq.symm first) left)
  simp only [Term.le,Term.holdsLe,Term.holdsGt,Term.valInt,Image.numInt] at lo hi
  simp only [port,rangeHolds]
  simp [Data.inRange,Data.bits,Data.signed]
  omega

def endpoint (t : Term) (j lo hi : Nat) : Rule :=
  ⟨[t.range .I64,(flag j).eq (.test false (t.lt (.int lo))),(flag (j+4)).eq .no] ++
    branch j (.bin .gt t (.int hi)),t.range .Usize⟩

theorem endpointValid (t : Term) (j lo hi : Nat) : Valid (endpoint t j lo hi) := by
  intro p m ρ all
  simp only [endpoint,List.mem_append,or_imp,forall_and,List.forall_mem_cons] at all
  obtain ⟨⟨signed,first,last,_⟩,rest⟩ := all
  have left := (joined rest last).1
  have low := excluded (a := t.lt (.int lo)) (p := p) (ρ := ρ) (Eq.trans (Eq.symm first) left)
  simp only [Term.lt,Term.holdsLt,Term.valInt,Image.numInt] at low
  exact widen (by omega) signed

def chained (t : Term) (j lo hi : Nat) : Rule :=
  ⟨[t.range .I64,(flag (j+4+4)).eq .no] ++ branch j (t.lt (.int lo)) ++
    branch (j+4) (.bin .gt t (.int hi)),t.range .Usize⟩

theorem chainedValid (t : Term) (j lo hi : Nat) : Valid (chained t j lo hi) := by
  intro p m ρ all
  simp only [chained,List.mem_append,or_imp,forall_and,List.forall_mem_cons] at all
  obtain ⟨⟨⟨signed,last,_⟩,first⟩,second⟩ := all
  have low := (joined first (joined second last).1).2
  simp only [Term.lt,Term.holdsLt,Term.valInt,Image.numInt] at low
  exact widen (by omega) signed

def upper (t u : Term) (j i k r n : Nat) : Rule :=
  ⟨[u.eq t,(flag (j+4)).eq .no] ++ branch j (.bin .gt t (.int n)) ++
    lengths (array i n) (bytes k) (array r n) n,u.le (array r n).len⟩

theorem upperValid (t u : Term) (j i k r n : Nat) : Valid (upper t u j i k r n) := by
  intro p m ρ all
  simp only [upper,List.mem_append,or_imp,forall_and,List.forall_mem_cons] at all
  obtain ⟨⟨⟨copy,last,_⟩,rest⟩,lens⟩ := all
  have hi := (joined rest last).2
  simp only [Term.holdsGt,Term.valInt,Image.numInt] at hi
  change (u.val p ρ).num ≤ ((array r n).len.val p ρ).num
  rw [show u.val p ρ = t.val p ρ from copy,lengthEq lens]
  omega

def digits := index 0 4 6 5
def mode := index 1 10 12 1 0

def rules : List Rule :=
  [digits 0,digits 1,digits 2,digits 3,digits 4,mode,
   digits 0,(Calc.byte 66).rule,(product 66 10000).rule,
   digits 1,(Calc.byte 70).rule,(product 70 1000).rule,total2.rule,
   digits 2,(Calc.byte 75).rule,(product 75 100).rule,total3.rule,
   digits 3,(Calc.byte 80).rule,(product 80 10).rule,total4.rule,
   digits 4,(Calc.byte 85).rule,total5.rule,adjusted.rule,
   port (signed 88) 89,mode,
   chained (signed 20) 25 1 128,lower (size 101),upper (signed 20) (size 101) 29 2 16 18 128,
   index 123 125 127 1 0,
   endpoint (signed 143) 144 1 4096,lower (size 149),upper (signed 143) (size 149) 144 137 139 141 4096,
   endpoint (signed 158) 159 0 255,lower (size 164),upper (signed 158) (size 164) 159 152 154 156 255]

theorem justified {r : Rule} (mem : r ∈ rules) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact indexValid _ _ _ _ _ (by decide)
    | exact Calc.valid _ (by decide)
    | exact portValid _ _
    | exact endpointValid _ _ _ _
    | exact chainedValid _ _ _ _
    | exact lowerValid _
    | exact upperValid _ _ _ _ _ _ _

#print axioms justified
end Makoto.S1.HostLive.StaticFlow.TlsMainRows
