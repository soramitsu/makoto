import NestedLoanClaims
import NestedLoanFixtureTypes

/-! Instantiate every original Ukehi declaration with the mathematical
images of actual arguments, including the index temporaries in order.
Both row payloads and independent helper slice lengths are arbitrary. -/
namespace Makoto.S1.Loans.Nested.Fixture.Bridge

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def number (v : UInt8) : Int := v.toNat
def image (xs : List UInt8) : List Int := xs.map number
def payload (x : Row) := [x.a,x.b,x.c,x.d,x.e,x.f]
def model (x : Row) : MakotoPkg.m_main.T_Row := ⟨image (payload x),number x.flag⟩
def pair (x y : Row) : MakotoPkg.m_main.T_Pair := ⟨model x,model y⟩

def Octet (v : Int) := 0 ≤ v ∧ v ≤ 255
def Fits (xs : List UInt8) := xs.length ≤ 18446744073709551615
def Valid (xs : List Int) :=
  0 ≤ Makoto.Seq.len xs ∧ Makoto.Seq.len xs ≤ 18446744073709551615 ∧
  ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len xs → Octet (Makoto.Seq.get xs i)

theorem octet (x : UInt8) : Octet (number x) := by
  have h := x.toNat_lt
  unfold Octet number
  omega

theorem valid (xs : List UInt8) (fits : Fits xs) : Valid (image xs) := by
  unfold Fits at fits
  unfold Valid Makoto.Seq.len image
  rw [List.length_map]
  refine ⟨by omega,by omega,?_⟩
  intro i lo hi
  have inRange : i.toNat < xs.length := by omega
  have ok := octet xs[i.toNat]
  simpa [Makoto.Seq.get,lo,List.getD,List.getElem?_eq_getElem,inRange] using ok

def WellFormed (x : MakotoPkg.m_main.T_Row) :=
  (Makoto.Seq.len x.f_bytes = 6 ∧
    ∀ i : Int, 0 ≤ i → i < 6 → Octet (Makoto.Seq.get x.f_bytes i)) ∧ Octet x.f_flag

theorem wellFormed (x : Row) : WellFormed (model x) :=
  ⟨⟨rfl,(valid (payload x) (by change 6 ≤ 18446744073709551615; decide)).2.2⟩,octet _⟩

/-- The helper has no size precondition in the variant without a copy. -/
def Required (copy : Bool) (a d : List UInt8) :=
  copy = true → 0 < a.length ∧ 0 < d.length

theorem helperBounds (a d : List UInt8) (b c : UInt8) (fa : Fits a) (fd : Fits d)
    (pre : Required true a d) : 0 < a.length ∧ 0 < d.length := by
  have positiveA : Makoto.Seq.len (image a) > 0 := by
    simpa [Makoto.Seq.len,image] using (pre rfl).1
  have positiveD : Makoto.Seq.len (image d) > 0 := by
    simpa [Makoto.Seq.len,image] using (pre rfl).2
  have first := Claims.Copy.goal1 _ _ _ _ (valid a fa) (octet b) (octet c)
    (valid d fd) positiveA positiveD
  have second := Claims.Copy.goal2 _ _ _ _ 0 (valid a fa) (octet b) (octet c)
    (valid d fd) positiveA positiveD rfl (by decide) first
  simpa [Makoto.Seq.len,image] using And.intro first second

structure SiteFacts (copy : Bool) (x y : Row) : Prop where
  leftOrder : (0 : Int) ≤ 2
  leftEnd : (2 : Int) ≤ Makoto.Seq.len (model x).f_bytes
  elem : (2 : Int) < Makoto.Seq.len (model x).f_bytes
  rightOrder : (0 : Int) ≤ 2
  rightEnd : (2 : Int) ≤ Makoto.Seq.len (model y).f_bytes
  apart : (2 : Int) < 0 ∨ (2 : Int) ≤ 2
  call : Required copy [x.a,x.b] [y.a,y.b]

private theorem baseFacts (x y : Row) : SiteFacts false x y := by
  open Claims.Baseline in
    have input := And.intro (wellFormed x) (wellFormed y)
    have l := goal1 (pair x y) input
    have u := goal2 (pair x y) input
    have i := goal3 (pair x y) 0 2 input rfl (by decide) rfl (by decide) l u
    have r := goal4 (pair x y) 0 2 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i
    have v := goal5 (pair x y) 0 2 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i
    have apart := goal6 (pair x y) 0 2 2 0 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i rfl (by decide) rfl (by decide) r v
    exact ⟨l,u,i,r,v,apart,fun h => nomatch h⟩

private theorem copyFacts (x y : Row) : SiteFacts true x y := by
  open Claims.Copy in
    have input := And.intro (wellFormed x) (wellFormed y)
    have l := goal3 (pair x y) input
    have u := goal4 (pair x y) input
    have i := goal5 (pair x y) 0 2 input rfl (by decide) rfl (by decide) l u
    have r := goal6 (pair x y) 0 2 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i
    have v := goal7 (pair x y) 0 2 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i
    have apart := goal8 (pair x y) 0 2 2 0 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i rfl (by decide) rfl (by decide) r v
    have a := goal9 (pair x y) 0 2 2 0 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i rfl (by decide) rfl (by decide) r v
    have d := goal10 (pair x y) 0 2 2 0 2 input rfl (by decide) rfl (by decide) l u
      rfl (by decide) i rfl (by decide) rfl (by decide) r v
    refine ⟨l,u,i,r,v,apart,fun _ => ?_⟩
    change (0 : Int) < (↑[x.a,x.b].length : Int) at a
    change (0 : Int) < (↑[y.a,y.b].length : Int) at d
    exact ⟨Int.ofNat_lt.mp a,Int.ofNat_lt.mp d⟩

theorem inferred (copy : Bool) (x y : Row) : SiteFacts copy x y := by
  cases copy
  · exact baseFacts x y
  · exact copyFacts x y

end Makoto.S1.Loans.Nested.Fixture.Bridge
