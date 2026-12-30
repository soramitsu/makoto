import DataErasedCurrencyEquations

/-! A recursive writer either fills position zero or takes the quotient
    through the call. The returned buffer has the quotient as its prefix
    and the remainder in the following cell. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Formatter
open Little (Bytes cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
attribute [local instance] money

def steps (n : Term) : List Rule :=
  let small := (n.lt (.int 10)).imp ((Formatter.width n).eq (.int 1))
  let big := (Term.bin .ge n (.int 10)).imp
    ((Formatter.width n).eq (plus (Formatter.width (divBy n 10)) 1))
  let pos := Term.bin .ge (Formatter.width (divBy n 10)) (.int 1)
  [⟨⟨[],small,[]⟩,by
     intro p ρ _ _
     dsimp +zetaDelta
     simp [width]
     intro low
     rw [Decimal.small low]⟩,
   ⟨⟨[],big,[]⟩,by
     intro p ρ _ _
     dsimp +zetaDelta
     simp [width,plus,divBy,numeric]
     intro hi
     rw [Decimal.step hi]⟩,
   ⟨⟨[],pos,[]⟩,by
     intro p ρ _ _
     dsimp +zetaDelta
     simp [width]
     exact Decimal.positive _⟩]

def recur (v : Nat → Term) : Rule :=
  let n := v 2
  let needed := [Formatter.writes (v 1) n (v 0),(v 3).eq (minus (v 1) 1),
    (v 8).eq (.set false (v 0) (v 4) (v 7)),(v 9).eq (.test false (.bin .ge n (.int 10))),
    (v 9).eq .yes,(v 10).eq (divBy n 10)]
  ⟨⟨needed,Formatter.writes (v 3) (v 10) (v 8),[]⟩,by
    intro p ρ _ h
    dsimp +zetaDelta at h ⊢
    simp [Formatter.writes,space,width,minus,divBy,Term.yes,numeric] at h ⊢
    obtain ⟨⟨room,size⟩,last,store,test,yes,sub⟩ := h
    rw [test,Interleaved.Table.Shapes.judgedYes] at yes
    rw [Decimal.step yes] at size
    rw [last,size,sub,store]
    have := Decimal.positive (((v 2).val p ρ).num/10)
    rw [size,Image.numInt] at room
    simp
    omega⟩

def context (v : Nat → Term) :=
  let endAt := v 1
  let n := v 2
  let last := v 3
  let again := (v 9).eq .yes
  let done := (v 9).eq .no
  [large n,Formatter.writes endAt n (v 0),last.eq (minus endAt 1),(v 4).eq last,
   (v 5).eq (modBy n 10),(v 6).eq (v 5),(v 7).eq (ascii (v 6)),
   (v 8).eq (.set false (v 0) (v 4) (v 7)),(v 9).eq (.test false (.bin .ge n (.int 10))),
   Term.bin .or again done,again.imp ((v 10).eq (divBy n 10)),
   again.imp (sameSize (v 11) (v 8)),
   again.imp ((digitsIn (v 11) last).and ((Formatter.decimal (v 11) last).eq (v 10))),
   again.imp ((v 12).eq (v 11)),
   again.imp ((Formatter.read (v 12) last).eq (ascii (modBy n 10))),
   again.imp ((v 13).eq (v 12)),done.imp ((v 13).eq (v 8))]

structure Written (xs : Bytes) (k n : Int) : Prop where
  lo : 0 ≤ k
  hi : k < xs.length
  before : Digits xs 0 k
  quotient : decode xs 0 k = n/10
  last : cell xs k = .int (48+n%10)

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem hasDigits {s k : Term} : (digitsIn s k).holds p ρ ↔
    Digits (s.val p ρ).children 0 (k.val p ρ).num := judgedYes

theorem valueOf {s k : Term} : (Formatter.decimal s k).val p ρ =
    .int (decode (s.val p ρ).children 0 (k.val p ρ).num) := rfl

theorem produced (facts : ∀ t ∈ context v, t.holds p ρ) :
    Written ((v 13).val p ρ).children ((v 3).val p ρ).num ((v 2).val p ρ).num := by
  simp [context,Formatter.writes,space,large,unsigned,minus,ascii,modBy,divBy,width,hasDigits,valueOf,
    sameSize,pointer,numeric,Term.yes,Term.no] at facts
  obtain ⟨⟨nn,_⟩,⟨⟨pos,room⟩,size⟩,last,j,r,q,byte,store,test,cases',sub,len,
    value,copy,readAt,run,stop⟩ := facts
  have atEnd : ((v 3).val p ρ).num = ((v 1).val p ρ).num-1 := by rw [last,Image.numInt]
  rcases cases' with yes | no
  · obtain ⟨digits,dec⟩ := value yes
    rw [run yes,copy yes]
    have bound := len yes
    rw [store] at bound
    simp only [Image.childrenNode,Subrange.unchanged] at bound
    refine ⟨by omega,by omega,digits,?_,?_⟩
    · rw [sub yes] at dec
      exact congrArg Image.num dec
    · have atByte := readAt yes
      rwa [copy yes] at atByte
  · have short := no
    rw [test,Interleaved.Table.Shapes.judgedNo] at short
    have small : ((v 2).val p ρ).num < 10 := Int.lt_of_not_ge short
    rw [Decimal.small small] at size
    have zero : ((v 3).val p ρ).num = 0 := by rw [last,size];rfl
    rw [stop no,store,j,zero,Image.childrenNode]
    have fit : 0 < ((v 0).val p ρ).children.length := by omega
    refine ⟨by omega,by rw [Subrange.unchanged]; omega,.inl (by omega),?_,?_⟩
    · rw [decode,if_pos (by omega)]
      omega
    · rw [Little.atIndex (by omega) (by omega),byte,q,r,Image.numInt]

#print axioms steps
#print axioms recur
#print axioms produced
end Makoto.S1.Raw.Full.Goal.Erased.Currency
