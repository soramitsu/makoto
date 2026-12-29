import DataErasedVarintFoldResult

/-! Recover the scan result, including the end-of-input and ten-byte
    rejection paths of read_varint. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
attribute [local instance] wire

def readOk (v : Nat → Term) := call 5 (v 0) (v 2) (v 1) (v 3)
def index (v : Nat → Term) := stopAt10 (v 0) (v 2) (v 1)
def found (v : Nat → Term) := stopAt10 (v 0) (v 4) (v 1)
def key (v : Nat → Term) := (v 4).eq (v 2)
def range (v : Nat → Term) := Scan.invariant (v 4) (v 5) (v 1)
def isEnd (v : Nat → Term) := Scan.test (v 8) ((v 7).eq (v 1))
def ten (v : Nat → Term) := Scan.test (v 10) ((v 9).eq (.int 10))
def len (v : Nat → Term) := (v 9).eq (Scan.sub (v 7) (v 4))
def guard (v : Nat → Term) :=
  ((v 5).lt (v 1)).and ((Scan.sub (v 5) (v 4)).lt (.int 10))
def base (v : Nat → Term) :=
  [key v,range v,(v 6).eq (v 5),(v 7).eq (v 6),Little.word (v 4),
    fits (v 0) (v 2) (v 1),Little.word (v 1)]
def valid (v : Nat → Term) :=
  [isEnd v,Scan.no (v 8),ten v,Scan.no (v 10),len v,
   (guard v).imp ((found v).eq (v 5))] ++ base v

structure Found (s : Bytes) (a i : Image) (e : Int) : Prop where
  stopped : stop s a e (a.num+10) = i
  start : 0 ≤ a.num
  lo : a.num ≤ i.num
  hi : i.num < e
  fits : e ≤ s.length
  limit : i.num-a.num < 10

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem readOkHolds : (readOk v).holds p ρ ↔
    Ok ((v 0).val p ρ).children ((v 2).val p ρ) ((v 1).val p ρ).num ((v 3).val p ρ) := judgedYes

theorem locate (facts : ∀ t ∈ valid v, t.holds p ρ)
    (typed : ∃ n, (v 7).val p ρ = .int n) (bound : ∃ n, (v 1).val p ρ = .int n) :
    Found ((v 0).val p ρ).children ((v 2).val p ρ) ((v 7).val p ρ) ((v 1).val p ρ).num := by
  obtain ⟨j,int⟩ := typed
  obtain ⟨e,top⟩ := bound
  simp only [valid,List.forall_mem_append] at facts
  obtain ⟨tests,pre⟩ := facts
  simp [isEnd,Scan.no,Scan.test,Term.no,ten,len,guard,Scan.sub,numeric,Term.imp,
    found,valStop] at tests
  obtain ⟨end',off,h,no,step,ok⟩ := tests
  have ne := Scan.reject.mp (end'.symm.trans off)
  have small := Scan.reject.mp (h.symm.trans no)
  simp [base,key,range,Scan.invariant,Scan.sub,numeric,Little.word,Little.unsigned,fits] at pre
  have bound : ((v 5).val p ρ).num < ((v 1).val p ρ).num := by grind only [Image.numInt]
  have next : ((v 5).val p ρ).num - ((v 4).val p ρ).num < 10 := by grind only [Image.numInt]
  have seen := ok bound next
  constructor <;> grind only

def controls (v : Nat → Term) : List Rule :=
  let at' := (v 7).inside (v 0)
  let eq := (atTerm (v 0) (v 7)).eq (Little.get (v 0) (v 7))
  let range := ((v 2).le (v 7)).and ((v 7).lt (.len (v 0)))
  [⟨⟨[key v,fits (v 0) (v 2) (v 1)],fits (v 0) (v 4) (v 1),[]⟩,by
    intro p ρ _ facts
    simp [key,fits] at facts
    simp [fits,facts.1,facts.2]⟩,
   ⟨⟨base v,Little.word (Scan.sub (v 7) (v 4)),[]⟩,by
     intro p ρ _ facts
     simp [base,Decode.range,Scan.invariant,Scan.sub,numeric] at facts
     simp [Little.word,Little.unsigned,Scan.sub,numeric]
     grind only⟩,
   ⟨⟨valid v,at',[v 7,v 1]⟩,by
     intro p ρ ints facts
     obtain ⟨_,a,b,c,d,_⟩ := locate facts (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     simp [at',Term.inside]; omega⟩,
   ⟨⟨valid v,eq,[v 7,v 1]⟩,by
     intro p ρ ints facts
     obtain ⟨_,a,b,c,d,_⟩ := locate facts (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     rw [Term.holdsEq,atTermVal,atIndex,atByte,if_pos (by omega)]⟩,
   ⟨⟨valid v,(v 7).lt (.len (v 0)),[v 7,v 1]⟩,by
     intro p ρ ints facts
     obtain ⟨_,_,_,c,d,_⟩ := locate facts (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     simp;omega⟩,
   ⟨⟨valid v,range,[v 7,v 1]⟩,by
     intro p ρ ints facts
     obtain ⟨_,_,b,c,d,_⟩ := locate facts (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     simp [range]; omega⟩]

#print axioms locate
#print axioms controls
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
