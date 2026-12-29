import DataCountdown
import MakotoPkg.Defs

/-! Relate the decoded Echo decimal recurrence to the released definition.
    The byte premise is the one in the definition's outer guard. Indices
    outside the positive prefix range return zero. -/
namespace Makoto.S1.Raw.Full.Goal.EchoDecimal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def predecessor : Spec → Bool
  | ⟨.Binary .Sub ⟨.Local 1,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩ => true
  | _ => false

def scaled : Spec → Bool
  | ⟨.Binary .Mul
      ⟨.Call 0 [⟨.Local 0,.Seq (.Int .U8),_⟩,k],.MathInt,_⟩
      ⟨.Int "10",.MathInt,_⟩,.MathInt,_⟩ => predecessor k
  | _ => false

def digit : Spec → Bool
  | ⟨.Binary .Sub
      ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U8),_⟩ k,.Int .U8,_⟩,.MathInt,_⟩
      ⟨.Int "48",.MathInt,_⟩,.MathInt,_⟩ => predecessor k
  | _ => false

def boundedStep : Spec → Bool
  | ⟨.If
      ⟨.Binary .Gt ⟨.Local 1,.MathInt,_⟩
        ⟨.SeqLen ⟨.Local 0,.Seq (.Int .U8),_⟩,.MathInt,_⟩,.Bool,_⟩
      ⟨.Int "0",.MathInt,_⟩
      ⟨.Binary .Add a b,.MathInt,_⟩,.MathInt,_⟩ => scaled a && digit b
  | _ => false

def body : Spec → Bool
  | ⟨.If ⟨.Binary .Le ⟨.Local 1,.MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩
      ⟨.Int "0",.MathInt,_⟩ step,.MathInt,_⟩ => boundedStep step
  | _ => false

def signature (g : SpecFn) : Bool :=
  match g.locals,g.decreases with
  | [⟨_,.Seq (.Int .U8),false,false,_⟩,⟨_,.MathInt,false,false,_⟩],[⟨.Local 1,.MathInt,_⟩] =>
    g.name.modName == "echo" && g.name.name == "decimal" &&
    g.requires.isEmpty && g.recursive && decide (g.params = [0,1] ∧ g.ret = .MathInt)
  | _,_ => false

def recognized (p : Program) : Bool :=
  p.specFns[0]?.any fun g => signature g && body g.body

variable {p : Program} {g : SpecFn} {xs : List Int} {i : Int} {e : Spec} {w : View}

theorem recognizedBody (ok : recognized p = true) :
    ∃ g, p.specFns[0]? = some g ∧ g.params = [0,1] ∧ body g.body = true := by
  obtain ⟨g,slot,yes⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨shape,step⟩ := Bool.and_eq_true_iff.mp yes
  unfold signature at shape
  split at shape <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at shape
  exact ⟨g,slot,shape.2.1,step⟩

theorem get (p : Program) (xs : List Int) (i : Int) :
    nth (Goal.default p (.Int .U8)) (xs.map Image.int) i = .int (Makoto.Seq.get xs i) := by
  simp only [nth,Makoto.Seq.get,List.getD,List.getElem?_map]
  split
  · cases xs[i.toNat]? <;> rfl
  · rfl

private theorem read0 : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem read1 : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem read10 : "10".toInt? = some 10 := Int.toInt?_repr 10
private theorem read48 : "48".toInt? = some 48 := Int.toInt?_repr 48

variable [m : Meaning]

private theorem previous (ok : predecessor e = true) (index : w.cur 1 = .int i) :
    mean p w e = .int (i-1) := by
  unfold predecessor at ok
  split at ok <;> try contradiction
  simp [mean,meanBinary,index,intOp,numeric,read1]

private theorem product (ok : scaled e = true) (bytes : w.cur 0 = .node .list (xs.map Image.int))
    (index : w.cur 1 = .int i) :
    mean p w e = .int ((Meaning.value 0 [.node .list (xs.map Image.int),.int (i-1)]).num * 10) := by
  unfold scaled at ok
  split at ok <;> try contradiction
  have prev := previous (p := p) ok index
  simp [mean,means,meanBinary,intOp,numeric,isBool,Static.strip,bytes,prev,read10]

private theorem offset (ok : digit e = true) (bytes : w.cur 0 = .node .list (xs.map Image.int))
    (index : w.cur 1 = .int i) :
    mean p w e = .int (Makoto.Seq.get xs (i-1) - 48) := by
  unfold digit at ok
  split at ok <;> try contradiction
  have prev := previous (p := p) ok index
  simp [mean,meanBinary,intOp,numeric,bytes,prev,get,read48]

private theorem bounded (ok : boundedStep e = true) (bytes : w.cur 0 = .node .list (xs.map Image.int))
    (index : w.cur 1 = .int i) :
    mean p w e =
      if i > Makoto.Seq.len xs then .int 0 else
        .int ((Meaning.value 0 [.node .list (xs.map Image.int),.int (i-1)]).num * 10 +
          (Makoto.Seq.get xs (i-1) - 48)) := by
  unfold boundedStep at ok
  split at ok <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  have mul := product (p := p) left bytes index
  have add := offset (p := p) right bytes index
  simp [mean,meanBinary,judgedYes,intOp,compared,numeric,index,bytes,read0,mul,add,Makoto.Seq.len]
  by_cases bound : (xs.length : Int) < i <;> simp [either,bound]

theorem recurrence (eqs : Follows p m) (ok : recognized p = true) (xs : List Int) (i : Int) :
    Meaning.value 0 [.node .list (xs.map Image.int),.int i] =
      if i ≤ 0 then .int 0 else if i > Makoto.Seq.len xs then .int 0 else
        .int ((Meaning.value 0 [.node .list (xs.map Image.int),.int (i-1)]).num * 10 +
          (Makoto.Seq.get xs (i-1) - 48)) := by
  obtain ⟨g,slot,params,shape⟩ := recognizedBody ok
  rw [(eqs 0 g _ slot).1]
  let w := View.given g [.node .list (xs.map Image.int),.int i]
  have bytes : w.cur 0 = .node .list (xs.map Image.int) := by simp [w,View.given,params]
  have index : w.cur 1 = .int i := by simp [w,View.given,params]; rfl
  change mean p w g.body = _
  unfold body at shape
  split at shape <;> try contradiction
  rename_i step _ eq
  rw [eq]
  have next := bounded (p := p) shape bytes index
  simp [mean,meanBinary,judgedYes,intOp,compared,index,next,read0]
  by_cases lo : i ≤ 0 <;> simp [either,lo]

/-- On the emitted byte domain the two recurrences agree at every
    integer index, including both out-of-range branches. -/
theorem value (eqs : Follows p m) (ok : recognized p = true) (xs : List Int)
    (bytes : ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len xs →
      0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ 255) (i : Int) :
    Meaning.value 0 [.node .list (xs.map Image.int),.int i] =
      .int (MakotoPkg.m_echo.sf_decimal xs i) := by
  rw [recurrence eqs ok,MakotoPkg.m_echo.sf_decimal,dif_pos bytes]
  by_cases lo : i ≤ 0
  · rw [if_pos lo,dif_pos lo]
  rw [if_neg lo,dif_neg lo]
  by_cases hi : i > Makoto.Seq.len xs
  · rw [if_pos hi,dif_pos hi]
  rw [if_neg hi,dif_neg hi,value eqs ok xs bytes (i-1),Image.numInt]
termination_by i.toNat
decreasing_by omega

end Makoto.S1.Raw.Full.Goal.EchoDecimal
