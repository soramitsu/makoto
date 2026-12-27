import EchoDecimal

/-! Compare the decoded port predicate to the definition published
    with Echo. All integer bounds, indices, calls, types and binders
    are checked. Source spans may vary. -/
namespace Makoto.S1.Raw.Full.Goal.EchoPort
open Schema MakotoPkg.m_echo
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def size : Schema.Spec → Bool
  | ⟨.SeqLen ⟨.Local 0,.Seq (.Int .U8),_⟩,.MathInt,_⟩ => true
  | _ => false

private def digit : Schema.Spec → Bool
  | ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U8),_⟩
      ⟨.Bound 0,.MathInt,_⟩,.Int .U8,_⟩,.MathInt,_⟩ => true
  | _ => false

private def decimal : Schema.Spec → Bool
  | ⟨.Call 0 [⟨.Local 0,.Seq (.Int .U8),_⟩,n],.MathInt,_⟩ => size n
  | _ => false

private def limits (a b : Int) (test : Schema.Spec → Bool) : Schema.Spec → Schema.Spec → Bool
  | ⟨.Binary .Le ⟨.Int low,.MathInt,_⟩ x,.Bool,_⟩,
    ⟨.Binary .Le y ⟨.Int high,.MathInt,_⟩,.Bool,_⟩ =>
    low == toString a && high == toString b && test x && test y
  | _,_ => false

private def allDigits : Schema.Spec → Bool
  | ⟨.Forall [⟨0,"i",.MathInt,some (⟨.Int "0",.MathInt,_⟩,n)⟩]
      ⟨.Binary .And a b,.Bool,_⟩,.Bool,_⟩ => size n && limits 48 57 digit a b
  | _ => false

private def body : Schema.Spec → Bool
  | ⟨.Binary .And ⟨.Binary .And ⟨.Binary .And ⟨.Binary .And a b,.Bool,_⟩
      c,.Bool,_⟩ d,.Bool,_⟩ e,.Bool,_⟩ =>
    limits 1 5 size a b && allDigits c && limits 1 65535 decimal d e
  | _ => false

private def signature (g : SpecFn) : Bool :=
  match g.locals,g.requires,g.decreases with
  | [⟨.Source "s" 0,.Seq (.Int .U8),false,false,_⟩],[],[] =>
    g.name.modName == "echo" && g.name.name == "valid_port" &&
    g.isPublic && g.isSealed && !g.recursive && decide (g.ret = .Bool)
  | _,_,_ => false

def recognized (p : Schema.Program) : Bool :=
  (p.specFns[1]?).any fun g => g.params == [0] && signature g && body g.body

variable [m : Meaning] {p : Schema.Program} {xs : List Int} {v : View} {e : Schema.Spec}

private theorem sizeVal (root : v.cur 0 = .node .list (xs.map Image.int)) (ok : size e = true) :
    mean p v e = .int (Makoto.Seq.len xs) := by
  unfold size at ok
  split at ok <;> try contradiction
  simp [mean,root,Makoto.Seq.len]

private theorem digitVal {i : Int} (root : v.cur 0 = .node .list (xs.map Image.int))
    (ok : digit e = true) :
    mean p (v.bind 0 (.int i)) e = .int (Makoto.Seq.get xs i) := by
  unfold digit at ok
  split at ok <;> try contradiction
  simp [mean,View.bind,root,EchoDecimal.get]

private theorem limitsVal {a b value : Int} {test : Schema.Spec → Bool} {l h : Schema.Spec}
    (ok : limits a b test l h = true)
    (read : ∀ x, test x = true → mean p v x = .int value) :
    ((mean p v l).yes ↔ a ≤ value) ∧ ((mean p v h).yes ↔ value ≤ b) := by
  unfold limits at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl,rfl⟩,low⟩,high⟩ := ok
  simp [mean,meanBinary,judgedYes,compared,intOp,read _ low,read _ high,Int.toInt?_repr]

private theorem digitsVal (root : v.cur 0 = .node .list (xs.map Image.int))
    (ok : allDigits e = true) :
    (mean p v e).yes ↔ ∀ i : Int, 0 ≤ i ∧ i < Makoto.Seq.len xs →
      48 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ 57 := by
  unfold allDigits at ok
  split at ok <;> try contradiction
  obtain ⟨length,bounds⟩ := Bool.and_eq_true_iff.mp ok
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  simp only [mean,judgedYes,spread,sizeVal (p := p) root length,zero,
    Option.getD_some,Image.numInt,meanBinary]
  simp only [and_imp]
  apply forall_congr'
  intro i
  have fact := limitsVal (p := p) bounds fun _ => digitVal (i := i) root
  simp only [fact.1,fact.2]

private theorem decimalVal (root : v.cur 0 = .node .list (xs.map Image.int))
    (step : Meaning.value 0 [.node .list (xs.map Image.int),.int (Makoto.Seq.len xs)] =
      .int (sf_decimal xs (Makoto.Seq.len xs))) (ok : decimal e = true) :
    mean p v e = .int (sf_decimal xs (Makoto.Seq.len xs)) := by
  unfold decimal at ok
  split at ok <;> try contradiction
  have math : isBool p .MathInt = false := rfl
  simp only [mean,means,math,Bool.false_eq_true,if_false,root,sizeVal (p := p) root ok,step]

private theorem bodyVal (root : v.cur 0 = .node .list (xs.map Image.int))
    (step : Meaning.value 0 [.node .list (xs.map Image.int),.int (Makoto.Seq.len xs)] =
      .int (sf_decimal xs (Makoto.Seq.len xs))) (ok : body e = true) :
    (mean p v e).yes ↔ sf_valid_port xs := by
  unfold body at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨limits,digits⟩,bounds⟩ := ok
  have a := limitsVal (p := p) limits fun _ => sizeVal root
  have b := limitsVal (p := p) bounds fun _ => decimalVal root step
  simp only [mean,meanBinary,judgedYes,sf_valid_port,a.1,a.2,b.1,b.2,digitsVal (p := p) root digits]

/-- For every byte sequence, the interpreted predicate is equivalent
    to the released definition on that very sequence. -/
theorem truth (eqs : Follows p m) (prior : EchoDecimal.recognized p = true)
    (ok : recognized p = true) (xs : List Int)
    (bytes : ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len xs →
      0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ 255) :
    Meaning.truth 1 [.node .list (xs.map Image.int)] ↔ sf_valid_port xs := by
  simp only [recognized,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨g,slot,⟨params,_⟩,shape⟩ := ok
  rw [(eqs 1 g _ slot).2]
  exact bodyVal (by simp [View.given,params])
    (EchoDecimal.value eqs prior xs bytes (Makoto.Seq.len xs)) shape

#print axioms truth
end Makoto.S1.Raw.Full.Goal.EchoPort
