import EchoModel
import EchoValues
import DataGoalRun

/-! Read the complete parse_port result clause and interpret it on the
    runtime slice and Option value. The result predicate is the one used
    for the direct proofs about literals. -/
namespace Makoto.S1.Raw.Full.Goal.EchoParse
open Schema
open MakotoPkg.m_echo
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Bytes (xs : List Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len xs →
    0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ 255

def input (xs : List Int) : Value := .node .array (xs.map fun x => number x .U8)

def output : Option Int → Value
  | none => .node .none []
  | some n => .node .some [number n .U16]

def digits : Spec → Bool
  | ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩ => true
  | _ => false

def valid : Spec → Bool
  | ⟨.Call 1 [s],.Bool,_⟩ => digits s
  | _ => false

def decimal : Spec → Bool
  | ⟨.Call 0 [s,⟨.SeqLen u,.MathInt,_⟩],.MathInt,_⟩ => digits s && digits u
  | _ => false

def success : Spec → Bool
  | ⟨.Binary .And ok ⟨.Binary .Eq
      ⟨.Lift ⟨.Bound 0,.Int .U16,_⟩,.MathInt,_⟩ n,.Bool,_⟩,.Bool,_⟩ =>
    valid ok && decimal n
  | _ => false

def clause : Spec → Bool
  | ⟨.Match ⟨.Result,.Option (.Int .U16),_⟩
      [⟨.Some (some ⟨0,_,.Int .U16,none⟩),yes⟩,⟨.None,⟨.Not no,.Bool,_⟩⟩],.Bool,_⟩ =>
    success yes && valid no
  | _ => false

/-- Check the public declaration and contract. This predicate places
    no constraints on the statements inside the function's body. -/
def recognized (f : Func) : Bool :=
  match f.params,f.locals,f.ensures with
  | [⟨0,.Ref⟩],⟨_,.Slice (.Int .U8),false,false,_⟩::_,[⟨e,.SpecFile,_⟩] =>
    f.name.modName == "echo" && f.name.name == "parse_port" && f.isPublic && !f.test &&
      f.body.isSome && f.intrinsic.isNone && f.requires.isEmpty && f.effects.isEmpty &&
      f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty && !f.mayDiverge &&
      decide (f.ret = .Option (.Int .U16)) && clause e
  | _,_,_ => false

variable {p : Program} {f : Func} {xs : List Int} {e : Spec} {w : View} {n : Int}

theorem signature (ok : recognized f = true) :
    f.params = [⟨0,.Ref⟩] ∧ f.ret = .Option (.Int .U16) ∧
    (∃ d rest, f.locals = d :: rest ∧ d.ty = .Slice (.Int .U8)) ∧
    ∃ e sp, f.ensures = [⟨e,.SpecFile,sp⟩] ∧ clause e = true := by
  unfold recognized at ok
  split at ok <;> try contradiction
  rename_i origin span rest body specSpan params locals ensures
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨params,ok.1.2,⟨_,rest,locals,rfl⟩,body,specSpan,ensures,ok.2⟩

theorem imageInput (xs : List Int) : image (input xs) = .node .list (xs.map Image.int) := by
  simp [input,image,label,number,List.map_map,Function.comp_def]

theorem typedOutput {v : Value} (ok : recognized f = true) (typed : Static.Has p false f.ret v) :
    ∃ o, v = output o ∧ ∀ n, o = some n → Data.inRange .U16 n = true := by
  rw [(signature ok).2.1] at typed
  cases typed with
  | gap bad => contradiction
  | none => exact ⟨none,rfl,by simp⟩
  | some val =>
    cases val with
    | gap bad => contradiction
    | @number _ n bound => exact ⟨some n,rfl,by simpa using bound⟩

variable [m : Meaning]

private theorem sequence (ok : digits e = true) : mean p w e = w.cur 0 := by
  unfold digits at ok
  split at ok <;> try contradiction
  simp [mean]

private theorem validPort (exactModel : EchoModel.Exact m) (bytes : Bytes xs)
    (root : w.cur 0 = .node .list (xs.map Image.int)) (ok : valid e = true) :
    (mean p w e).yes ↔ sf_valid_port xs := by
  unfold valid at ok
  split at ok <;> try contradiction
  simp [mean,means,isBool,Static.strip,sequence ok,root,judgedYes,(exactModel xs bytes).2]

private theorem decimalValue (exactModel : EchoModel.Exact m) (bytes : Bytes xs)
    (root : w.cur 0 = .node .list (xs.map Image.int)) (ok : decimal e = true) :
    mean p w e = .int (sf_decimal xs (Makoto.Seq.len xs)) := by
  unfold decimal at ok
  split at ok <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  simp [mean,means,isBool,Static.strip,sequence left,sequence right,root,(exactModel xs bytes).1,Makoto.Seq.len]

private theorem successValue (exactModel : EchoModel.Exact m) (bytes : Bytes xs)
    (root : w.cur 0 = .node .list (xs.map Image.int)) (id : w.bound 0 = .int n)
    (ok : success e = true) :
    (mean p w e).yes ↔ sf_valid_port xs ∧ n = sf_decimal xs (Makoto.Seq.len xs) := by
  unfold success at ok
  split at ok <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  have good := validPort (p := p) exactModel bytes root left
  have computed := decimalValue (p := p) exactModel bytes root right
  simp [mean,meanBinary,judgedYes,good,computed,id,Image.int,isBool,Static.strip]

theorem clause_iff (exactModel : EchoModel.Exact m) (ok : clause e = true) (bytes : Bytes xs)
    (root : w.cur 0 = .node .list (xs.map Image.int)) {o : Option Int}
    (result : w.result = image (output o)) :
    (mean p w e).yes ↔ Makoto.S1.WindowsValues.returned xs o := by
  unfold clause at ok
  split at ok <;> try contradiction
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
  cases o with
  | none =>
    have good := validPort (p := p) exactModel bytes root no
    simp [mean,meanArms,final,Matches,either,result,output,image,label,tagged,View.names,
      variantOf,View.parts,judgedYes,good,Makoto.S1.WindowsValues.returned]
  | some n =>
    have payload := successValue (p := p) (w := w.bind 0 (.int n)) (n := n) exactModel bytes root
      (by simp [View.bind]) yes
    simp [mean,meanArms,final,Matches,either,result,output,number,image,label,tagged,
      View.names,variantOf,View.parts,inside,chosen,payload,Makoto.S1.WindowsValues.returned]

theorem promises_iff (exactModel : EchoModel.Exact m) (ok : recognized f = true)
    (bytes : Bytes xs) (t : Store) (o : Option Int) :
    Promises p f [input xs] t (output o) ↔ Makoto.S1.WindowsValues.returned xs o := by
  obtain ⟨params,_,_,e,sp,post,test⟩ := signature ok
  unfold Promises Post
  rw [post]
  simp only [List.mem_singleton,forall_eq]
  refine clause_iff exactModel test bytes ?_ rfl
  simp [finals,exclusive,params,inputs,imageInput]

theorem returned (exactModel : EchoModel.Exact m) (ok : recognized f = true)
    (bytes : Bytes xs) {t : Store} {v : Value} (typed : Static.Has p false f.ret v)
    (post : Promises p f [input xs] t v) :
    ∃ o, v = output o ∧ Makoto.S1.WindowsValues.returned xs o ∧
      ∀ n, o = some n → Data.inRange .U16 n = true := by
  obtain ⟨o,rfl,range⟩ := typedOutput ok typed
  exact ⟨o,rfl,(promises_iff exactModel ok bytes t o).mp post,range⟩

end Makoto.S1.Raw.Full.Goal.EchoParse
