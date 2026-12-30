import HostTypedMeaningAgreement
import DataGoalRun

/-! Extract the byte domain, actual index and postcondition of the
    public Workspace function. No assumption about an interpretation
    satisfying the guarded and unguarded equations simultaneously. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

private def before : Spec → Bool
  | ⟨.Binary .And
      ⟨.Binary .Lt
        ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩
        ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩,.Bool,_⟩
      ⟨.Binary .Lt ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩
        ⟨.Int "8",.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private def after : Spec → Bool
  | ⟨.Binary .Eq ⟨.Result,.Int .U8,_⟩
      ⟨.Call 1 [
        ⟨.View ⟨.Old ⟨.Local 0,.Slice (.Int .U8),_⟩,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,
        ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩],.Int .U8,_⟩,.Bool,_⟩ => true
  | _ => false

def visit (f : Func) : Bool :=
  match f.locals,f.params with
  | ⟨_,.Slice (.Int .U8),_,_,_⟩ :: ⟨_,.Int .Usize,_,_,_⟩ :: _,[⟨0,.RefMut⟩,⟨1,.Value⟩] =>
    f.isPublic && f.name.modName == "main" && f.name.name == "visit" &&
    f.requires.any (fun c => before c.prop) && f.ensures.any (fun c => after c.prop)
  | _,_ => false

variable {p : Program} {f : Func} {args : List Value} {s : Value}

theorem byteInput (valid : Static.Has p false (.Slice (.Int .U8)) s) :
    ∃ xs, image s = row xs ∧ BytesOK xs := by
  cases valid with
  | gap bad => contradiction
  | @slice _ values _ all =>
    have item : ∀ a ∈ values, image a = .int (image a).num ∧
        0 ≤ (image a).num ∧ (image a).num ≤ 255 := by
      intro a mem
      cases all a mem with
      | gap bad => contradiction
      | @number _ n ok =>
        have r : 0 ≤ n ∧ n < 256 := of_decide_eq_true ok
        simp [image,label,Image.num]
        omega
    refine ⟨values.map (fun a => (image a).num),?_,?_⟩
    · simp only [image,label,Option.getD_some,row]
      rw [List.map_map]
      exact congrArg (Image.node .list) (List.map_congr_left fun a m => (item a m).1)
    intro i lo hi
    simp only [Makoto.Seq.len,List.length_map] at hi
    have idx : i.toNat < values.length := by omega
    simpa only [Makoto.Seq.get,if_pos lo,List.getD,List.getElem?_map,List.getElem?_eq_getElem idx,
      Option.map_some,Option.getD_some] using (item _ (List.getElem_mem idx)).2

theorem typedInputs (ok : visit f = true) (good : Static.Admissible p f args) :
    ∃ xs i, inputs args 0 = row xs ∧ inputs args 1 = .int i ∧ BytesOK xs ∧ 0 ≤ i := by
  unfold visit at ok
  split at ok <;> try contradiction
  rename_i locals params
  have count : args.length = 2 := by rw [good.count,params]; rfl
  have a0 := List.getElem?_eq_getElem (show 0 < args.length by omega)
  have a1 := List.getElem?_eq_getElem (show 1 < args.length by omega)
  have a : Static.Has p false (.Slice (.Int .U8)) args[0] :=
    Static.fitsHas (good.typed 0 _ _ a0 (by rw [locals]; rfl))
  have b : Static.Has p false (.Int .Usize) args[1] :=
    Static.fitsHas (good.typed 1 _ _ a1 (by rw [locals]; rfl))
  obtain ⟨xs,read,bytes⟩ := byteInput a
  have index : ∃ i, image args[1] = .int i ∧ 0 ≤ i := by
    generalize args[1] = v at b ⊢
    cases b with
    | gap bad => contradiction
    | @number _ n ok =>
      have r : 0 ≤ n ∧ n < 2^64 := of_decide_eq_true ok
      exact ⟨n,by simp [image,label,Image.int],r.1⟩
  obtain ⟨i,e,lo⟩ := index
  exact ⟨xs,i,by simp [inputs,a0,read],by simp [inputs,a1,e],bytes,lo⟩

variable [m : Meaning]

theorem visitDomain (ok : visit f = true) (good : Static.Admissible p f args)
    (req : Requires p f args) :
    ∃ xs i, inputs args 0 = row xs ∧ inputs args 1 = .int i ∧ Inside xs i := by
  obtain ⟨xs,i,buffer,index,bytes,lo⟩ := typedInputs ok good
  unfold visit at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨c,mem,known⟩ := ok.1.2
  have h := req.2 c mem
  generalize c.prop = e at known h
  unfold before at known
  split at known <;> try contradiction
  have eight : "8".toInt? = some 8 := Int.toInt?_repr 8
  simp [mean,meanBinary,intOp,compared,judgedYes,eight,buffer,index,row] at h
  exact ⟨xs,i,buffer,index,bytes,⟨lo,h.1⟩,h.2⟩

theorem visitPost (ok : visit f = true) {t : Store} {v : Value}
    (out : Post p f (inputs args) t v) :
    image v = Meaning.value 1 [inputs args 0,inputs args 1] := by
  unfold visit at ok
  split at ok <;> try contradiction
  rename_i _ params
  simp only [Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨c,mem,known⟩ := ok.2
  have h := out c mem
  generalize c.prop = e at known h
  unfold after at known
  split at known <;> try contradiction
  have byte : isBool p (.Int .U8) = false := rfl
  simpa [mean,means,meanBinary,byte,judgedYes,finals,exclusive,params] using h

theorem visitResult (defs : workspace p = true) (law : Follows p m) (ok : visit f = true)
    (good : Static.Admissible p f args) (req : Requires p f args) :
    ∃ xs i, inputs args 0 = row xs ∧ inputs args 1 = .int i ∧ Inside xs i ∧ xs ≠ [] ∧
      ∀ t v, Post p f (inputs args) t v → image v = .int (guardedTotal xs i) := by
  obtain ⟨xs,i,buffer,index,inside⟩ := visitDomain ok good req
  refine ⟨xs,i,buffer,index,inside,?_,?_⟩
  · intro empty
    subst xs
    obtain ⟨_,⟨lo,hi⟩,_⟩ := inside
    simp [Makoto.Seq.len] at hi
    omega
  intro t v result
  rw [visitPost ok result,buffer,index,totalValue defs law xs i inside]

#print axioms visitDomain
#print axioms visitPost
#print axioms visitResult
#print axioms byteInput
#print axioms typedInputs
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
