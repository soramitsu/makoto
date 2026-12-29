import HostWrite
import DataGoalSound

/-! Read the released credential contract at its parameter and result
    types. Its length expression denotes the exclusive local on return.
    A typed final store makes that logical length the physical length. -/
namespace Makoto.S1.HostLive.StaticFlow.Credential
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def clause : Spec → Bool
  | ⟨.Binary .Or
      ⟨.Binary .Eq ⟨.Result,.Int .I64,_⟩ ⟨.Int neg,.Int .I64,_⟩,.Bool,_⟩
      ⟨.Binary .And
        ⟨.Binary .Le ⟨.Int zero,.MathInt,_⟩
          ⟨.Lift ⟨.Result,.Int .I64,_⟩,.MathInt,_⟩,.Bool,_⟩
        ⟨.Binary .Le ⟨.Lift ⟨.Result,.Int .I64,_⟩,.MathInt,_⟩
          ⟨.SeqLen ⟨.View ⟨.Local 1,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩,
          .Bool,_⟩,.Bool,_⟩,.Bool,_⟩ =>
      decide (neg = "-22" ∧ zero = "0" ∧ neg.toInt? = some (-22) ∧ zero.toInt? = some 0)
  | _ => false

private def signature : List Param → Bool
  | [⟨0,.Ref⟩,⟨1,.RefMut⟩] => true
  | _ => false

theorem paramsOf {qs : List Param} (ok : signature qs = true) :
    qs = [⟨0,.Ref⟩,⟨1,.RefMut⟩] := by
  unfold signature at ok
  split at ok <;> first | rfl | contradiction

def declared (f : Func) : Bool := decide (
  f.name.modName = "main" ∧ f.name.name = "credential" ∧ f.intrinsic.isNone = true ∧
  f.effects = [.Env] ∧ signature f.params = true ∧ f.ret = .Int .I64 ∧
  (f.locals[0]?).map LocalDecl.ty = some (.Slice (.Int .U8)) ∧
  (f.locals[1]?).map LocalDecl.ty = some (.Slice (.Int .U8)) ∧
  f.requires.isEmpty = true ∧
  f.ensures.map (fun c => (c.origin,clause c.prop)) = [(.SpecFile,true)])

variable {p : Schema.Program} {f : Func} {i : Nat} {key out : Host.Bytes}
  {args : List Full.Value} {v : Full.Value} {t : Store}

theorem ret (ok : declared f = true) : f.ret = .Int .I64 := by
  unfold declared at ok
  exact (decide_eq_true_eq.mp ok).2.2.2.2.2.1

private theorem types (ok : declared f = true) :
    f.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩] ∧
    (f.locals[0]?).map LocalDecl.ty = some (.Slice (.Int .U8)) ∧
    (f.locals[1]?).map LocalDecl.ty = some (.Slice (.Int .U8)) := by
  unfold declared at ok
  obtain ⟨_,_,_,_,params,_,a,b,_⟩ := decide_eq_true_eq.mp ok
  exact ⟨paramsOf params,a,b⟩

theorem admissible [Meaning] (atSlot : p.fns[i]? = some f) (ok : declared f = true)
    (kb : key.length < 2^64) (ob : out.length < 2^64) :
    Static.Admissible p f [encode key,encode out] ∧
    Goal.Requires p f [encode key,encode out] := by
  unfold declared at ok
  obtain ⟨_,_,_,effects,params,_,a,b,req,_⟩ := decide_eq_true_eq.mp ok
  have isWide : wide p = true := by
    have tagged : p.fns.any newFunc = true :=
      List.any_eq_true.mpr ⟨f,List.mem_of_getElem? atSlot,by simp [newFunc,effects]⟩
    simp [wide,tagged]
  have localType : ∀ (j : Nat) v d,
      [encode key,encode out][j]? = some v → f.locals[j]? = some d →
      d.ty = .Slice (.Int .U8) := by
    intro j v d at' decl
    match j with
    | 0 => simpa [decl] using a
    | 1 => simpa [decl] using b
    | _+2 => simp at at'
  constructor
  · constructor
    · rw [paramsOf params]; rfl
    · intro j v d at' decl
      rw [localType _ _ _ at' decl]
      apply Static.hasFits rfl
      match j with
      | 0 => simp at at'; subst v; exact encodeSlice _ _ kb
      | 1 => simp at at'; subst v; exact encodeSlice _ _ ob
      | _+2 => simp at at'
    · simp [encodeLive]
    · simp [encodeOwners]
  · constructor
    · intro j v d ty at' decl eq
      rw [localType _ _ _ at' decl] at eq
      cases eq
      match j with
      | 0 | 1 =>
        simp at at'
        subst v
        simp [encode,Value.children,most,isWide]
        omega
      | _+2 => simp at at'
    · simp at req
      simp [req]

variable [Meaning]

private theorem interpreted {e : Spec} {v : Goal.View} {z : Int}
    (test : clause e = true) (res : v.result = .int z)
    (post : (mean p v e).yes) :
    z = -22 ∨ 0 ≤ z ∧ z ≤ (v.cur 1).children.length := by
  unfold clause at test
  split at test
  · obtain ⟨_,_,error,zero⟩ := decide_eq_true_eq.mp test
    simpa [mean,meanBinary,judgedYes,compared,intOp,isBool,Static.strip,
      Image.num,Image.int,res,error,zero] using post
  · contradiction

theorem logical (ok : declared f = true) (has : Static.Has p false f.ret v)
    (post : Goal.Promises p f args t v) :
    ∃ z, v = number z .I64 ∧
      (z = -22 ∨ 0 ≤ z ∧ z ≤ (image (slot t 1)).children.length) := by
  rw [ret ok] at has
  have params := (types ok).1
  unfold declared at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,spec⟩ := decide_eq_true_eq.mp ok
  obtain ⟨c,mem,found⟩ := List.mem_map.mp
    (spec.symm ▸ List.mem_singleton_self (ClauseOrigin.SpecFile,true) :
      (.SpecFile,true) ∈ f.ensures.map (fun c => (c.origin,clause c.prop)))
  have checked : clause c.prop = true := congrArg Prod.snd found
  have atReturn := post c mem
  cases has with
  | gap h => contradiction
  | @number _ z _ =>
    refine ⟨z,rfl,?_⟩
    have fact := interpreted (z := z) checked (by simp [image,label,Image.int]) atReturn
    simpa [finals,exclusive,params] using fact

theorem result (ok : declared f = true) (has : Static.Has p false f.ret v)
    (post : Goal.Promises p f args t v) (shape : Full.typed p f t = true) :
    ∃ z, v = number z .I64 ∧
      (z = -22 ∨ 0 ≤ z ∧ z ≤ (slot t 1).children.length) := by
  obtain ⟨d,loc,ty⟩ := Option.map_eq_some_iff.mp (types ok).2.2
  simp only [Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape
  have here : 1 < t.locals.length := by
    rw [shape.1]
    exact (List.getElem?_eq_some_iff.mp loc).choose
  have at' := List.getElem?_eq_getElem here
  have raw : Static.Has p true (.Slice (.Int .U8)) (slot t 1) := by
    rw [← ty]
    simpa [slot,at'] using Static.fitsHas (shape.2 1 _ _ at' loc)
  have len : ∀ x : Full.Value, Static.Has p true (.Slice (.Int .U8)) x →
      (image x).children.length = x.children.length := by
    intro x type
    cases type <;> simp [image,Image.children,Value.children]
  rw [← len _ raw]
  exact logical ok has post

#print axioms admissible
#print axioms logical
#print axioms result
end Makoto.S1.HostLive.StaticFlow.Credential
