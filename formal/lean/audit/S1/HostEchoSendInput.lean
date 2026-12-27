import EchoParseRun
import HostSendLoop

/-! The released sender accepts the worker's 4096-byte buffer, a prefix
    length and a zeroed SendProgress record passed by exclusive reference. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoSend
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def fresh : Full.Value :=
  .node (.record 0) [number 0 .Usize,number 0 .Usize,number 0 .I64]

def args (conn : Int) (xs : List Int) (k : Nat) :=
  [number conn .I64,EchoParse.input xs,number k .Usize,fresh]

def progress (p : Schema.Program) : Bool :=
  match (p.types[0]? : Option TypeDef) with
  | some (.Struct ⟨_,[⟨_,.Int .Usize⟩,⟨_,.Int .Usize⟩,⟨_,.Int .I64⟩],_,_,_,_⟩) => true
  | _ => false

def signature (f : Func) : Bool :=
  match f.params,f.locals,f.ret with
  | [⟨0,.Value⟩,⟨1,.Ref⟩,⟨2,.Value⟩,⟨3,.RefMut⟩],
    ⟨_,.Int .I64,false,false,_⟩::⟨_,.Slice (.Int .U8),false,false,_⟩::
    ⟨_,.Int .Usize,false,false,_⟩::⟨_,.Struct 0,false,false,_⟩::_,.Int .Usize => true
  | _,_,_ => false

def precondition (f : Func) : Bool :=
  match f.requires with
  | [⟨⟨.Binary .Le ⟨.Lift ⟨.Local 2,.Int .Usize,_⟩,.MathInt,_⟩
       ⟨.SeqLen ⟨.View ⟨.Local 1,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩,.Bool,_⟩,
       .SpecFile,_⟩,
     ⟨⟨.Binary .And ⟨.Binary .And
       ⟨.Binary .Eq ⟨.Field ⟨.Local 3,.Struct 0,_⟩ 0,.Int .Usize,_⟩
         ⟨.Int "0",.Int .Usize,_⟩,.Bool,_⟩
       ⟨.Binary .Eq ⟨.Field ⟨.Local 3,.Struct 0,_⟩ 1,.Int .Usize,_⟩
         ⟨.Int "0",.Int .Usize,_⟩,.Bool,_⟩,.Bool,_⟩
       ⟨.Binary .Eq ⟨.Field ⟨.Local 3,.Struct 0,_⟩ 2,.Int .I64,_⟩
         ⟨.Int "0",.Int .I64,_⟩,.Bool,_⟩,.Bool,_⟩,.SpecFile,_⟩] => true
  | _ => false

def bound (f : Func) : Bool :=
  match f.ensures with
  | ⟨⟨.Binary .And
      ⟨.Binary .Le ⟨.Lift ⟨.Result,.Int .Usize,_⟩,.MathInt,_⟩
        ⟨.Lift ⟨.Local 2,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩
      ⟨.Binary .Eq ⟨.Field ⟨.Local 3,.Struct 0,_⟩ 1,.Int .Usize,_⟩
        ⟨.Result,.Int .Usize,_⟩,.Bool,_⟩,.Bool,_⟩,.SpecFile,_⟩::_ => true
  | _ => false

def check (p : Schema.Program) (f : Func) : Bool :=
  progress p && signature f && precondition f && bound f

variable {p : Schema.Program} {f : Func} {conn : Int} {xs : List Int} {k : Nat}

theorem fitsFresh (ok : progress p = true) : fits p false 64 (.Struct 0) fresh = true := by
  unfold progress at ok
  split at ok <;> try contradiction
  rename_i decl
  rw [fresh,fits,decl]
  rfl

theorem ready [Meaning] (ok : check p f = true)
    (signed : Data.inRange .I64 conn = true) (bytes : EchoParse.Bytes xs)
    (size : xs.length = 4096) (len : k ≤ 4096) :
    Static.Admissible p f (args conn xs k) ∧ Requires p f (args conn xs k) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨layout,sig⟩,pre⟩,_⟩ := ok
  unfold signature at sig
  split at sig <;> try contradiction
  rename_i params locals ret
  refine ⟨⟨by simp [params,args],?_,?_,?_⟩,?_,?_⟩
  · intro i v d arg decl
    match i with
    | 0 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      simp [number,fits,signed]
    | 1 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      change fits p false (63+1) (.Slice (.Int .U8)) (.node .array _) = true
      rw [fits,Bool.and_eq_true]
      refine ⟨by simp [size],List.all_eq_true.mpr ?_⟩
      intro n mem
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      change fits p false (62+1) (.Int .U8) (.node (.number y .U8) []) = true
      simp [fits,EchoParse.byte bytes hy]
    | 2 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      simp [number,fits,Data.inRange,Data.signed,Data.bits]
      omega
    | 3 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      exact fitsFresh layout
    | _+4 => simp [args] at arg
  · simp [args,EchoParse.input,fresh,number,Full.Value.live,Full.Value.every,filled]
  · have noOwners (ys : List Int) :
        (ys.map fun x => number x .U8).flatMap Full.Value.owners = [] := by
      induction ys with
      | nil => rfl
      | cons x ys ih => simp only [List.map_cons,List.flatMap_cons,ih]; rw [number,Full.Value.owners]; rfl
    simp only [args,EchoParse.input,List.flatMap_cons,List.flatMap_nil]
    rw [number,Full.Value.owners,Full.Value.owners,noOwners]
    simp [fresh,number,Full.Value.owners,Full.Kind.owns]
  · intro i v d t arg decl sl
    match i with
    | 1 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      cases sl
      simp [EchoParse.input,Full.Value.children,most,size]
      split <;> decide
    | 0 | 2 | 3 =>
      simp [locals] at decl
      subst d
      contradiction
    | _+4 => simp [args] at arg
  · unfold precondition at pre
    split at pre <;> try contradiction
    rename_i reqs
    have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
    simp [reqs,mean,meanBinary,judgedYes,compared,intOp,Goal.inputs,args,
      EchoParse.imageInput,number,fresh,image,label,zero,size,isBool,Static.strip]
    omega

theorem bounded [Meaning] {t : Store} {v : Full.Value} (ok : check p f = true)
    (typed : Static.Has p false f.ret v) (post : Promises p f (args conn xs k) t v) :
    ∃ sent : Nat, v = number sent .Usize ∧ sent ≤ k ∧
      (image (Goal.slot t 3)).children[1]? = some (.int sent) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,sig⟩,_⟩,clause⟩ := ok
  unfold signature at sig
  split at sig <;> try contradiction
  rename_i params locals ret
  rw [ret] at typed
  obtain ⟨z,rfl,fit⟩ := Static.isNumber typed
  have nn : 0 ≤ z := ((rangeEq _ _).mp fit).1
  have val : (z.toNat : Int) = z := Int.toNat_of_nonneg nn
  unfold bound at clause
  split at clause <;> try contradiction
  rename_i ens
  rw [Promises,Goal.Post,ens] at post
  specialize post _ (List.Mem.head _)
  simp [mean,meanBinary,judgedYes,compared,intOp,finals,exclusive,params,Goal.inputs,args,
    number,image,label,isBool,Static.strip] at post
  refine ⟨z.toNat,by rw [val],by omega,?_⟩
  rw [val]
  cases found : (image (Goal.slot t 3)).children[1]? <;> simp [found] at post
  exact congrArg some post.2

#print axioms bounded
#print axioms ready
end Makoto.S1.HostLive.StaticFlow.EchoSend
