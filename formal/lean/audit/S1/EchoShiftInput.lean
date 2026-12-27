import EchoSelectedRows

/-! Establish admissibility and the byte slice postcondition for every byte
    slice and pair of unsigned offsets satisfying the declared bounds. -/
namespace Makoto.S1.Raw.Full.Goal.EchoShiftInput
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def check (p : Program) (f : Func) : Bool :=
  wide p && match f.params,f.locals,f.requires with
  | [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    ⟨_,.Slice (.Int .U8),false,false,_⟩::⟨_,.Int .Usize,false,false,_⟩::
    ⟨_,.Int .Usize,false,false,_⟩::_,
    [⟨⟨.Binary .And
      ⟨.Binary .Le ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩
          ⟨.Lift ⟨.Local 2,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩
      ⟨.Binary .Le ⟨.Lift ⟨.Local 2,.Int .Usize,_⟩,.MathInt,_⟩
          ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩,.Bool,_⟩,
      .Bool,_⟩,.Inline,_⟩] => true
  | _,_,_ => false

def args (xs : List Int) (k used : Nat) :=
  [EchoParse.input xs,number k .Usize,number used .Usize]

theorem ready [Meaning] {p : Program} {f : Func} {xs : List Int} {k used : Nat}
    (ok : check p f = true) (bytes : EchoParse.Bytes xs) (size : xs.length < 2^64)
    (lo : k ≤ used) (hi : used ≤ xs.length) :
    Static.Admissible p f (args xs k used) ∧ Requires p f (args xs k used) := by
  obtain ⟨wideP,passed⟩ := Bool.and_eq_true_iff.mp ok
  split at passed <;> try contradiction
  rename_i params locals pre
  have typed {n : Nat} (u : n ≤ used) :
      fits p false 64 (.Int .Usize) (number n .Usize) = true := by
    simp only [number,fits,decide_true,Bool.true_and]
    simp [Data.inRange,Data.signed,Data.bits]
    omega
  refine ⟨⟨by simp [params,args],?_,?_,?_⟩,?_,?_⟩
  · intro i v d arg decl
    match i with
    | 0 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      change fits p false (63+1) (.Slice (.Int .U8)) (.node .array _) = true
      rw [fits,Bool.and_eq_true]
      refine ⟨by simpa using size,List.all_eq_true.mpr ?_⟩
      intro n mem
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      change fits p false (62+1) (.Int .U8) (.node (.number y .U8) []) = true
      simp [fits,EchoParse.byte bytes hy]
    | 1 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      exact typed lo
    | 2 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      exact typed (Nat.le_refl _)
    | _+3 => simp [args] at arg
  · simp [args,EchoParse.input,number,Value.live,Value.every,filled]
  · have noOwners (ys : List Int) :
        (ys.map fun x => number x .U8).flatMap Value.owners = [] := by
      induction ys with
      | nil => rfl
      | cons x ys ih => simp only [List.map_cons,List.flatMap_cons,ih]; rw [number,Value.owners]; rfl
    simp only [args,EchoParse.input,List.flatMap_cons,List.flatMap_nil]
    rw [Value.owners,noOwners]
    simp [number,Value.owners,Kind.owns]
  · intro i v d t arg decl sl
    match i with
    | 0 =>
      simp [args] at arg
      simp [locals] at decl
      subst v d
      simp [EchoParse.input,Value.children,most,wideP]
      omega
    | 1 | 2 =>
      simp [locals] at decl
      subst d
      contradiction
    | _+3 => simp [args] at arg
  · simp [pre,mean,meanBinary,judgedYes,compared,intOp,inputs,args,
      EchoParse.imageInput,number,image,label,lo,hi]
    rfl

variable {p : Program} {f : Func} {xs ys : List Int} {k used : Nat} {t : Store} {v : Value}

private theorem array {zs : List Value} (typed : ∀ x ∈ zs, Static.Has p false (.Int .U8) x) :
    ∃ ws : List Int, zs = ws.map (fun x => number x .U8) ∧
      ∀ x ∈ ws, Data.inRange .U8 x = true := by
  induction zs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x zs ih =>
    obtain ⟨ws,eq,inside⟩ := ih (fun y mem => typed y (by simp [mem]))
    cases typed x (by simp) with
    | gap bad => contradiction
    | @number _ n bound =>
      refine ⟨n::ws,by rw [eq]; rfl,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact bound
      · exact inside y tail

private theorem received (typed : Static.Has p false (.Slice (.Int .U8)) (slot t 0)) :
    ∃ ws, t.locals[0]? = some (EchoParse.input ws) ∧ EchoParse.Bytes ws := by
  have read (v : Value) (h : Static.Has p false (.Slice (.Int .U8)) v) :
      ∃ ws, v = EchoParse.input ws ∧ EchoParse.Bytes ws := by
    cases h with
    | gap bad => contradiction
    | slice _ all =>
      obtain ⟨ws,eq,inside⟩ := array all
      refine ⟨ws,by rw [eq]; rfl,?_⟩
      intro i nn bound
      have lt : i.toNat < ws.length := by unfold Makoto.Seq.len at bound; omega
      have mem : Makoto.Seq.get ws i ∈ ws := by
        simp [Makoto.Seq.get,List.getD,nn,lt]
      have ok := inside _ mem
      simp [Data.inRange,Data.bits,Data.signed] at ok
      omega
  obtain ⟨ws,eq,bytes⟩ := read _ typed
  refine ⟨ws,?_,bytes⟩
  cases h : t.locals[0]? with
  | none => simp [slot,h,empty,EchoParse.input] at eq
  | some x => simpa [slot,h] using congrArg some eq

theorem layout (ok : check p f = true) :
    f.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] ∧
    ∃ d, f.locals[0]? = some d ∧ d.ty = .Slice (.Int .U8) := by
  obtain ⟨_,pass⟩ := Bool.and_eq_true_iff.mp ok
  split at pass <;> try contradiction
  rename_i params locals pre
  exact ⟨params,_,by rw [locals]; rfl,rfl⟩

theorem preserved {q : Program} (ok : check p f = true)
    (full : Complete q f t) (size : Spans q f (args xs k used) t) :
    ∃ ws, t.locals[0]? = some (EchoParse.input ws) ∧ EchoParse.Bytes ws ∧
      ws.length = xs.length := by
  obtain ⟨params,d,decl,ty⟩ := layout ok
  have loan : exclusive f 0 = true := by simp [exclusive,params]
  have typed := full 0 d loan decl
  rw [ty] at typed
  obtain ⟨ws,read,bytes⟩ := received typed
  have same := size 0 (EchoParse.input xs) d loan rfl decl (by rw [ty]; rfl)
  exact ⟨ws,read,bytes,by simpa [slot,read,EchoParse.input,Value.children] using same⟩

private def limit : Spec → Bool
  | ⟨.Binary .Sub ⟨.Lift ⟨.Local 2,.Int .Usize,_⟩,.MathInt,_⟩
      ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩,.MathInt,_⟩ => true
  | _ => false

private def destination : Spec → Bool
  | ⟨.SeqIndex ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩
      ⟨.Bound 0,.MathInt,_⟩,.Int .U8,_⟩ => true
  | _ => false

private def sourceAt : Spec → Bool
  | ⟨.SeqIndex ⟨.View ⟨.Old ⟨.Local 0,.Slice (.Int .U8),_⟩,.Slice (.Int .U8),_⟩,
      .Seq (.Int .U8),_⟩
      ⟨.Binary .Add ⟨.Bound 0,.MathInt,_⟩
        ⟨.Lift ⟨.Local 1,.Int .Usize,_⟩,.MathInt,_⟩,.MathInt,_⟩,.Int .U8,_⟩ => true
  | _ => false

def output (f : Func) : Bool :=
  match f.ret,f.ensures with
  | .Unit,[⟨⟨.Forall [⟨0,_,.MathInt,some (⟨.Int "0",.MathInt,_⟩,stop)⟩]
      ⟨.Binary .Eq dst src,.Bool,_⟩,.Bool,_⟩,.Inline,_⟩] =>
    limit stop && destination dst && sourceAt src
  | _,_ => false

theorem shifted [Meaning] (ok : check p f = true) (out : output f = true)
    (read : t.locals[0]? = some (EchoParse.input ys))
    (post : Promises p f (args xs k used) t v) :
    ∀ i : Int, 0 ≤ i → i < (used : Int) - k →
      Makoto.Seq.get ys i = Makoto.Seq.get xs (i + k) := by
  have params := (layout ok).1
  unfold output at out
  split at out <;> try contradiction
  rename_i ret ensures
  simp only [Bool.and_eq_true] at out
  obtain ⟨⟨hi,dst⟩,src⟩ := out
  unfold limit at hi
  split at hi <;> try contradiction
  unfold destination at dst
  split at dst <;> try contradiction
  unfold sourceAt at src
  split at src <;> try contradiction
  unfold Promises Post at post
  rw [ensures] at post
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  simp only [List.mem_singleton,forall_eq,mean,judgedYes,spread,zero,Option.getD_some,
    View.bind,meanBinary,intOp,numeric,Image.numInt] at post
  simp [finals,exclusive,params,inputs,args,slot,read,EchoParse.imageInput,EchoDecimal.get,
    number,image,label,isBool,Static.strip] at post
  exact post

#print axioms ready
#print axioms preserved
#print axioms shifted
end Makoto.S1.Raw.Full.Goal.EchoShiftInput
