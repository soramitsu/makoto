import EchoSelectedRows

/-! Check the public immutable slice and limit signature, then discharge all
    admissibility and entry conditions for unsigned byte and usize inputs. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameInput
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def check (p : Program) (f : Func) : Bool :=
  wide p && match f.params,f.locals,f.requires,f.ret with
  | [⟨0,.Ref⟩,⟨1,.Value⟩],
    ⟨_,.Slice (.Int .U8),false,false,_⟩::⟨_,.Int .Usize,false,false,_⟩::_,[],.Int .Usize =>
    f.name.modName == "lines" && f.name.name == "frame" && f.isPublic && !f.test &&
      f.body.isSome && f.intrinsic.isNone && f.effects.isEmpty &&
      f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty && !f.mayDiverge
  | _,_,_,_ => false

def args (xs : List Int) (limit : Nat) :=
  [EchoParse.input xs,number limit .Usize]

theorem signature {p : Program} {f : Func} (ok : check p f = true) :
    f.params = [⟨0,.Ref⟩,⟨1,.Value⟩] ∧ f.ret = .Int .Usize := by
  obtain ⟨_,passed⟩ := Bool.and_eq_true_iff.mp ok
  split at passed <;> try contradiction
  rename_i params _ _ ret
  exact ⟨params,ret⟩

theorem ready [Meaning] {p : Program} {f : Func} {xs : List Int} {limit : Nat}
    (ok : check p f = true) (bytes : EchoParse.Bytes xs) (size : xs.length < 2^64)
    (small : limit < 2^64) :
    Static.Admissible p f (args xs limit) ∧ Requires p f (args xs limit) := by
  obtain ⟨wideP,passed⟩ := Bool.and_eq_true_iff.mp ok
  split at passed <;> try contradiction
  rename_i params locals pre _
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
      simp only [number,fits,decide_true,Bool.true_and]
      simp [Data.inRange,Data.signed,Data.bits]
      omega
    | _+2 => simp [args] at arg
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
    | 1 =>
      simp [locals] at decl
      subst d
      contradiction
    | _+2 => simp [args] at arg
  · simp [pre]

#print axioms ready
end Makoto.S1.Raw.Full.Goal.EchoFrameInput
