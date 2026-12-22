import CoreVCCallStatements

/-! A three-function graph. Function 5 calls 7 from either arm. Function 7
calls 6 twice. The printed contracts imply the signed result bounds.
The particular caller computes the exact distance between its arguments. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Windows
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def Byte (x : Int) := -128 ≤ x ∧ x ≤ 127

theorem byte_frame {f : Schema.Func} {x y : Int}
    (at0 : slot f 0 = some (.num .I8)) (at1 : slot f 1 = some (.num .I8))
    (rx : Byte x) (ry : Byte y) : Frame f (initial [x,y]) := by
  intro i v read
  match i with
  | 0 => cases read; exact ⟨_,at0,rx⟩
  | 1 => cases read; exact ⟨_,at1,ry⟩
  | _+2 => simp [initial] at read

theorem body_correct {ds : Schema.Program} {f : Schema.Func} {b : Body} {i : Nat}
    (ok : Checked ds ranks 32) (atFn : ds.fns[i]? = some f)
    (index : 5 ≤ i) (nonentry : (ds.entry == some i) = false) (read : body f = some b) :
    ∀ args, Admitted f b args → ∃ t x, Answer f b args t x ∧ ∀ m d, 32 ≤ m → ranks i < d →
      dispatch ds m d i args = some (t,x) ∧ direct ds m d i args = some (t,x) := by
  have h := ok.2 i f atFn
  rw [if_neg (Nat.not_lt.mpr index),nonentry,if_neg (by decide : ¬ false = true)] at h
  obtain ⟨_,b',someBody,all⟩ := h
  cases Option.some.inj (read.symm.trans someBody)
  exact all

namespace Distance

def gap := (prog.fns[7]?).get (by core_refl)
def gapBody := (body gap).get (by core_refl)
def distance := (prog.fns[5]?).get (by core_refl)
def distBody := (body distance).get (by core_refl)

theorem sorted (x y : Int) (rx : Byte x) (ry : Byte y) (le : x ≤ y) :
    ∃ t, Answer gap gapBody [x,y] t (y-x) ∧
      ∀ m d, 32 ≤ m → 2 ≤ d →
        dispatch prog m d 7 [x,y] = some (t,y-x) ∧ direct prog m d 7 [x,y] = some (t,y-x) := by
  have arity : gap.params.length = 2 := by core_refl
  have admitted : Admitted gap gapBody [x,y] := by
    refine ⟨arity.symm,byte_frame (by core_refl) (by core_refl) rx ry,?_⟩
    rw [show gapBody.pre = [.bin .le (.localVar 0) (.localVar 1)] by core_refl]
    simp [TrueAt,eval,compute,initial,le]
  obtain ⟨t,v,answer,done⟩ := body_correct (i := 7) (checked prog projected)
    (by core_refl) (by decide) (by core_refl) (by core_refl) _ admitted
  have post := answer.2.2.1
  have zero := answer.2.2.2.2 0 (by rw [arity]; decide)
  have one := answer.2.2.2.2 1 (by rw [arity]; decide)
  rw [show gapBody.post = [.bin .eq .result (.bin .sub (.localVar 1) (.localVar 0))]
    by core_refl] at post
  simp [TrueAt,eval,compute,zero,one,initial] at post
  subst v
  exact ⟨t,answer,done⟩

theorem range (x y : Int) (rx : Byte x) (ry : Byte y) :
    ∃ t v, Answer distance distBody [x,y] t v ∧ (0 ≤ v ∧ v ≤ 255) ∧
      ∀ m d, 32 ≤ m → 3 ≤ d →
        dispatch prog m d 5 [x,y] = some (t,v) ∧ direct prog m d 5 [x,y] = some (t,v) := by
  have admitted : Admitted distance distBody [x,y] := by
    refine ⟨by change 2 = distance.params.length; core_refl,
      byte_frame (by core_refl) (by core_refl) rx ry,?_⟩
    rw [show distBody.pre = [] by core_refl]
    simp [TrueAt]
  obtain ⟨t,v,answer,done⟩ := body_correct (i := 5) (checked prog projected)
    (by core_refl) (by decide) (by core_refl) (by core_refl) _ admitted
  have post := answer.2.2.1
  rw [show distBody.post = [.bin .ge .result (.lit 0),.bin .le .result (.lit 255)]
    by core_refl] at post
  simp [TrueAt,eval,compute] at post
  exact ⟨t,v,answer,post,done⟩

/-- Retain the original branch instruction, abstracting only the value
of the comparison. No rewritten source or new branch body is supplied. -/
private def afterTest (run : Runner) (x y test : Int) : Option (State × Int) := do
  let a := Bridge.set (initial [x,y]) 2 0
  let t ← (do
    let u ← (do
      guard (Scalar.flag.fits test)
      pure (Bridge.set a 3 test))
    execute run distance 30 (distBody.stmts.drop 2) u)
  let v ← eval t none distBody.result
  return (t,v)

private theorem test_step : (fun (x y : Int) => direct prog 32 3 5 [x,y]) =
    (fun x y => afterTest (direct prog 32 2) x y
      (if (if x < y then (1 : Int) else 0) = 1 then 1 else 0)) := by core_refl

private def forwarded (a : State) (dst : Nat) (out : Option (State × Int)) :
    Option (State × Int) := do
  let t ← (do
    let u ← (do
      let b ← (do
        let (_,v) ← out
        guard ((Scalar.num .I16).fits v)
        pure (Bridge.set a dst v))
      let c ← (do
        let v ← b dst
        guard ((Scalar.num .I16).fits v)
        pure (Bridge.set b 2 v))
      pure c)
    pure u)
  let v ← t 2
  return (t,v)

private theorem left : (fun (run : Runner) (x y : Int) => afterTest run x y 1) =
    (fun run x y => forwarded (Bridge.set (Bridge.set (initial [x,y]) 2 0) 3 1) 4
      (run 7 [x,y])) := by core_refl

private theorem right : (fun (run : Runner) (x y : Int) => afterTest run x y 0) =
    (fun run x y => forwarded (Bridge.set (Bridge.set (initial [x,y]) 2 0) 3 0) 5
      (run 7 [y,x])) := by core_refl

private theorem resumed {a : State} {dst : Nat} {out : Option (State × Int)}
    {t : State} {x : Int} (done : out = some (t,x)) (fits : (Scalar.num .I16).fits x) :
    (forwarded a dst out).map Prod.snd = some x := by
  simp [forwarded,done,guard,fits,Bridge.set]

/-- All inputs, with neither a postulated oracle for gap nor a hypothesis
choosing a branch. This strengthens the two range clauses of distance. -/
theorem exact_distance (x y : Int) (rx : Byte x) (ry : Byte y) :
    ∃ t, let v := (↑(x-y).natAbs : Int)
      Answer distance distBody [x,y] t v ∧ (0 ≤ v ∧ v ≤ 255) ∧
      ∀ m d, 32 ≤ m → 3 ≤ d →
        dispatch prog m d 5 [x,y] = some (t,v) ∧ direct prog m d 5 [x,y] = some (t,v) := by
  obtain ⟨t,v,ans,limits,run⟩ := range x y rx ry
  have atMin := congrArg (Option.map Prod.snd) (run 32 3 (by decide) (by decide)).2
  have eq := congrFun (congrFun test_step x) y
  rw [eq] at atMin
  have val : v = (↑(x-y).natAbs : Int) := by
    by_cases less : x < y
    · obtain ⟨u,answer,done⟩ := sorted x y rx ry (Int.le_of_lt less)
      have fit := answer.2.1
      rw [show gapBody.ret = .num .I16 by core_refl] at fit
      have picked := congrFun (congrFun (congrFun left (direct prog 32 2)) x) y
      rw [if_pos less,if_pos rfl,picked,resumed (done 32 2 (by decide) (by decide)).2 fit] at atMin
      have diff : y-x = v := Option.some.inj atMin
      omega
    · obtain ⟨u,answer,done⟩ := sorted y x ry rx (Int.le_of_not_gt less)
      have fit := answer.2.1
      rw [show gapBody.ret = .num .I16 by core_refl] at fit
      have picked := congrFun (congrFun (congrFun right (direct prog 32 2)) x) y
      rw [if_neg less,if_neg (by decide : ¬ (0 : Int) = 1),picked,
        resumed (done 32 2 (by decide) (by decide)).2 fit] at atMin
      have diff : x-y = v := Option.some.inj atMin
      omega
  subst v
  exact ⟨t,ans,limits,run⟩

#print axioms exact_distance
end Distance
end Makoto.S1.CoreVC.Calls
