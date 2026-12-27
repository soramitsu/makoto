import DataGoalRun
import DataGoalExtend

/-! Contract evaluation with a fixed interpretation of the specification
    functions. The type declarations and the slice limit determine the
    domains of typed quantifiers. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

variable {p q : Program}

theorem most.withLayout (slices : wide p = wide q) (t : Ty) : most p t = most q t := by
  simp only [most,slices]

private theorem transfer {t : Ty} {x : Image} (ty : p.types = q.types)
    (slices : wide p = wide q) (h : Fit p true t x) : Fit q true t x := by
  induction h with
  | unit => exact .unit
  | bool => exact .bool
  | int ok => exact .int ok
  | math => exact .math
  | box _ ih => exact .box ih
  | list len _ ih => exact .list len ih
  | slice len _ ih => exact .slice (by simpa only [most.withLayout slices] using len) ih
  | none => exact .none
  | some _ ih => exact .some ih
  | record found len _ ih => exact .record (ty ▸ found) len ih
  | variant found low len _ ih => exact .variant (ty ▸ found) low len ih

theorem Fit.withLayout (ty : p.types = q.types) (slices : wide p = wide q)
    (t : Ty) (x : Image) : Fit p true t x ↔ Fit q true t x :=
  ⟨transfer ty slices,transfer ty.symm slices.symm⟩

theorem View.parts.withTypes (ty : p.types = q.types) (t : Ty) (k : Nat) (d : Image)
    (bs : List (Option Binder)) (i : Nat) (v : View) :
    v.parts p t k d bs i = v.parts q t k d bs i := by
  induction bs generalizing v i with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [View.parts,ih,inside,default,payloadType,Static.payload,zeros ty,strips ty,ty]

theorem View.names.withTypes (ty : p.types = q.types) (t : Ty) (d : Image)
    (pat : SpecPattern) (v : View) : v.names p t d pat = v.names q t d pat := by
  simp only [View.names,View.parts.withTypes ty]

variable [Meaning]

theorem mean.withLayout (ty : p.types = q.types) (slices : wide p = wide q)
    (v : View) (e : Spec) : mean p v e = mean q v e := by
  induction v,e using mean.induct p
    (motive_2 := fun w t on d as => meanArms p w t on d as = meanArms q w t on d as)
    (motive_3 := fun bs w k => found p bs w k ↔ found q bs w k)
    (motive_4 := fun bs w k => spread p bs w k ↔ spread q bs w k)
    (motive_5 := fun w es => means p w es = means q w es) <;>
    simp only [mean,meanArms,means,found,spread, *, isBool,default,zeros ty,strips ty,
      View.names.withTypes ty,Fit.withLayout ty slices,if_true,if_false,Bool.false_eq_true]
  case case18 | case40 =>
    rename_i inner outer
    simpa only [inner] using outer
  case case35 | case36 =>
    rename_i inner outer
    simpa only [inner] using congrArg judged (propext outer)
  case case38 | case39 => split <;> simp_all only
  case case46 =>
    rename_i arm _
    rw [← View.names.withTypes ty,arm]

omit [Meaning] in
theorem Within.withLayout (slices : wide p = wide q) (f : Func) (args : List Value) :
    Within p f args ↔ Within q f args := by
  simp only [Within,most.withLayout slices]

theorem Requires.withLayout (ty : p.types = q.types) (slices : wide p = wide q)
    (f : Func) (args : List Value) : Requires p f args ↔ Requires q f args := by
  simp only [Requires,Within.withLayout slices,mean.withLayout ty slices]

theorem Post.withLayout (ty : p.types = q.types) (slices : wide p = wide q)
    (f : Func) (ini : Nat → Image) (s : Store) (v : Value) :
    Post p f ini s v ↔ Post q f ini s v := by
  simp only [Post,mean.withLayout ty slices]

theorem Promises.withLayout (ty : p.types = q.types) (slices : wide p = wide q)
    (f : Func) (args : List Value) (s : Store) (v : Value) :
    Promises p f args s v ↔ Promises q f args s v :=
  Post.withLayout ty slices f (inputs args) s v

#print axioms mean.withLayout
#print axioms Requires.withLayout
#print axioms Promises.withLayout
end Makoto.S1.Raw.Full.Goal
