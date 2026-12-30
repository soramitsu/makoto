import HostHeapRecurModel

/-! Type-check each live store together with every saved activation,
    including the suspended caller immediately before a recursive call. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)

variable {p : Schema.Program} {f : Func} {h : Header} {s : Scope} {r : Pool}
  {i id t : Nat} {ids : List Nat} {grant : Bool} {obs : Obs} {x : Machine.Choice obs}

theorem width (ok : Layout p f h) : f.locals.length = 5 := by
  have len := congrArg List.length ok.types
  rw [List.length_map] at len
  exact len

theorem shape {a v d z : Full.Value} (ok : Layout p f h) (saved : s.Valid p)
    (bound : i < 2^64) (flag : fits p true 64 .Bool a = true)
    (val : fits p true 64 resultTy v = true) (tmp : fits p true 64 ty d = true)
    (ret : fits p true 64 ty z = true) :
    Calls.shape p (s.state h r i a v d z).calls = true := by
  have zip : ∀ (vs : List Full.Value) (ds : List LocalDecl),
      ((vs.zip ds).all fun (v,d) => fits p true 64 d.ty v) =
      ((vs.zip (ds.map LocalDecl.ty)).all fun (v,t) => fits p true 64 t v) := by
    intro vs
    induction vs with
    | nil => intro ds; rfl
    | cons v vs ih =>
      intro ds
      cases ds with
      | nil => rfl
      | cons d ds => simp [ih]
  rw [Calls.shape,Calls.State.acts,List.all_cons,Bool.and_eq_true]
  refine ⟨?_,saved⟩
  simp only [Scope.state,ok.index,Full.typed,List.all_cons,
    zip,ok.types,types,List.zip_cons_cons,List.zip_nil_left,List.length_cons,List.length_nil,
    width ok,flag,val,tmp,ret,fitsNum bound]
  rfl

theorem initShape (ok : Layout p f h) (saved : s.Valid p) (bound : i < 2^64) :
    Calls.shape p (initial s h r i).calls = true :=
  shape ok saved bound rfl rfl rfl rfl

theorem testShape (ok : Layout p f h) (saved : s.Valid p) (bound : i < 2^64) :
    Calls.shape p (tested s h r i).calls = true :=
  shape ok saved bound rfl rfl rfl rfl

theorem allocationShape (ok : Layout p f h) (saved : s.Valid p) (bound : i < 2^64) :
    Calls.shape p (allocated s h r i id grant).calls = true := by
  apply shape ok saved bound rfl _ rfl rfl
  cases grant
  · rfl
  · simp [resultTy,ty,fits,grantValue,boxed,num,number,Data.inRange,Data.signed,Data.bits]
    omega

theorem computedShape (ok : Layout p f h) (saved : s.Valid p) (bound : i+1 < 2^64) :
    Calls.shape p (computed s h r i).calls = true :=
  shape ok saved bound rfl rfl (fitsNum (by omega)) rfl

theorem pushed (ok : Layout p f h) (saved : s.Valid p) (bound : i+1 < 2^64) :
    (s.push h r i).Valid p :=
  computedShape (r := r) ok saved bound

theorem endShape (ok : Layout p f h) (saved : s.Valid p) (bound : i < 2^64) :
    Calls.shape p (completed s h r i).calls = true := by
  cases i with
  | zero => exact testShape ok saved bound
  | succ i => exact shape ok saved bound rfl rfl (fitsNum (by omega)) (fitsNum (by decide))

#print axioms width
#print axioms shape
#print axioms initShape
#print axioms testShape
#print axioms allocationShape
#print axioms computedShape
#print axioms pushed
#print axioms endShape

end Makoto.S1.HostReserve.VC.Recur
