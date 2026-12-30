import HostHeapRecurModel

/-! Match the self call against this exact function index, including
    the argument computed from the predecessor and the destination used
    by the enclosing return. Descent follows from the checked subtraction. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)


def parse (f : Func) : Option Header :=
  match f.body with
  | some [⟨.Let 1 (.Binary .Gt (.Copy 0) (.Const (.Int "0" .Usize))),0,a⟩,
      ⟨.If (.Copy 1) [
        ⟨.Call (some 2) (.Fn i) [.Value (.Copy 0)] [],2,c⟩,
        ⟨.Drop ⟨2,[]⟩,3,d⟩,
        ⟨.Let 3 (.Binary .Sub (.Copy 0) (.Const (.Int "1" .Usize))),4,e⟩,
        ⟨.Call (some 4) (.Fn j) [.Value (.Copy 3)] [],5,g⟩,
        ⟨.Return (some (.Copy 4)),6,k⟩] [],1,b⟩,
      ⟨.Return (some (.Const (.Int "0" .Usize))),7,z⟩] =>
    some ⟨j,i,a,b,c,d,e,g,k,z⟩
  | _ => none

def check (p : Schema.Program) (i : Nat) (f : Func) : Option Header := do
  let h ← parse f
  guard (i = h.fid ∧ Calls.declared p f = true ∧ Count.parameter f.params = true ∧
    f.locals.map LocalDecl.ty = types ∧ f.ret = ty ∧ f.intrinsic.isNone = true ∧
    Calls.signature f = true ∧ BoxOracle.inputType p f h.primitive = some ty ∧
    HostReserve.marked p (request h.primitive) = false ∧
    HostBox.marked p (request h.primitive) = true ∧
    (p.fns[h.primitive]?).any (fun g => g.body.isNone) = true ∧
    Bounded.claims f (num 0) = true)
  return h

variable {p : Schema.Program} {f : Func} {h : Header} {xs : List Full.Value} {i : Nat}

theorem parsed (ok : parse f = some h) : f.body = some h.code := by
  unfold parse at ok
  split at ok <;> try contradiction
  cases ok
  assumption

theorem checked (slot : p.fns[i]? = some f) (ok : check p i f = some h) :
    i = h.fid ∧ Layout p f h := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Option.any_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨h,read,_,⟨rfl,decl,params,ts,ret,ordinary,sig,input,plain,box,⟨g,found,empty⟩,
    claims⟩,rfl⟩ := ok
  have eq : f.params = [⟨0,.Value⟩] := by
    unfold Count.parameter at params
    split at params <;> first | contradiction | assumption
  refine ⟨rfl,slot,decl,eq,ts,ret,parsed read,ordinary,sig,input,plain,box,?_,claims⟩
  simp [Raw.invoke,found,empty]

theorem argument (ok : Layout p f h) (good : Static.Admissible p f xs) :
    ∃ n : Nat, xs = [num n] ∧ n < 2^64 := by
  have length : xs.length = 1 := by rw [good.count,ok.params]; rfl
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp length
  have ty : (f.locals[0]?).map LocalDecl.ty = some ty := by
    rw [← List.getElem?_map,ok.types]
    rfl
  obtain ⟨d,slot,decl⟩ := Option.map_eq_some_iff.mp ty
  have typed := Static.fitsHas (good.typed 0 v d rfl slot)
  rw [decl] at typed
  obtain ⟨i,rfl,valid⟩ := Static.isNumber typed
  simp [Data.inRange,Data.bits,Data.signed] at valid
  exact ⟨i.toNat,by rw [num,Int.toNat_of_nonneg valid.1],by omega⟩

#print axioms parsed
#print axioms checked
#print axioms argument

end Makoto.S1.HostReserve.VC.Recur
