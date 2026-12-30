import HostHeapCountModel

/-! Recognize the complete loop and actual allocator at its call index.
    Every consumed operand, local, place and return must agree with the
    instruction used by the proof. Source spans and loop annotations
    are retained verbatim. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def parse (f : Func) : Option Header :=
  match f.body with
  | some [
      ⟨.Let 1 (.Use (.Copy 0)),0,a⟩,
      ⟨.While [⟨.Let 2 (.Binary .Gt (.Copy 1) (.Const (.Int "0" .Usize))),2,c⟩]
        (.Copy 2) inv decs [
          ⟨.Call (some 3) (.Fn i) [.Value (.Copy 1)] [],3,d⟩,
          ⟨.Drop ⟨3,[]⟩,4,e⟩,
          ⟨.Let 4 (.Binary .Sub (.Copy 1) (.Const (.Int "1" .Usize))),5,g⟩,
          ⟨.Assign ⟨1,[]⟩ (.Copy 4),6,k⟩] unroll,1,b⟩,
      ⟨.Return (some (.Copy 1)),7,z⟩] =>
    some ⟨i,a,b,c,d,e,g,k,z,inv,decs,unroll⟩
  | _ => none

def parameter : List Param → Bool
  | [⟨0,.Value⟩] => true
  | _ => false

def check (p : Schema.Program) (f : Func) : Option Header := do
  let h ← parse f
  guard (Calls.declared p f = true ∧ parameter f.params = true ∧
    f.locals.map LocalDecl.ty = types ∧ Calls.writable f 1 = true ∧ f.ret = ty ∧
    BoxOracle.inputType p f h.primitive = some ty ∧
    HostReserve.marked p (request h.primitive) = false ∧
    HostBox.marked p (request h.primitive) = true ∧
    (p.fns[h.primitive]?).any (fun g => g.body.isNone) = true ∧
    Bounded.claims f (num 0) = true)
  return h

variable {p : Schema.Program} {f : Func} {h : Header} {args : List Full.Value}

theorem parsed (ok : parse f = some h) : f.body = some h.code := by
  unfold parse at ok
  split at ok <;> try contradiction
  cases ok
  assumption

theorem checked (ok : check p f = some h) : Layout p f h := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Option.any_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨h,read,_,⟨decl,params,types,writable,ret,input,plain,box,⟨g,found,empty⟩,clauses⟩,rfl⟩ := ok
  have eq : f.params = [⟨0,.Value⟩] := by
    unfold parameter at params
    split at params <;> first | contradiction | assumption
  refine ⟨decl,eq,types,writable,ret,parsed read,input,plain,box,?_,clauses⟩
  simp [Raw.invoke,found,empty]

theorem argument (ok : Layout p f h) (good : Static.Admissible p f args) :
    ∃ n : Nat, args = [num n] ∧ n < 2^64 := by
  have length : args.length = 1 := by rw [good.count,ok.params]; rfl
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

end Makoto.S1.HostReserve.VC.Count
