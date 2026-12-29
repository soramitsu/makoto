import DataErasedTableEqual
import DataCallBytes

/-! Admit a selected integer entry with a Boolean result contract.
    The byte checker verifies its entire call closure, including
    all dynamically reached ordinary callees and every lemma law. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def accepts (f : Func) (ty : IntTy) : Bool :=
  decide (f.params.length = 1 ∧ f.ret = .Bool ∧ f.requires = [] ∧ f.mayDiverge = false) &&
  (f.locals.all fun d => Goal.stored d.ty) &&
  (f.locals[0]?).any (fun d => decide (d.ty = .Int ty)) &&
  f.ensures.any demandsYes && f.ensures.all demandsYes

def candidate (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel i : Nat) (ty : IntTy) :
    Option (Program × Func × Block × Rows) := do
  let (p,rows) ← generate bs keep level fuel
  guard (keep i)
  let f ← p.fns[i]?
  let code ← f.body
  guard (accepts f ty)
  return (p,f,code,rows)

def verify (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel i : Nat) (ty : IntTy) :
    Option (Program × Func × Block) := do
  let (p,f,code,rows) ← candidate bs keep level fuel i ty
  guard (validRows rows)
  return (p,f,code)

variable {ty : IntTy} {x : Int}
variable [Meaning] {p q : Program} {f : Func} {keep : Nat → Bool} {level : Nat → Nat}
    {bs : List UInt8} {i fuel n : Nat} {rows : Rows} {args : List Value} {code : Block}
    {input : Calls.Oracle} {b : Budget} {out : Calls.Good}

theorem transfer (index : p.fns[i]? = some f) (ret : f.ret = .Bool)
    (req : f.ensures.any demandsYes = true) (all : f.ensures.all demandsYes = true)
    (post : Promises q (layout f) args out.memory.live.store out.value)
    (sound : Calls.Ensures p i args b n out input) :
    out.value = bit true ∧ Promises p f args out.memory.live.store out.value := by
  obtain ⟨g,_,_,_,begins,_,_,_,_,_,fit,_⟩ := sound
  have same := begins.2.1
  rw [index] at same
  cases same
  rw [ret] at fit
  have fit := Static.fitsHas fit
  obtain ⟨⟨⟨k,ty,sp⟩,orig,decl⟩,mem,ok⟩ := List.any_eq_true.mp req
  have test := post _ mem
  have kind : k = .Result := by
    cases k <;> first | rfl | contradiction
  subst k
  have yes : (image out.value).yes := test
  constructor
  · generalize eq : out.value = v at fit yes
    cases fit <;> try contradiction
    rename_i value
    have val : Sees (.bool value) (bit value) := Goal.scalar rfl
    change (image (bit value)).yes at yes
    rw [← seesImage val (liveScalar (by simp))] at yes
    simp [Image.yes,Image.bool] at yes
    rw [yes]
    rfl
  · rintro ⟨⟨k,_,_⟩,_,_⟩ mem
    have claim := List.all_eq_true.mp all _ mem
    have kind : k = .Result := by
      cases k <;> first | rfl | contradiction
    subst k
    exact yes

def TrueEntry (bs : List UInt8) (p : Program) (f : Func) (code : Block)
    (i : Nat) (args : List Value) : Prop :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧ f.body = some code ∧
  ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n,
    rank b (first i code) < n →
      ∃ out, Calls.entryAt (bs.length+1) bs i args b n = .success out ∧ out.value = bit true ∧
        Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out

omit [Meaning] in
theorem integerOK {d : LocalDecl} (one : f.params.length = 1) (decl : f.locals[0]? = some d)
    (typeOf : d.ty = .Int ty) (range : Data.inRange ty x = true) :
    Static.Admissible p f [number x ty] := by
  refine ⟨one.symm,?_,?_,?_⟩
  · intro i v d' here slot
    cases i with
    | zero =>
      rw [decl] at slot
      cases slot
      cases here
      simp [typeOf,fits,number,range]
    | succ i => simp at here
  · simp [Value.live,Value.every,filled,number]
  · simp [Value.owners,Kind.owns,number]

theorem returnsTrue (ok : candidate bs keep level fuel i ty = some (p,f,code,rows))
    (valid : All (table (retain p keep)) rows) (range : Data.inRange ty x = true) :
    TrueEntry bs p f code i [number x ty] := by
  simp only [candidate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,enabled,f,index,code,body,_,shape,rfl,rfl,rfl,rfl⟩ := ok
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at shape
  obtain ⟨⟨⟨⟨⟨one,ret,noReq,finite⟩,flat⟩,decl⟩,yes⟩,all⟩ := shape
  obtain ⟨d,slot,typeOf⟩ := (Option.any_eq_true ..).mp decl
  have good := integerOK (p := p) one slot (of_decide_eq_true typeOf) range
  have pre : Requires (table (retain p keep)) (layout f) [number x ty] :=
    ⟨Within.flat flat,fun c mem => by change c ∈ f.requires at mem; simp [noReq] at mem⟩
  obtain ⟨unique,d,t,ready⟩ :=
    fromBytes made valid enabled index body finite good pre Calls.noInput
  have read : decodeAt (bs.length+1) bs = some p := by
    simp only [generate,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,read,_,_,rfl,rfl⟩ := made
    exact read
  refine ⟨unique,index,body,d,t,fun b depth steps n rank' => ?_⟩
  obtain ⟨out,done,post,sound⟩ := ready b depth steps n rank'
  obtain ⟨result,promise⟩ := transfer index ret yes all post sound
  exact ⟨out,by rw [Calls.entryRead read];exact done,result,promise,sound⟩

theorem verified (ok : verify bs keep level fuel i ty = some (p,f,code)) (range : Data.inRange ty x = true) :
    TrueEntry bs p f code i [number x ty] := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,code,rows⟩,made,_,valid,rfl,rfl,rfl⟩ := ok
  exact returnsTrue made (checkedRows valid) range

theorem unsigned (ok : verify bs keep level fuel i .U32 = some (p,f,code)) (y : UInt32) :
    TrueEntry bs p f code i (Erased.argument y) := by
  refine verified (x := y.toNat) ok ?_
  have lt := y.toNat_lt
  simp [Data.inRange,Data.bits,Data.signed]
  omega

#print axioms transfer
#print axioms returnsTrue
#print axioms verified
#print axioms unsigned
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
