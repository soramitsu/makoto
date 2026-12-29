import DataErasedEntry

/-! A closed client of the runtime rule. The checker regenerates
    every requirement from the bytes, including the postcondition and
    auxiliary lemma laws. No admissibility, validity, or call-logic
    premise is supplied by the caller. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def demandsYes (c : Clause) : Bool :=
  match c.prop with
  | ⟨.Result,.Bool,_⟩ => true
  | _ => false

def verify (bs : List UInt8) (i fuel : Nat) : Option (Program × Func × Block) := do
  let (p,f,all,gs) ← prepare bs i fuel
  guard (gs.all scalar)
  guard (f.params.length = 1 ∧ f.ret = .Bool ∧ f.requires = [] ∧ f.mayDiverge = false)
  guard (f.locals.all fun d => Goal.stored d.ty)
  let d ← f.locals[0]?
  guard (d.ty = .Int .U32)
  guard (f.ensures.any demandsYes)
  return (p,f,all)

def argument (x : UInt32) : List Value := [number x.toNat .U32]

variable [Meaning] {p : Program} {f : Func} {args : List Value}
    {gs : List Obligation} {i n fuel : Nat} {bs : List UInt8}
    {all : Block} {b : Budget} {out : Full.Good}

omit [Meaning] in
theorem inputOK {d : LocalDecl} (one : f.params.length = 1) (decl : f.locals[0]? = some d)
    (ty : d.ty = .Int .U32) (x : UInt32) :
    Static.Admissible p f (argument x) := by
  refine ⟨one.symm,?_,?_,?_⟩
  · intro i v d' here slot
    cases i with
    | zero =>
      rw [decl] at slot
      cases slot
      cases here
      have lt := x.toNat_lt
      simp [ty,fits,number,Data.inRange,Data.bits,Data.signed]
      omega
    | succ i => simp [argument] at here
  · simp [argument,Value.live,Value.every,filled,number]
  · simp [argument,Value.owners,Kind.owns,number]

theorem returnsTrue (index : p.fns[i]? = some f) (ret : f.ret = .Bool)
    (req : f.ensures.any demandsYes = true)
    (post : Promises p f args out.memory out.value)
    (sound : Ensures p i args b n out) : out.value = bit true := by
  obtain ⟨g,_,_,begins,_,_,_,_,_,fit,_⟩ := sound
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
  generalize eq : out.value = v at fit yes
  cases fit <;> try contradiction
  rename_i q
  have val : Sees (.bool q) (bit q) := Goal.scalar rfl
  change (image (bit q)).yes at yes
  rw [← seesImage val (liveScalar (by simp))] at yes
  simp [Image.yes,Image.bool] at yes
  rw [yes]
  rfl

def AnswersTrue (bs : List UInt8) (p : Program) (f : Func) (i : Nat)
    (args : List Value) (b : Budget) (n : Nat) : Prop :=
  ∃ out, entryAt (bs.length+1) bs i args b n = .success out ∧ out.value = bit true ∧
    Promises p f args out.memory out.value ∧ Ensures p i args b n out

theorem verified (ok : verify bs i fuel = some (p,f,all)) (x : UInt32) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧ f.body = some all ∧
    (∀ b n, AnswersTrue bs p f i (argument x) b n ∨
      ∃ site tick, entryAt (bs.length+1) bs i (argument x) b n = .rejected .limit site tick) ∧
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n,
      rank b (⟨Raw.start machine i all,[],0⟩ : Config Window) < n →
      AnswersTrue bs p f i (argument x) b n := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,all,gs⟩,made,_,valid,_,⟨one,ret,noReq,finite⟩,_,flat,_,decl,_,ty,_,yes,
    rfl,rfl,rfl⟩ := ok
  have info := prepared made
  have good := inputOK (p := p) one decl ty x
  change f.requires = [] at noReq
  have pre : Requires p f (argument x) :=
    ⟨Within.flat flat,fun c mem => by simp [noReq] at mem⟩
  have allGood : ∀ g ∈ gs, g.Valid p := fun g mem => proved (List.all_eq_true.mp valid g mem)
  refine ⟨Raw.uniqueAt info.read,info.index,info.body,?_,?_⟩
  · intro b n
    rcases safeEntry (b := b) (n := n) made (fun g mem _ => allGood g mem) good pre with
      ⟨out,done,post,sound⟩|limit
    · exact .inl ⟨out,done,returnsTrue info.index ret yes post sound,post,sound⟩
    · exact .inr limit
  · obtain ⟨steps,halts⟩ := totalEntry made allGood finite good pre
    refine ⟨steps,fun b depth enough n rank => ?_⟩
    obtain ⟨out,done,post,sound⟩ := halts b depth enough n rank
    exact ⟨out,done,returnsTrue info.index ret yes post sound,post,sound⟩

#print axioms inputOK
#print axioms returnsTrue
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased
