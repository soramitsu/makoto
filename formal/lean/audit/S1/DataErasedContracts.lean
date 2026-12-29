import DataErasedCarriers

/-! The meaning of a source contract is invariant when projecting
    function bodies, for every common interpretation of specification
    functions. This includes dependent ranges and match payloads. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compatible
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable [Meaning] {p q : Program}

mutual
theorem mean (h : Compatible p q) : ∀ (e : Spec) (v : View), Goal.mean p v e = Goal.mean q v e
  | ⟨.Call _ xs,_,_⟩,v => by simp only [Goal.mean,h.means xs v,h.boolean]
  | ⟨.Old a,_,_⟩,v | ⟨.Lift a,_,_⟩,v | ⟨.Not a,_,_⟩,v | ⟨.Neg a,_,_⟩,v | ⟨.Field a _,_,_⟩,v
  | ⟨.View a,_,_⟩,v | ⟨.SeqLen a,_,_⟩,v | ⟨.Repeat a _,_,_⟩,v | ⟨.Some a,_,_⟩,v | ⟨.Tag a,_,_⟩,v =>
    by simp only [Goal.mean,h.mean a _]
  | ⟨.Binary _ a b,_,_⟩,v => by simp only [Goal.mean,h.mean a v,h.mean b v,h.boolean]
  | ⟨.SeqIndex a b,_,_⟩,v => by simp only [Goal.mean,h.mean a v,h.mean b v,h.initial]
  | ⟨.SeqPush a b,_,_⟩,v | ⟨.SeqConcat a b,_,_⟩,v | ⟨.Let _ a b,_,_⟩,v =>
    by simp only [Goal.mean,h.mean a _,h.mean b _]
  | ⟨.If a b c,_,_⟩,v | ⟨.SeqUpdate a b c,_,_⟩,v | ⟨.SeqSubrange a b c,_,_⟩,v =>
    by simp only [Goal.mean,h.mean a v,h.mean b v,h.mean c v]
  | ⟨.Machine _ _ [a],_,_⟩,v => by simp only [Goal.mean,h.mean a v]
  | ⟨.Machine _ _ [a,b],_,_⟩,v => by simp only [Goal.mean,h.mean a v,h.mean b v]
  | ⟨.SeqLit xs,_,_⟩,v | ⟨.Array xs,_,_⟩,v | ⟨.Struct _ xs,_,_⟩,v | ⟨.Variant _ _ xs,_,_⟩,v =>
    by simp only [Goal.mean,h.means xs v]
  | ⟨.Match a arms,_,_⟩,v => by simp only [Goal.mean,h.mean a v,h.arms arms _ _ _ _]
  | ⟨.Forall bs a,_,_⟩,v => by
    simp only [Goal.mean]
    exact congrArg judged (propext (h.spread bs v fun w => by rw [h.mean a w]))
  | ⟨.Exists bs a,_,_⟩,v => by
    simp only [Goal.mean]
    exact congrArg judged (propext (h.found bs v fun w => by rw [h.mean a w]))
  | ⟨.Local _,_,_⟩,_ | ⟨.Bound _,_,_⟩,_ | ⟨.Result,_,_⟩,_ | ⟨.Int _,_,_⟩,_ | ⟨.Bool _,_,_⟩,_ | ⟨.Unit,_,_⟩,_
  | ⟨.IntMin _,_,_⟩,_ | ⟨.IntMax _,_,_⟩,_ | ⟨.SeqEmpty,_,_⟩,_ | ⟨.None,_,_⟩,_ | ⟨.Machine _ _ [],_,_⟩,_
  | ⟨.Machine _ _ (_::_::_::_),_,_⟩,_ | ⟨.SelfValue,_,_⟩,_ | ⟨.Coerce _,_,_⟩,_
  | ⟨.MapEmpty,_,_⟩,_ | ⟨.MapInsert _ _ _,_,_⟩,_ | ⟨.MapRemove _ _,_,_⟩,_
  | ⟨.MapGet _ _,_,_⟩,_ | ⟨.MapDom _,_,_⟩,_ | ⟨.SetEmpty,_,_⟩,_ | ⟨.SetInsert _ _,_,_⟩,_ | ⟨.SetRemove _ _,_,_⟩,_
  | ⟨.SetContains _ _,_,_⟩,_ | ⟨.SetLen _,_,_⟩,_ | ⟨.Capacity _,_,_⟩,_ => by simp only [Goal.mean]
theorem means (h : Compatible p q) : ∀ (xs : List Spec) (v : View), Goal.means p v xs = Goal.means q v xs
  | [],_ => by simp only [Goal.means]
  | x::xs,v => by simp only [Goal.means,h.mean x v,h.means xs v]
theorem arms (h : Compatible p q) : ∀ (as : List SpecArm) (v : View) (ty on : Ty) (d : Image),
    Goal.meanArms p v ty on d as = Goal.meanArms q v ty on d as
  | [],_,_,_,_ => by simp only [Goal.meanArms,h.initial]
  | ⟨_,a⟩::rest,v,ty,on,d => by simp only [Goal.meanArms,h.mean a _,h.names,h.arms rest v ty on d]
theorem spread (h : Compatible p q) : ∀ (bs : List Binder) (v : View) {K L : View → Prop},
    (∀ w, K w ↔ L w) → (Goal.spread p bs v K ↔ Goal.spread q bs v L)
  | [],v,_,_,same => by simp only [Goal.spread]; exact same v
  | ⟨_,_,_,some (lo,hi)⟩::bs,v,_,_,same => by
    simp only [Goal.spread,h.mean lo v,h.mean hi v]
    exact forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => h.spread bs _ same
  | ⟨_,_,_,none⟩::bs,v,_,_,same => by
    simp only [Goal.spread,h.fits]
    exact forall_congr' fun d => imp_congr_right fun _ => h.spread bs _ same
theorem found (h : Compatible p q) : ∀ (bs : List Binder) (v : View) {K L : View → Prop},
    (∀ w, K w ↔ L w) → (Goal.found p bs v K ↔ Goal.found q bs v L)
  | [],v,_,_,same => by simp only [Goal.found]; exact same v
  | ⟨_,_,_,some (lo,hi)⟩::bs,v,_,_,same => by
    simp only [Goal.found,h.mean lo v,h.mean hi v]
    exact exists_congr fun n => and_congr_right fun _ => and_congr_right fun _ => h.found bs _ same
  | ⟨_,_,_,none⟩::bs,v,_,_,same => by
    simp only [Goal.found,h.fits]
    exact exists_congr fun d => and_congr_right fun _ => h.found bs _ same
end

theorem pre (h : Compatible p q) (f : Func) (args : List Value) :
    Requires p f args ↔ Requires q (layout f) args := by
  simp only [Requires,Within,h.limit,h.mean,layout]

theorem post (h : Compatible p q) (f : Func) (args : List Value) (s : Store) (v : Value) :
    Promises p f args s v ↔ Promises q (layout f) args s v := by
  have same : finals (layout f) = finals f := rfl
  have clauses : (layout f).ensures = f.ensures := rfl
  simp only [Promises,Post,h.mean,clauses,same]

#print axioms mean
#print axioms pre
#print axioms post
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compatible
