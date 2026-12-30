import HostTypedGroupVisit

/-! Interpret the visit under two meanings that agree on earlier
    calls. Keeping the concrete view through every binder and match
    lets the local guard justify exactly the reached branch. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {u : Scheme} {M N : Meaning} {i : Nat} {xs : List Image}

mutual
theorem Agree.body (h : Agree p u M N i xs) :
    ∀ (e : Spec) {facts v}, Scope p i xs facts v → visit p u i facts e = true →
      @mean M p v e = @mean N p v e
  | ⟨.If c a b,_,_⟩,facts,v,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    obtain ⟨⟨cond,yes⟩,no⟩ := ok
    have same := h.body c s cond
    change either (@mean M p v c).yes (@mean M p v a) (@mean M p v b) =
      either (@mean N p v c).yes (@mean N p v a) (@mean N p v b)
    rw [same]
    unfold either
    split
    · rename_i t
      exact h.body a (s.branch (M := N) (yes := true) (e := c) (by simpa using t)) yes
    · rename_i t
      exact h.body b (s.branch (M := N) (yes := false) (e := c) (by simpa using t)) no
  | ⟨.Call j args,_,_⟩,facts,v,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    exact called h s (h.args args s ok.1) ok.2 _ _
  | ⟨.Old a,_,_⟩,_,_,s,ok => by
    simp only [visit] at ok
    simp only [mean,h.body a s.before ok]
  | ⟨.Lift a,_,_⟩,_,_,s,ok | ⟨.Not a,_,_⟩,_,_,s,ok | ⟨.Neg a,_,_⟩,_,_,s,ok
  | ⟨.Some a,_,_⟩,_,_,s,ok | ⟨.Field a _,_,_⟩,_,_,s,ok | ⟨.SeqLen a,_,_⟩,_,_,s,ok
  | ⟨.View a,_,_⟩,_,_,s,ok | ⟨.Repeat a _,_,_⟩,_,_,s,ok | ⟨.Tag a,_,_⟩,_,_,s,ok
  | ⟨.Machine _ _ [a],_,_⟩,_,_,s,ok => by
    simp only [visit] at ok
    simp only [mean,h.body a s ok]
  | ⟨.Binary _ a b,_,_⟩,_,_,s,ok | ⟨.SeqPush a b,_,_⟩,_,_,s,ok
  | ⟨.SeqConcat a b,_,_⟩,_,_,s,ok | ⟨.SeqIndex a b,_,_⟩,_,_,s,ok
  | ⟨.Machine _ _ [a,b],_,_⟩,_,_,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    simp only [mean,h.body a s ok.1,h.body b s ok.2]
  | ⟨.Let k a b,_,_⟩,_,v,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    simp only [mean,h.body a s ok.1,h.body b (s.letBound (M := N) k.id a) ok.2]
  | ⟨.SeqUpdate a b c,_,_⟩,_,_,s,ok | ⟨.SeqSubrange a b c,_,_⟩,_,_,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    simp only [mean,h.body a s ok.1.1,h.body b s ok.1.2,h.body c s ok.2]
  | ⟨.SeqLit es,_,_⟩,_,_,s,ok | ⟨.Array es,_,_⟩,_,_,s,ok
  | ⟨.Struct _ es,_,_⟩,_,_,s,ok | ⟨.Variant _ _ es,_,_⟩,_,_,s,ok => by
    simp only [visit] at ok
    simp only [mean,h.args es s ok]
  | ⟨.Match a as,ty,_⟩,_,v,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    simp only [mean,h.body a s ok.1,h.arms as s.reset ty a.ty (@mean N p v a) ok.2]
  | ⟨.Forall bs a,_,_⟩,_,v,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    simp only [mean]
    exact congrArg judged (propext (h.spread bs s.reset ok.1 fun _ t => by rw [h.body a t ok.2]))
  | ⟨.Exists bs a,_,_⟩,_,v,s,ok => by
    simp only [visit,Bool.and_eq_true] at ok
    simp only [mean]
    exact congrArg judged (propext (h.found bs s.reset ok.1 fun _ t => by rw [h.body a t ok.2]))
  | ⟨.Local _,_,_⟩,_,_,_,_ | ⟨.Bound _,_,_⟩,_,_,_,_ | ⟨.Result,_,_⟩,_,_,_,_
  | ⟨.Int _,_,_⟩,_,_,_,_ | ⟨.Bool _,_,_⟩,_,_,_,_ | ⟨.Unit,_,_⟩,_,_,_,_
  | ⟨.IntMin _,_,_⟩,_,_,_,_ | ⟨.IntMax _,_,_⟩,_,_,_,_ | ⟨.SeqEmpty,_,_⟩,_,_,_,_
  | ⟨.None,_,_⟩,_,_,_,_ | ⟨.Machine _ _ [],_,_⟩,_,_,_,_
  | ⟨.Machine _ _ (_::_::_::_),_,_⟩,_,_,_,_ | ⟨.SelfValue,_,_⟩,_,_,_,_
  | ⟨.Coerce _,_,_⟩,_,_,_,_ | ⟨.MapEmpty,_,_⟩,_,_,_,_ | ⟨.MapInsert _ _ _,_,_⟩,_,_,_,_
  | ⟨.MapRemove _ _,_,_⟩,_,_,_,_ | ⟨.MapGet _ _,_,_⟩,_,_,_,_ | ⟨.MapDom _,_,_⟩,_,_,_,_
  | ⟨.SetEmpty,_,_⟩,_,_,_,_ | ⟨.SetInsert _ _,_,_⟩,_,_,_,_ | ⟨.SetRemove _ _,_,_⟩,_,_,_,_
  | ⟨.SetContains _ _,_,_⟩,_,_,_,_ | ⟨.SetLen _,_,_⟩,_,_,_,_
  | ⟨.Capacity _,_,_⟩,_,_,_,_ => by simp only [mean]
theorem Agree.args (h : Agree p u M N i xs) :
    ∀ (es : List Spec) {facts v}, Scope p i xs facts v → scanArgs p u i facts es = true →
      @means M p v es = @means N p v es
  | [],_,_,_,_ => by simp only [means]
  | a::rest,_,_,s,ok => by
    simp only [scanArgs,Bool.and_eq_true] at ok
    simp only [means,h.body a s ok.1,h.args rest s ok.2]
theorem Agree.arms (h : Agree p u M N i xs) :
    ∀ (as : List SpecArm) {armed v}, Scope p i xs (clear armed) v → ∀ (ty on : Ty) (d : Image),
      scanArms p u i armed as = true → @meanArms M p v ty on d as = @meanArms N p v ty on d as
  | [],_,_,_,_,_,_,_ => by simp only [meanArms]
  | ⟨pat,a⟩::rest,_,_,s,ty,on,d,ok => by
    simp only [scanArms,Bool.and_eq_true] at ok
    simp only [meanArms,h.body a s ok.1,h.body a (s.pattern on d pat) ok.1,h.arms rest s ty on d ok.2]
theorem Agree.spread (h : Agree p u M N i xs) :
    ∀ (bs : List Binder) {armed v}, Scope p i xs (clear armed) v → ∀ {K L : View → Prop},
      scanBounds p u i armed bs = true →
      (∀ w, Scope p i xs (clear armed) w → (K w ↔ L w)) →
      (@Goal.spread M p bs v K ↔ @Goal.spread N p bs v L)
  | [],_,_,s,_,_,_,same => by simp only [Goal.spread]; exact same _ s
  | ⟨k,_,_,some (lo,hi)⟩::bs,_,_,s,_,_,ok,same => by
    simp only [scanBounds,Bool.and_eq_true] at ok
    simp only [Goal.spread,h.body lo s ok.1.1,h.body hi s ok.1.2]
    exact forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ =>
      h.spread bs (s.enter k (.int n)) ok.2 same
  | ⟨k,_,_,none⟩::bs,_,_,s,_,_,ok,same => by
    simp only [scanBounds] at ok
    simp only [Goal.spread]
    exact forall_congr' fun d => imp_congr_right fun _ => h.spread bs (s.enter k d) ok same
theorem Agree.found (h : Agree p u M N i xs) :
    ∀ (bs : List Binder) {armed v}, Scope p i xs (clear armed) v → ∀ {K L : View → Prop},
      scanBounds p u i armed bs = true →
      (∀ w, Scope p i xs (clear armed) w → (K w ↔ L w)) →
      (@Goal.found M p bs v K ↔ @Goal.found N p bs v L)
  | [],_,_,s,_,_,_,same => by simp only [Goal.found]; exact same _ s
  | ⟨k,_,_,some (lo,hi)⟩::bs,_,_,s,_,_,ok,same => by
    simp only [scanBounds,Bool.and_eq_true] at ok
    simp only [Goal.found,h.body lo s ok.1.1,h.body hi s ok.1.2]
    exact exists_congr fun n => and_congr_right fun _ => and_congr_right fun _ =>
      h.found bs (s.enter k (.int n)) ok.2 same
  | ⟨k,_,_,none⟩::bs,_,_,s,_,_,ok,same => by
    simp only [scanBounds] at ok
    simp only [Goal.found]
    exact exists_congr fun d => and_congr_right fun _ => h.found bs (s.enter k d) ok same
end

theorem controlled (ok : check p u = true) : Controlled p u := by
  intro i g hit xs M N h
  exact h.body _ (Scope.root hit xs) (atFn ok hit).2

theorem interpreted (ok : check p u = true) :
    Follows p (model p u) ∧ ∀ M N, Follows p M → Follows p N → ∀ i xs, i < p.specFns.length →
    @Meaning.value M i xs = @Meaning.value N i xs ∧ @Meaning.truth M i xs = @Meaning.truth N i xs :=
  ⟨follows (controlled ok),fun _ _ => unique (controlled ok)⟩

theorem independent {a b : Scheme} (left : check p a = true) (right : check p b = true)
    (idx : i < p.specFns.length) (xs : List Image) :
    @Meaning.value (model p a) i xs = @Meaning.value (model p b) i xs ∧
    @Meaning.truth (model p a) i xs = @Meaning.truth (model p b) i xs :=
  (interpreted left).2 _ _ (interpreted left).1 (interpreted right).1 i xs idx

#print axioms Agree.body
#print axioms controlled
#print axioms interpreted
#print axioms independent
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
