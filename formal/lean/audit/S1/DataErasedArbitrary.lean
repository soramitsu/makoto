import DataGoalAll

/-! Opening the binders of an erased universal assertion. Each choice of
    values for the binders extends the valuation at fresh free variables.
    Endpoints may depend on earlier binders, as may the supplied proof. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Universal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

abbrev Check := Env → Scope → Option (List Obligation)

def fresh (E : Env) (S : Scope) : Bool :=
  let n := S.base + S.opened.length
  E.cur.all (·.all (·.low n)) && E.old.all (·.all (·.low n)) &&
    E.result.all (·.low n) && E.bound.all (·.2.low n) && S.facts.all (·.low n)

def opened (p : Program) (σ : Sym) (site : Nat) (finish : Check) :
    List Binder → Check
  | [],E,S => finish E S
  | ⟨i,name,_,some (lo,hi)⟩::bs,E,S => do
    guard (fresh E S)
    let a ← defined p E S lo
    let b ← defined p E S hi
    let x ← render p E false lo
    let y ← render p E false hi
    let n := S.base + S.opened.length
    guard (x.low n && y.low n)
    let v := S.next .MathInt
    let range := (x.le v).and (v.lt y)
    let more ← opened p σ site finish bs (E.bind i v) (S.open i name .MathInt [range])
    return σ.duties (some site) (a ++ b) ++ more
  | ⟨i,name,ty,none⟩::bs,E,S => do
    guard (fresh E S)
    let v := S.next ty
    let ws ← wf p ty v
    opened p σ site finish bs (E.bind i v) (S.open i name ty ws)

variable [Meaning] {p : Program} {ρ : Valuation} {E : Env} {S : Scope} {v : View}
    {σ : Sym} {site : Nat} {total : Bool} {ty : Ty} {d : Image} {i : Nat} {name : String}

structure Ready (p : Program) (ρ : Valuation) (E : Env) (S : Scope) (v : View) : Prop where
  shown : Shows p ρ E v
  fine : Typed p ρ
  facts : ∀ t ∈ S.facts, t.holds p ρ

abbrev assign (ρ : Valuation) (S : Scope) (ty : Ty) (d : Image) :=
  ρ.with (.free (S.base + S.opened.length) ty) d

theorem Ready.extend (h : Ready p ρ E S v) (new : fresh E S = true)
    (fit : Fit p false ty d) {ws : List Term} (ok : ∀ t ∈ ws, t.holds p (assign ρ S ty d)) :
    Ready p (assign ρ S ty d) (E.bind i (S.next ty)) (S.open i name ty ws) (v.bind i d) := by
  simp only [fresh,Bool.and_eq_true,List.all_eq_true] at new
  obtain ⟨⟨⟨⟨one,two⟩,three⟩,four⟩,prior⟩ := new
  have agree : Agree (S.base + S.opened.length) ρ (assign ρ S ty d) := Agree.refl.fresh (Nat.le_refl _)
  have same : ∀ {t : Term}, t.low (S.base + S.opened.length) = true →
      t.val p (assign ρ S ty d) = t.val p ρ := fun low => Term.sameVal low agree.symm
  have keep : Shows p (assign ρ S ty d) E v := by
    refine ⟨fun l t at' => ?_,fun l t at' => ?_,fun t eq => ?_,fun j t eq => ?_⟩
    · rw [same (by simpa using one _ (List.mem_of_getElem? at'))]; exact h.shown.cur l t at'
    · rw [same (by simpa using two _ (List.mem_of_getElem? at'))]; exact h.shown.old l t at'
    · rw [same (by simpa [eq] using three)]; exact h.shown.result t eq
    · have mem : (j,t) ∈ E.bound := by
        revert eq
        induction E.bound with
        | nil => simp
        | cons y ys ih =>
          obtain ⟨k,u⟩ := y
          simp only [List.lookup_cons]
          split
          · rename_i e; intro eq; cases eq; rw [show j = k by simpa using e]; exact .head _
          · intro eq; exact .tail _ (ih eq)
      rw [same (four _ mem)]; exact h.shown.bound j t eq
  refine ⟨?_,h.fine.with fit,?_⟩
  · have bound := keep.bind (a := S.next ty) i
    rw [Scope.next,Term.valVar,assign,Valuation.same] at bound
    exact bound
  · intro t mem
    rcases List.mem_append.mp mem with before|after
    · exact (Term.sameHolds (prior t before) agree).mp (h.facts t before)
    · exact ok t after

def Concludes (p : Program) (total : Bool) (finish : Check) (K : View → Prop) :=
  ∀ {ρ E S v gs}, Ready p ρ E S v → finish E S = some gs → Sound p total gs → K v

theorem universal {finish : Check} {K : View → Prop} (body : Concludes p total finish K)
    (bs : List Binder) : Concludes p total (opened p σ site finish bs) (fun v => spread p bs v K) := by
  induction bs with
  | nil =>
    intro ρ E S v gs h ok sound
    exact body h ok sound
  | cons b bs ih =>
    intro ρ E S v gs h ok sound
    obtain ⟨j,label,t,range⟩ := b
    cases range with
    | none =>
      simp only [opened,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
      obtain ⟨_,new,ws,cond,rest⟩ := ok
      simp only [spread]
      intro d fit
      have yes := wfHolds (ρ := assign ρ S t d) cond (by simp [Scope.next,Term.only])
        (by simpa [assign,Scope.next] using fit)
      exact ih (h.extend new fit.loose yes) rest sound
    | some ends =>
      obtain ⟨lo,hi⟩ := ends
      simp only [opened,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
        Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,new,_,_,_,_,x,low,y,high,_,⟨sx,sy⟩,_,rest,rfl⟩ := ok
      simp only [spread]
      intro n left right
      have a : x.val p ρ = _ := renders lo h.shown low
      have b : y.val p ρ = _ := renders hi h.shown high
      have agree : Agree (S.base + S.opened.length) ρ (assign ρ S .MathInt (.int n)) :=
        Agree.refl.fresh (Nat.le_refl _)
      have valid : ((x.le (S.next .MathInt)).and ((S.next .MathInt).lt y)).holds p
          (assign ρ S .MathInt (.int n)) := by
        rw [Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.sameVal sx agree.symm,
          Term.sameVal sy agree.symm,a,b,Scope.next,Term.valVar,assign,Valuation.same,Image.numInt]
        exact ⟨left,right⟩
      exact ih (h.extend new (d := .int n) .math (ws := [_]) (by simpa using valid)) rest sound.right

#print axioms Ready.extend
#print axioms universal
end Makoto.S1.Raw.Full.Goal.Erased.Universal
