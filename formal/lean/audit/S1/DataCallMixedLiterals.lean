import DataCallMixedRule

/-! A constant byte array can be borrowed beside caller loans. Look at
    the actual value list at an arbitrary position and the two distinct
    return lists to identify the immutable argument. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Mixed.Literals
open Schema Goal Static
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {f g : Func} {s t : Store} {e : Nat → Bool} {k j i : Nat}
  {xs : List Arg} {ps : List Param} {vs : List Value} {looks : Loans} {back : Targets}

theorem actual (ran : lend p e s k ps xs = some (vs,looks,back,t))
    (idx : xs[j]? = some (.Const i)) :
    ∃ q bs, ps[j]? = some q ∧ q.mode = .Ref ∧ Constant.bytes p i = some bs ∧
      vs[j]? = some (Constant.value bs) ∧ (k+j,none) ∈ looks := by
  induction ps generalizing s xs k j vs looks back with
  | nil =>
    cases xs with
    | nil => simp at idx
    | cons => simp [lend] at ran
  | cons q ps ih =>
    cases xs with
    | nil => simp at idx
    | cons a xs =>
      simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ran
      obtain ⟨v,x,y,r,first,vals,shared,targets,_,next,rfl,rfl,rfl,rfl⟩ := ran
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at idx
        subst a
        cases mode : q.mode <;> rw [mode] at first <;> try contradiction
        simp only [pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at first
        obtain ⟨_,_,bs,read,rfl,rfl,_,_⟩ := first
        exact ⟨q,bs,rfl,mode,read,rfl,by simp⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at idx
        obtain ⟨d,bs,atD,mode,read,value,view⟩ := ih next idx
        exact ⟨d,bs,atD,mode,read,value,List.mem_append.mpr (.inr (by
          rw [show k+j.succ = k+1+j by omega]; exact view))⟩

theorem atMode {q : Param} {m : ParamMode} (idx : ps[j]? = some q) :
    k+j ∈ params m k ps ↔ q.mode = m := by
  induction ps generalizing k j with
  | nil => simp at idx
  | cons a ps ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at idx
      subst a
      have lower : ∀ (us : List Param) r, k < r → k ∉ params m r us := by
        intro us
        induction us with
        | nil => simp [params]
        | cons u us more =>
          intro r lt
          have ne : k ≠ r := by omega
          have rest := more (r+1) (by omega)
          unfold params
          split <;> simp [ne,rest]
      have none := lower ps (k+1) (by omega)
      by_cases eq : q.mode = m <;> simp [params,eq,none]
    | succ j =>
      simp only [List.getElem?_cons_succ] at idx
      rw [show k+j.succ = k+1+j by omega]
      have ne : k+1+j ≠ k := by omega
      unfold params
      split <;> simp [ne,ih (k := k+1) idx]

variable {st z : St} {dst : Option Nat} {fid : Nat}

theorem prepared (caller : Closed p f) (decl : declared p g = true)
    (model : Models p f st s) (fn : p.fns[fid]? = some g)
    (quiet : gentle f (.Call dst (.Fn fid) xs []) = true)
    (accepted : callee rule p f st dst fid xs [] = some z)
    (silent : Scan.needed g xs = false) (idx : xs[j]? = some (.Const i)) :
    ∃ vs looks back t bs u,
      lend p (elems p g) s 0 g.params xs = some (vs,looks,back,t) ∧
      Constant.bytes p i = some bs ∧ vs[j]? = some (Constant.value bs) ∧
      Has p false (.Slice (.Int .U8)) (Constant.value bs) ∧
      (Constant.value bs).owners = [] ∧ (j,none) ∈ looks ∧ j ∉ back.map (·.1) ∧
      deliver p f u dst g.ret xs = some z ∧
      ∀ outs, Returns p g (sizes vs) back outs →
        ∃ w, restore (viewsOf f) outs t = some w ∧ Models p f u w ∧ Fixed p f t w := by
  simp only [callee,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at accepted
  obtain ⟨_,_,u,loan,bound⟩ := accepted
  obtain ⟨_,calleeClosed,framed⟩ := declaredParts decl
  obtain ⟨vs,looks,back,t,ran,_,_,keys,_,_,restored⟩ :=
    Mixed.lends.ok caller calleeClosed model framed loan (quietArgs quiet).2
      (by intro yes; rw [silent] at yes; contradiction)
  obtain ⟨q,bs,atQ,mode,read,value,view⟩ := actual ran idx
  refine ⟨vs,looks,back,t,bs,u,ran,read,value,Constant.typed read,Constant.owners _,
    by simpa using view,?_,bound,restored⟩
  rw [keys]
  have iff := atMode (k := 0) (m := .RefMut) atQ
  simpa [mutsOf,mode] using iff

#print axioms actual
#print axioms atMode
#print axioms prepared
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Mixed.Literals
