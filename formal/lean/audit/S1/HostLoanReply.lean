import HostLoanInput

/-! A read-only local call. Its symbolic inputs may include checked
    subranges. Only the returned value changes the caller's locals. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g : Func} {s : Store}
  {σ : Sym} {ρ : Valuation} {ℓ : Nat → Nat} {n dst site : Nat}
  {entry : List (Option Term)} {vers : List Nat} {o : Out}
  {ts : List Term} {vs : List Value} {args : List Arg}

theorem loanReply
    (state : Holds p f ℓ ρ σ s) (old : σ.low n = true)
    (ok : replyUsing p f entry (some ts) site n vers σ (some dst) g args [] = some o)
    (sound : Sound p true o.goals)
    (ro : ∀ l, exclusive g l = false) (noMut : muts 0 args = []) (steady : valued args = [])
    (within : Within p g vs) (width : ts.length = vs.length)
    (shown : ∀ (i : Nat) (t : Term) (v : Value), ts[i]? = some t → vs[i]? = some v → t.val p ρ = image v ∧ t.low n = true) :
    Requires p g vs ∧ ∀ v r u, Static.Has p false g.ret v → Promises p g vs r v →
      Delivered [] s r (some dst) v u → typed p f u = true →
      ∃ τ ρ', o.next = some τ ∧ Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ u := by
  simp only [replyUsing,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.exists,Static.guarded] at ok
  obtain ⟨_,_,asks,demand,down,_,last,rs,ws,result,xs,hs,after,finals',more,facts,first,cur,made,
    _,_,ys,vers',_,eqs,equal,rfl⟩ := ok
  rcases outcomeCases result with ⟨bad,_⟩ | ⟨l,d,eq,decl,ty,plain,rfl,rfl,wf'⟩
  · contradiction
  cases eq
  rw [noMut] at finals' made
  rw [steady] at made
  simp only [finalVars,writeBacks,Sym.moved,Option.some.injEq,Prod.mk.injEq] at finals' made
  obtain ⟨rfl,rfl,rfl⟩ := finals'
  obtain ⟨rfl,rfl⟩ := made
  let ans := Term.var (.free n g.ret)
  let next := Term.var (.free (n+1) g.ret)
  have names : eqs = [next.eq ans] := by
    simp [List.mapM_cons,renamed,decl,ty] at equal
    exact equal.symm
  subst eqs
  have shownNow := showsArgs width fun i a v one two => (shown i a v one two).1
  refine ⟨⟨within,demanded demand sound.left state
      ⟨shownNow,shownNow,by simp,fun i t eq => by simp at eq⟩⟩,?_⟩
  intro v r u value post given shape
  obtain ⟨views,w,restored,delivered⟩ := given
  change some s = some w at restored
  cases restored
  obtain ⟨z,write,same⟩ := delivered
  let ρ' := ρ.fill n [(g.ret,image v),(g.ret,image v)]
  have agree : Agree n ρ ρ' := .fill
  have replyVal : ans.val p ρ' = image v := fillAt (j := 0) rfl
  have nextVal : next.val p ρ' = image v := fillAt (j := 1) rfl
  have fit := fitting wf' (Static.widen value) (Static.hasLive value) (imageSees value) (noSlice plain)
  have fine : Typed p ρ' := by
    refine state.fine.fill fun x inside => ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at inside
    subst x
    exact fit.loose
  have prior := state.move old agree fine
  have shownAfter : ∀ l a, (ts.map some)[l]? = some (some a) → a.val p ρ' = Goal.inputs vs l := by
    refine showsArgs width fun i a x one two => ?_
    obtain ⟨read,low⟩ := shown i a x one two
    exact (Term.sameVal low agree).symm.trans read
  have learned : ∀ h ∈ more, h.holds p ρ' := by
    refine granted facts (w := ⟨finals g (Goal.inputs vs) r,Goal.inputs vs,image v,fun _ => .unit⟩)
      ⟨?_,shownAfter,?_,fun i t eq => by simp at eq⟩ post
    · intro l a at'
      simp only [finals,ro,Bool.false_eq_true,if_false]
      exact shownAfter l a at'
    · intro t eq
      simp at eq
      subst t
      exact replyVal
  refine ⟨_,ρ',rfl,agree,fine,fun x inside => ?_,fun l x at' => ?_,shape,fun l x c ty' at' idx sl => ?_⟩
  · simp only [List.mem_append,List.mem_singleton,List.not_mem_nil] at inside
    rcases inside with (before | (wf | absent) | post') | eq
    · exact prior.facts _ before
    · exact wfHolds wf' rfl (by rw [show (Term.var (.free n g.ret)).val p ρ' = _ from replyVal]; exact fit) x wf
    · contradiction
    · exact learned x post'
    · rw [eq,Term.holdsEq,nextVal,replyVal]
  · simp only [List.nil_append,List.map_cons,List.map_nil,List.mergeSort_singleton] at at'
    rcases installedAt at' with ⟨inside,named⟩ | ⟨far,at'⟩
    · have e := List.mem_singleton.mp inside
      subst l
      have ex : x = next := by simpa [renamed,decl,ty,next,eq_comm] using named
      rw [ex,nextVal]
      exact ⟨d,v,decl,by rw [same]; exact Static.slotEq write,by rw [ty]; exact fit,imageSees value⟩
    · obtain ⟨c,y,loc,slot,fit',seen⟩ := prior.sim l x at'
      exact ⟨c,y,loc,by rw [same,Static.slotNe write (by simpa using far)]; exact slot,fit',seen⟩
  · simp only [List.nil_append,List.map_cons,List.map_nil,List.mergeSort_singleton] at at'
    rcases installedAt at' with ⟨inside,_⟩ | ⟨_,at'⟩
    · have e := List.mem_singleton.mp inside
      subst l
      rw [decl] at idx
      cases idx
      rw [← ty,sl] at plain
      contradiction
    · exact prior.long _ _ _ _ at' idx sl

#print axioms loanReply
end Makoto.S1.Raw.Full.HostQuestions
