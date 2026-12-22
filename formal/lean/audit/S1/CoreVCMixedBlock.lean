import CoreVCMixedCycle
import CoreVCMixedStable

/-! Reuse the recursive call rule, including its argument and postcondition
lemmas, with the combined interpreter. Both the entry frame and the
retained valuations are needed when a call occurs inside a loop. -/
namespace Makoto.S1.CoreVC.Calls.Mixed
open Bridge Bridge.Emit
open Rec (Progress Smaller decreaseAt descent lift)
open Loop (guard_scope guard_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {ds : Schema.Program} {ranks0 : Rank} {i n N site : Nat} {c : Site}
    {entry : State} {f : Schema.Func} {p : Cursor} {q : Report}

theorem invoke_sound (lower : Ready ds ranks0 i N f entry)
    (done : Rec.invoke ds ranks0 i f p site c = some q) :
    Progress f entry n (fun d _ => call (dispatch ds N d) f c) p q := by
  rw [Rec.invoke] at done
  obtain ⟨⟨less,index,nonentry⟩,done⟩ := guard_ok done
  obtain ⟨g,atFn,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨b,read,done⟩ := Option.bind_eq_some_iff.mp done
  cases ret : b.ret with
  | flag => rw [ret] at done; contradiction
  | num ty =>
    rw [ret] at done
    obtain ⟨⟨len,dst,_,dest⟩,done⟩ := guard_ok done
    obtain ⟨d,_,done⟩ := Option.bind_eq_some_iff.mp done
    cases orig : d.origin with
    | Source => rw [orig] at done; contradiction
    | Temp temp =>
      rw [orig] at done
      obtain ⟨es,ok,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨xs,args,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨pre,req,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨decr,extraGoal,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨post,ens,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      refine ⟨List.prefix_append _ _,?_,?_⟩
      · intro sc
        apply after_scope sc
        refine (contract (out := none) (subst_scope sc args (by simp)) ?_ ens).1
        intro t eq
        cases eq
        change p.path.decls.length < (p.path.decls ++ [resultDecl site]).length
        simp
      · intro s ρ sc valid frame live same
        obtain ⟨initially,decreasing⟩ := valid_parts valid
        obtain ⟨vs,values,arity,fit,actual⟩ := admitted_args ok args sc frame live
        have count := arity.trans len
        have sub := subst_scope sc args (Nat.le_refl _)
        have hold := requires_hold initially live
        have pos := (contract (r := none) (out := none) sub (fun _ h => nomatch h) req).2
          actual (fun _ h => nomatch h)
        have accessible : ranks0 c.target < ranks0 i ∨ (c.target = i ∧ Smaller f (initial vs) entry) := by
          rcases less with small | eq
          · exact .inl small
          · rw [decreaseAt,if_pos eq] at extraGoal
            exact .inr ⟨eq,descent extraGoal decreasing sc live same sub actual⟩
        obtain ⟨t,x,depth,returned,answer⟩ :=
          lower accessible index nonentry atFn read ⟨count,fit,pos.mpr hold⟩
        have range : (Scalar.num ty).fits x := ret ▸ answer.2.1
        obtain ⟨σ,real,same⟩ :=
          after_return (dst := c.dst)
            (name := spelling (p.supply.version c.dst) (sourceOrigin d))
            ret count ens sc live sub actual answer
        refine ⟨_,σ,depth,?_,frame_set frame dest range,?_,real,same⟩
        · intro d m le _
          have success := (stable ds (Nat.le_refl N) le).1 returned
          simp [call,values,success,dest,guard,range]
        · intro j hj
          exact if_neg (by omega : j ≠ c.dst)

section
variable {ranks : Rank} {u : Cursor} {l r : Report}
  {e : Expr} {v : Term} {a b : List Schema.Stmt}

def trial (ds : Schema.Program) (N : Nat) (f : Schema.Func) (op : Op) :
    Nat → Run := fun d m =>
  let run := dispatch ds N d
  performOp run f d (execute run f d m) op

private theorem joined
    (ok : plain f .flag e = true) (read : emitExpr p.path none e = some v)
    (left : Progress f entry n (fun d m => execute (dispatch ds N d) f d m a) (p.learn [.eq v (.bool true)]) l)
    (right : Progress f entry n (fun d m => execute (dispatch ds N d) f d m b)
      ⟨(p.learn [.eq v (.bool false)]).path,l.out.supply⟩ r)
    (done : merge (layout f) p.path (.eq v (.bool true)) (.eq v (.bool false))
      l.out r.out = some u) :
    Progress f entry n (trial ds N f (.basic (.inl (.branch e a b)))) p ⟨u,l.goals ++ r.goals⟩ := by
  let yes := Term.eq v (.bool true)
  let no := Term.eq v (.bool false)
  have guards (sc : Scoped p.path) : Within p.path.decls.length yes ∧
      Within p.path.decls.length no :=
    ⟨⟨(source sc read).1,trivial⟩,⟨(source sc read).1,trivial⟩⟩
  refine ⟨merge_prefix done left.prior,?_,?_⟩
  · intro sc
    have sv := (source sc read).1
    exact merge_scoped done sc (left.scope (guard_scope sc sv)) (right.scope (guard_scope sc sv))
      (guards sc).1 (guards sc).2 left.prior right.prior
  · intro s ρ sc valid frame real saved
    obtain ⟨sv,h⟩ := source sc read
    obtain ⟨lg,rg⟩ := valid_parts valid
    have hx := h real
    have bit := plain_fit frame ok hx
    have lc := guard_scope (bit := true) sc sv
    have rc := guard_scope (bit := false) sc sv
    have selected :
        ∃ t σ h, (∀ d m, h ≤ d → n ≤ m → trial ds N f (.basic (.inl (.branch e a b))) d m s = some t) ∧
          Frame f t ∧ Preserves f s t ∧ PrefixValues p.path ρ σ ∧
          ((yes.holds σ ∧ ¬ no.holds σ ∧ Realizes l.out.path t σ) ∨
           (no.holds σ ∧ ¬ yes.holds σ ∧ Realizes r.out.path t σ)) := by
      rcases bit with zero | one
      · have rcLive := guard_live (bit := false) (v := v) real zero
        obtain ⟨t,σ,depth,run,fit,keep,live,same⟩ := right.safe rc rg frame rcLive saved
        have still : v.val σ = 0 := (sv.stable same).symm.trans zero
        refine ⟨t,σ,depth,?_,fit,keep,same,.inr ⟨?_,?_,live⟩⟩
        · intro d m enough le
          simp [trial,performOp,step,perform,hx,zero,guard,run d m enough le]
        · simp [no,Term.holds,Term.val,still]
        · simp [yes,Term.holds,Term.val,still]
      · have lcLive := guard_live (bit := true) (v := v) real one
        obtain ⟨t,σ,depth,run,fit,keep,live,same⟩ := left.safe lc lg frame lcLive saved
        have still : v.val σ = 1 := (sv.stable same).symm.trans one
        refine ⟨t,σ,depth,?_,fit,keep,same,.inl ⟨?_,?_,live⟩⟩
        · intro d m enough le
          simp [trial,performOp,step,perform,hx,one,guard,run d m enough le]
        · simp [yes,Term.holds,Term.val,still]
        · simp [no,Term.holds,Term.val,still]
    obtain ⟨t,σ,depth,run,fit,keep,same,taken⟩ := selected
    obtain ⟨_,τ,final,same'⟩ := merge_carried done sc (left.scope lc) (right.scope rc)
      (guards sc).1 (guards sc).2 left.prior right.prior
      (real.stable sc same).2.1 (carried fit) taken
    exact ⟨t,τ,depth,run,fit,keep,final,fun i lt => (same i lt).trans (same' i lt).symm⟩

private theorem basic_sound {op : Sum Action Site}
    (lower : Ready ds ranks i N f entry)
    (ih : Verifies ds ranks i N entry f n)
    (done : Rec.emit ds ranks i f site (generate ds ranks i f n) p op = some q) :
    Progress f entry n (trial ds N f (.basic op)) p q := by
  cases op with
  | inr c => exact invoke_sound lower done
  | inl op =>
    rw [Rec.emit] at done
    cases op with
    | write j k x c fresh =>
      exact lift (write_sound (n := n) (site := site) (i := j) (k := k) (e := x) (checked := c)
        (fresh := fresh) done)
    | check e => exact lift (check_sound (n := n) (site := site) (e := e) done)
    | branch e a b =>
      rw [emitAction] at done
      obtain ⟨ok,done⟩ := guard_ok done
      obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨l,left,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨r,right,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u,merged,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      exact joined ok read (ih left) (ih right) merged

theorem block_sound (lower : Ready ds ranks i N f entry) (n : Nat) :
    Verifies ds ranks i N entry f n := by
  induction n with
  | zero =>
    intro code p q done
    contradiction
  | succ n ih =>
    intro code p q done
    cases code with
    | nil =>
      cases done
      refine ⟨List.prefix_refl _,id,?_⟩
      intro s ρ _ _ frame real saved
      refine ⟨s,ρ,0,?_,frame,fun _ _ => rfl,real,fun _ _ => rfl⟩
      intro d m enough le
      cases m with
      | zero => omega
      | succ => rfl
    | cons a rest =>
      rw [generate] at done
      obtain ⟨op,decoded,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u,first,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨w,later,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      have one : Progress f entry n (trial ds N f op) p u := by
        cases op with
        | basic a => exact basic_sound lower ih first
        | cycle c => exact cycle_sound ih first
      have two := ih later
      refine ⟨one.prior.trans two.prior,fun sc => two.scope (one.scope sc),?_⟩
      intro s ρ sc valid frame real saved
      obtain ⟨lg,rg⟩ := valid_parts valid
      obtain ⟨t,σ,depth,run,fit,keep,live,same⟩ := one.safe sc lg frame real saved
      obtain ⟨z,τ,depth',run',fit',keep',live',same'⟩ := two.safe (one.scope sc) rg fit live
        (fun i h => (keep i h).trans (saved i h))
      refine ⟨z,τ,max depth depth',?_,fit',fun i lt => (keep' i lt).trans (keep i lt),live',?_⟩
      · intro d m enough le
        cases m with
        | zero => omega
        | succ m =>
          have h := run d m (Nat.le_trans (Nat.le_max_left _ _) enough) (Nat.le_of_succ_le_succ le)
          unfold trial at h
          simp only [execute,decoded,bind,Option.bind_some,h]
          exact run' d m (Nat.le_trans (Nat.le_max_right _ _) enough) (Nat.le_of_succ_le_succ le)
      · intro i lt
        exact (same i lt).trans (same' i (Nat.lt_of_lt_of_le lt one.prior.length_le))

end

#print axioms invoke_sound
#print axioms block_sound
end Makoto.S1.CoreVC.Calls.Mixed
