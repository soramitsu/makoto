import CoreVCRecStep

/-! Each reached call determines its own sufficient stack depth.
Composition takes their maximum. A branch needs stack space only for
the selected arm, though both sets of symbolic goals must hold. -/
namespace Makoto.S1.CoreVC.Calls.Rec
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {ds : Schema.Program} {ranks : Rank} {i N : Nat} {entry : State}
  {f : Schema.Func} {p u : Cursor} {n site : Nat} {l r q : Report}
  {e : Expr} {v : Term} {a b : List Schema.Stmt}

def verifies (ds : Schema.Program) (ranks : Rank) (i N : Nat) (entry : State)
    (f : Schema.Func) (n : Nat) :=
  ∀ {code : List Schema.Stmt} {p : Cursor} {q : Report},
    generate ds ranks i f n code p = some q →
    Progress f entry n (fun d m => execute (dispatch ds N d) f m code) p q

def trial (ds : Schema.Program) (N : Nat) (f : Schema.Func) (op : Sum Action Site) :
    Nat → Run := fun d => operation (dispatch ds N d) f op

private theorem guard_scope {bit : Bool} (sc : Scoped p.path)
    (sv : Within p.path.decls.length v) : Scoped (p.learn [.eq v (.bool bit)]).path := by
  apply extend sc
  intro t m
  cases List.mem_singleton.mp m
  exact ⟨sv,trivial⟩

private theorem guard_live {bit : Bool} {ρ : Env} {s : State}
    (real : Realizes p.path s ρ) (eq : v.val ρ = if bit then 1 else 0) :
    Realizes (p.learn [.eq v (.bool bit)]).path s ρ := by
  apply learn real
  intro t m
  cases List.mem_singleton.mp m
  simp [Term.holds,Term.val,eq]

private theorem joined
    (ok : plain f .flag e = true) (read : emitExpr p.path none e = some v)
    (left : Progress f entry n (fun d m => execute (dispatch ds N d) f m a) (p.learn [.eq v (.bool true)]) l)
    (right : Progress f entry n (fun d m => execute (dispatch ds N d) f m b)
      ⟨(p.learn [.eq v (.bool false)]).path,l.out.supply⟩ r)
    (done : merge (layout f) p.path (.eq v (.bool true)) (.eq v (.bool false))
      l.out r.out = some u) :
    Progress f entry n (trial ds N f (.inl (.branch e a b))) p ⟨u,l.goals ++ r.goals⟩ := by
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
        ∃ t σ h, (∀ d m, h ≤ d → n ≤ m → trial ds N f (.inl (.branch e a b)) d m s = some t) ∧
          Frame f t ∧ Preserves f s t ∧ PrefixValues p.path ρ σ ∧
          ((yes.holds σ ∧ ¬ no.holds σ ∧ Realizes l.out.path t σ) ∨
           (no.holds σ ∧ ¬ yes.holds σ ∧ Realizes r.out.path t σ)) := by
      rcases bit with zero | one
      · have rcLive := guard_live (bit := false) (v := v) real zero
        obtain ⟨t,σ,depth,run,fit,keep,live,same⟩ := right.safe rc rg frame rcLive saved
        have still : v.val σ = 0 := (sv.stable same).symm.trans zero
        refine ⟨t,σ,depth,?_,fit,keep,same,.inr ⟨?_,?_,live⟩⟩
        · intro d m enough le
          simp [trial,operation,step,perform,hx,zero,guard,run d m enough le]
        · simp [no,Term.holds,Term.val,still]
        · simp [yes,Term.holds,Term.val,still]
      · have lcLive := guard_live (bit := true) (v := v) real one
        obtain ⟨t,σ,depth,run,fit,keep,live,same⟩ := left.safe lc lg frame lcLive saved
        have still : v.val σ = 1 := (sv.stable same).symm.trans one
        refine ⟨t,σ,depth,?_,fit,keep,same,.inl ⟨?_,?_,live⟩⟩
        · intro d m enough le
          simp [trial,operation,step,perform,hx,one,guard,run d m enough le]
        · simp [yes,Term.holds,Term.val,still]
        · simp [no,Term.holds,Term.val,still]
    obtain ⟨t,σ,depth,run,fit,keep,same,taken⟩ := selected
    obtain ⟨_,τ,final,same'⟩ := merge_carried done sc (left.scope lc) (right.scope rc)
      (guards sc).1 (guards sc).2 left.prior right.prior
      (real.stable sc same).2.1 (carried fit) taken
    exact ⟨t,τ,depth,run,fit,keep,final,fun i lt => (same i lt).trans (same' i lt).symm⟩

theorem step_sound {op : Sum Action Site}
    (lower : Ready ds ranks i N f entry)
    (ih : verifies ds ranks i N entry f n)
    (done : emit ds ranks i f site (generate ds ranks i f n) p op = some q) :
    Progress f entry n (trial ds N f op) p q := by
  cases op with
  | inr c => exact invoke_sound lower done
  | inl op =>
    rw [emit] at done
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
    verifies ds ranks i N entry f n := by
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
      have one := step_sound lower ih first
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
          unfold trial operation at h
          simp only [execute,decoded,bind,Option.bind_some,h]
          exact run' d m (Nat.le_trans (Nat.le_max_right _ _) enough) (Nat.le_of_succ_le_succ le)
      · intro i lt
        exact (same i lt).trans (same' i (Nat.lt_of_lt_of_le lt one.prior.length_le))

end Makoto.S1.CoreVC.Calls.Rec
