import CoreVCCallStep

/-! Lift the existing straight-line refinements to the enlarged block
language. Both arms can contain calls and each has its own declaration
positions. A call result cannot escape its guard without a valid join. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {ds : Schema.Program} {ranks : Rank} {i : Nat} {run : Runner}
  {f : Schema.Func} {p u : Cursor} {n site : Nat} {l r q : Report}
  {e : Expr} {v : Term} {a b : List Schema.Stmt}

def verifies (ds : Schema.Program) (ranks : Rank) (i : Nat) (run : Runner)
    (f : Schema.Func) (n : Nat) :=
  ∀ {code : List Schema.Stmt} {p : Cursor} {q : Report},
    generate ds ranks i f n code p = some q →
    Refines f n (fun m => execute run f m code) p q

def operation (run : Runner) (f : Schema.Func) (op : Sum Action Site) : Run :=
  fun m => step run f (execute run f m) op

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
    (left : Refines f n (fun m => execute run f m a) (p.learn [.eq v (.bool true)]) l)
    (right : Refines f n (fun m => execute run f m b)
      ⟨(p.learn [.eq v (.bool false)]).path,l.out.supply⟩ r)
    (done : merge (layout f) p.path (.eq v (.bool true)) (.eq v (.bool false))
      l.out r.out = some u) :
    Refines f n (operation run f (.inl (.branch e a b))) p ⟨u,l.goals ++ r.goals⟩ := by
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
  · intro s ρ sc valid frame real
    obtain ⟨sv,h⟩ := source sc read
    obtain ⟨lg,rg⟩ := valid_parts valid
    have hx := h real
    have bit := plain_fit frame ok hx
    have lc := guard_scope (bit := true) sc sv
    have rc := guard_scope (bit := false) sc sv
    have selected :
        ∃ t σ, (∀ m, n ≤ m → operation run f (.inl (.branch e a b)) m s = some t) ∧
          Frame f t ∧ Preserves f s t ∧ PrefixValues p.path ρ σ ∧
          ((yes.holds σ ∧ ¬ no.holds σ ∧ Realizes l.out.path t σ) ∨
           (no.holds σ ∧ ¬ yes.holds σ ∧ Realizes r.out.path t σ)) := by
      rcases bit with zero | one
      · have rcLive := guard_live (bit := false) (v := v) real zero
        obtain ⟨t,σ,run,fit,keep,live,same⟩ := right.safe rc rg frame rcLive
        have still : v.val σ = 0 := (sv.stable same).symm.trans zero
        refine ⟨t,σ,?_,fit,keep,same,.inr ⟨?_,?_,live⟩⟩
        · intro m le
          simp [operation,step,perform,hx,zero,guard,run m le]
        · simp [no,Term.holds,Term.val,still]
        · simp [yes,Term.holds,Term.val,still]
      · have lcLive := guard_live (bit := true) (v := v) real one
        obtain ⟨t,σ,run,fit,keep,live,same⟩ := left.safe lc lg frame lcLive
        have still : v.val σ = 1 := (sv.stable same).symm.trans one
        refine ⟨t,σ,?_,fit,keep,same,.inl ⟨?_,?_,live⟩⟩
        · intro m le
          simp [operation,step,perform,hx,one,guard,run m le]
        · simp [yes,Term.holds,Term.val,still]
        · simp [no,Term.holds,Term.val,still]
    obtain ⟨t,σ,run,fit,keep,same,taken⟩ := selected
    obtain ⟨_,τ,final,same'⟩ := merge_carried done sc (left.scope lc) (right.scope rc)
      (guards sc).1 (guards sc).2 left.prior right.prior
      (real.stable sc same).2.1 (carried fit) taken
    exact ⟨t,τ,run,fit,keep,final,fun i lt => (same i lt).trans (same' i lt).symm⟩

theorem step_sound {op : Sum Action Site}
    (lower : Available ds ranks i run)
    (ih : verifies ds ranks i run f n)
    (done : emit ds ranks i f site (generate ds ranks i f n) p op = some q) :
    Refines f n (operation run f op) p q := by
  cases op with
  | inr c => exact invoke_sound lower done
  | inl op =>
    rw [emit] at done
    cases op with
    | write j k x c fresh =>
      exact write_sound (site := site) (i := j) (k := k) (e := x) (checked := c)
        (fresh := fresh) done
    | check e => exact check_sound (site := site) (e := e) done
    | branch e a b =>
      rw [emitAction] at done
      obtain ⟨ok,done⟩ := guard_ok done
      obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨l,left,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨r,right,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u,merged,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      exact joined ok read (ih left) (ih right) merged

theorem block_sound (lower : Available ds ranks i run) (f : Schema.Func) (n : Nat) :
    verifies ds ranks i run f n := by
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
      intro s ρ _ _ frame real
      refine ⟨s,ρ,?_,frame,fun _ _ => rfl,real,fun _ _ => rfl⟩
      intro m le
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
      intro s ρ sc valid frame real
      obtain ⟨lg,rg⟩ := valid_parts valid
      obtain ⟨t,σ,run,fit,keep,live,same⟩ := one.safe sc lg frame real
      obtain ⟨z,τ,run',fit',keep',live',same'⟩ := two.safe (one.scope sc) rg fit live
      refine ⟨z,τ,?_,fit',fun i lt => (keep' i lt).trans (keep i lt),live',?_⟩
      · intro m le
        cases m with
        | zero => omega
        | succ m =>
          have h := run m (Nat.le_of_succ_le_succ le)
          unfold operation at h
          simp only [execute,decoded,bind,Option.bind_some,h]
          exact run' m (Nat.le_of_succ_le_succ le)
      · intro i lt
        exact (same i lt).trans (same' i (Nat.lt_of_lt_of_le lt one.prior.length_le))

end Makoto.S1.CoreVC.Calls
