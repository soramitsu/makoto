import MutEdges

/-! The cut refreshes every live destination written by the head or body,
including through loans. Each exit retains the resulting frame while the
stack routes the exit and its saved variant to the right loop. -/
namespace Makoto.S1.Mutable
open Bridge Emit
open Extended (Stack Target Engine Reach Ready Paths FitsStack Descent roundAt
  fall_prior fall_descent exit_raised exit_scope exit_sound outward localExits outer_mem local_mem)

def touched (a b : Cmd) (i : Nat) := a.mark i || b.mark i

def iterate (f : Fn) (site : Nat) (test : Arg) (qs rank : List Formula)
    (mark : Nat → Bool) (head body : Engine) : Engine := fun k p => do
  let ts ← qs.mapM (expr p.path.vars none)
  let start := bundle p f.base site "invariant_entry" ts true
  let cut ← cutBy f.base ⟨p.path,start.supply⟩ mark
  let assumptions ← qs.mapM (expr cut.path.vars none)
  let before ← rank.mapM (expr cut.path.vars none)
  roundAt f.base site test head body ⟨qs,rank,before⟩ k (cut.learn assumptions)

variable {a b : Cmd} {f : Fn} {p : Cursor} {s t old : State} {entry : Scope}
    {ds : Table} {id site : Nat} {test : Arg} {qs rank : List Formula}
    {k : Stack} {r : Paths} {fr : Target} {ρ σ : Env} {eh eb : Engine}

theorem left_frame (h : Emit.Frame f.base a.mark s t) (b : Cmd) :
    Emit.Frame f.base (touched a b) s t :=
  ⟨fun i diff => Bool.or_eq_true_iff.mpr (.inl (h.1 i diff)),h.2⟩

theorem right_frame (a : Cmd) (h : Emit.Frame f.base b.mark s t) :
    Emit.Frame f.base (touched a b) s t :=
  ⟨fun i diff => Bool.or_eq_true_iff.mpr (.inr (h.1 i diff)),h.2⟩

theorem guard_context {ρ : Env} {v : Term} {flag : Bool}
    (ctx : Context f old entry p s ρ) (arg : argument p.path test = some v)
    (yes : read s test = if flag then 1 else 0) :
    Context f old entry (p.learn [.eq v (.bool flag)]) s ρ :=
  ⟨ctx.frame,guard_scoped ctx.scope (argument_scoped ctx.scope arg),
    Total.guarded ctx.real arg yes,ctx.saved,ctx.bound⟩

private def RoundEdge (f : Fn) (old : State) (p : Path) (ρ : Env) (k : Stack)
    (fr : Target) (r : Paths) : Post State Int := fun t x =>
  if back x then Descent (fr :: k) 0 t ρ
  else Edge f old p ρ k r t (unwind x)

private theorem route {x : Flow Int} {edges : Paths} {h : Path}
    (neq : x ≠ .next) (fits : FitsStack (fr :: k) p.path)
    (large : p.path.decls.length ≤ h.decls.length)
    (same : ∀ i, i < p.path.decls.length → ρ i = σ i)
    (inc : ∀ e ∈ outward edges.breaks, e ∈ r.breaks)
    (exit : ∀ q τ, (0,q) ∈ edges.breaks → Realizes q t τ →
      (∀ i, i < h.decls.length → σ i = τ i) → Edge f old p.path ρ k r t .next)
    (out : Edge f old h σ (fr :: k) edges t x) :
    RoundEdge f old p.path ρ k fr r t x := by
  cases x with
  | next => contradiction
  | brk d =>
    obtain ⟨q,τ,mem,live,ext⟩ := out
    cases d with
    | zero => exact exit q τ mem live ext
    | succ d =>
      exact ⟨_,_,inc _ (outer_mem.mpr mem),live,fun i hi =>
        (same i hi).trans (ext i (Nat.lt_of_lt_of_le hi large))⟩
  | cont d =>
    have descent := Extended.Descent.transport fits same out
    cases d with
    | zero => exact descent
    | succ d =>
      obtain ⟨target,found,rest⟩ := descent
      exact ⟨target,found,rest⟩
  | _ => exact out

private structure RoundCert (ds : Table) (id : Nat) (f : Fn) (entry : Scope) (site : Nat)
    (a : Cmd) (test : Arg) (b : Cmd) (fr : Target) (k : Stack)
    (p : Cursor) (r : Paths) : Prop where
  prior : Proved r.supply → Proved p.supply
  ready : Scoped p.path → Ready p.path r
  execute : ∀ {s old : State} {ρ : Env}, Proved r.supply → FitsStack (fr :: k) p.path →
    Earlier ds id old → Context f old entry p s ρ → Local.Triple (program ds)
      (.seq (execute id f a) (choose id site f.base test (execute id f b) (.brk 0)))
      s (fun t x => Emit.Frame f.base (touched a b) s t ∧ Frame f old t ∧
        RoundEdge f old p.path ρ k fr r t x)

private theorem stopped {out : Paths} (left : Verified ds id f entry a (fr :: k) p out)
    (absent : out.normal = none) (bound : ∀ z, (0,z) ∉ out.breaks) :
    RoundCert ds id f entry site a test b fr k p ⟨none,outward out.breaks,out.supply⟩ := by
  refine ⟨left.prior,?_,?_⟩
  · intro sc
    exact ⟨by simp,fun _ _ mem => (left.ready sc).2 _ _ (outer_mem.mp mem)⟩
  intro s old ρ ok fits ih ctx
  refine Local.seq (left.execute ok fits ih ctx) ?_ ?_
  · intro _ result
    obtain ⟨_,_,_,_,next,_⟩ := result
    simp [absent] at next
  · intro t x neq result
    exact ⟨left_frame result.1 b,result.2.1,route (p := p) neq fits (Nat.le_refl _)
      (fun _ _ => rfl) (fun _ m => m) (fun z _ mem => (bound z mem).elim) result.2.2⟩

private theorem round_sound (legal : Total.Test f.base test)
    (hd : Sound ds id f entry a eh) (bd : Sound ds id f entry b eb)
    (done : roundAt f.base site test eh eb fr k p = some r) :
    RoundCert ds id f entry site a test b fr k p r := by
  simp only [roundAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨head,first,_,bound,rest⟩ := done
  simp [guard] at bound
  cases normal : head.normal with
  | none =>
    simp only [normal,Option.some.injEq] at rest
    subst r
    exact stopped (hd first) normal bound
  | some h =>
    simp only [normal,Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨v,arg,body,second,w,falling,q,joined,rfl⟩ := rest
    let c := Cursor.mk h head.supply
    let onPath := c.learn [.eq v (.bool true)]
    let off := (c.learn [.eq v (.bool false)]).path
    have left := hd first
    have right := bd second
    have exitOK (ok : Proved q.supply) : Proved w := by
      unfold Proved at ok
      rwa [exit_raised joined] at ok
    have bodyOK (ok : Proved q.supply) : Proved body.supply := fall_prior falling (exitOK ok)
    have headOK (ok : Proved q.supply) : Proved head.supply := right.prior (bodyOK ok)
    have headScope (sc : Scoped p.path) : Reach p.path h := (left.ready sc).1 h normal
    have active (sh : Scoped h) : Scoped onPath.path :=
      guard_scoped sh (argument_scoped sh arg)
    have exits (sh : Scoped h) : ∀ x ∈ off :: localExits body.breaks, Reach h x := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨List.prefix_rfl,guard_scoped sh (argument_scoped sh arg)⟩
      · exact (right.ready (active sh)).2 0 x (local_mem.mp mem)
    refine ⟨fun ok => left.prior (headOK ok),?_,?_⟩
    · intro sc
      obtain ⟨ph,sh⟩ := headScope sc
      constructor
      · intro z hz
        cases Option.some.inj hz
        obtain ⟨hq,sq⟩ := exit_scope joined sh (exits sh)
        exact ⟨ph.trans hq,sq⟩
      · intro d x mem
        rcases List.mem_append.mp mem with prev | curr
        · exact (left.ready sc).2 _ _ (outer_mem.mp prev)
        · obtain ⟨hx,sx⟩ := (right.ready (active sh)).2 _ _ (outer_mem.mp curr)
          exact ⟨ph.trans hx,sx⟩
    intro s old ρ ok fits ih ctx
    refine Local.seq (left.execute (headOK ok) fits ih ctx) ?_ ?_
    · intro u result
      obtain ⟨changed,live,h',τ,eq,ur,stable⟩ := result
      cases Option.some.inj (normal.symm.trans eq)
      obtain ⟨ph,sh⟩ := headScope ctx.scope
      have large := ph.length_le
      have current : Context f old entry c u τ := ctx.advance live sh ur large stable
      have sf : FitsStack (fr :: k) onPath.path := fun x m y z => (fits x m y z).mono large
      have leave {x : Path} {t : State} {θ : Env} (edge : x ∈ off :: localExits body.breaks)
          (vt : Typed f.base t) (vr : Realizes x t θ)
          (ext : ∀ i, i < h.decls.length → τ i = θ i) :
          Edge f old p.path ρ k
            ⟨some q.path,outward head.breaks ++ outward body.breaks,q.supply⟩ t .next := by
        obtain ⟨η,real,keep⟩ := exit_sound joined sh (exits sh) (ur.stable sh ext).2.1 vt edge vr
        exact ⟨_,_,rfl,real,fun i hi =>
          have lt := Nat.lt_of_lt_of_le hi large
          (stable i hi).trans ((ext i lt).trans (keep i lt))⟩
      have valid := Total.tested live.typed ur legal arg
      refine Local.choose valid ?_ ?_
      · intro yes
        have on := guard_context (flag := true) current arg yes
        refine Local.Triple.mono (right.execute (bodyOK ok) sf ih on) ?_
        intro t x out
        obtain ⟨written,frame,next⟩ := out
        refine ⟨(left_frame changed b).trans (right_frame a written),frame,?_⟩
        by_cases nxt : x = .next
        · subst x
          obtain ⟨z,θ,atZ,vr,kept⟩ := next
          have same := fun i hi => (stable i hi).trans (kept i (Nat.lt_of_lt_of_le hi large))
          exact Extended.Descent.transport fits same
            (fall_descent falling (exitOK ok) atZ frame.typed vr)
        · refine route (p := p) nxt fits large stable (fun _ m => List.mem_append_right _ m) ?_ next
          intro z θ mem vr kept
          exact leave (List.mem_cons_of_mem _ (local_mem.mpr mem)) frame.typed vr kept
      · intro no
        have flag : read u test = 0 ∨ read u test = 1 := valid.2.2
        have inactive := guard_context (flag := false) current arg (flag.resolve_right no)
        exact Local.brk ⟨left_frame changed b,live,
          leave List.mem_cons_self live.typed inactive.real (fun _ _ => rfl)⟩
    · intro t x neq out
      refine ⟨left_frame out.1 b,out.2.1,route (p := p) neq fits (Nat.le_refl _) (fun _ _ => rfl)
        (fun _ m => List.mem_append_left _ m) ?_ out.2.2⟩
      intro z θ mem
      exact (bound z mem).elim

theorem loop_sound (legal : Total.Test f.base test)
    (hd : Sound ds id f entry a eh) (bd : Sound ds id f entry b eb) :
    Sound ds id f entry (.loop site a test qs rank b)
      (iterate f site test qs rank (touched a b) eh eb) := by
  intro k p r done
  simp only [iterate,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨ts,initial,cut,update,assumptions,assumed,before,rankAt,round⟩ := done
  let top := cut.learn assumptions
  let target : Target := ⟨qs,rank,before⟩
  have checked := round_sound legal hd bd round
  have raised (ok : Proved r.supply) :
      Proved (bundle p f.base site "invariant_entry" ts true).supply := by
    have live : Proved cut.supply := checked.prior ok
    unfold Proved at live
    rwa [cutBy_raised update] at live
  refine ⟨fun ok => bundle_prior (raised ok),?_,?_⟩
  · intro sc
    obtain ⟨pf,sf⟩ := cutBy_scope update sc
    have st : Scoped top.path := learn_scoped sf (expr_list_scoped sf.2 (by simp) assumed)
    have ready := checked.ready st
    have extend {x} (h : Reach top.path x) : Reach p.path x := ⟨pf.trans h.1,h.2⟩
    exact ⟨fun x mem => extend (ready.1 _ mem),fun d x mem => extend (ready.2 d x mem)⟩
  intro s old ρ ok stack prior ctx
  let reached := fun t => Emit.Frame f.base (touched a b) s t ∧ Frame f old t ∧ clauses t none qs
  have start : reached s :=
    ⟨Emit.Frame.refl,ctx.frame,loop_entry ctx.frame.typed ctx.real initial (raised ok)⟩
  have enter (t : State) (atTop : reached t) :
      ∃ σ, Context f old entry top t σ ∧ Fresh p top ρ σ := by
    have live : ∀ i, (p.path.vars i).isSome → ∃ v, t i = some v := by
      intro i seen
      obtain ⟨term,hit⟩ := Option.isSome_iff_exists.mp seen
      exact Option.isSome_iff_exists.mp (atTop.1.2.1 i (by simp [ctx.real.2.2 i term hit]))
    obtain ⟨sc,σ,real,history⟩ := cutBy_sound
      (p := ⟨p.path,(bundle p f.base site "invariant_entry" ts true).supply⟩)
      ctx.scope ctx.real atTop.2.1.typed live (fun i _ => atTop.1.1 i) update
    have big := (cutBy_scope update ctx.scope).1.length_le
    obtain ⟨scTop,realTop⟩ := loop_head atTop.2.1.typed real sc assumed atTop.2.2
    have fresh : Fresh p top ρ σ := ⟨big,fun i lt => (history i lt).symm⟩
    exact ⟨σ,ctx.advance atTop.2.1 scTop realTop fresh.1 fresh.2,fresh⟩
  have declared (t : State) (atTop : reached t) : inv qs rank t := by
    obtain ⟨_,current,_⟩ := enter t atTop
    exact ⟨atTop.2.2,(rank_sound current.vars rankAt).1⟩
  rw [execute]
  refine Local.loop start declared ?_
  intro t atTop
  obtain ⟨σ,current,history⟩ := enter t atTop
  have fit : FitsStack (target :: k) top.path := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact expr_list_scoped current.scope.2 (by simp) rankAt
    · exact fun y h => (stack _ m y h).mono history.1
  refine Local.Triple.mono (checked.execute ok fit prior current) ?_
  intro u x out
  obtain ⟨changed,frame,route⟩ := out
  have effects := atTop.1.trans changed
  unfold RoundEdge at route
  rw [loopPost]
  split
  · rename_i again
    rw [if_pos again] at route
    obtain ⟨_,found,restored,_,less⟩ := route
    cases Option.some.inj found
    refine ⟨⟨effects,frame,restored⟩,fun _ => ?_⟩
    change Tuple.Less (rankValues u rank) (before.map (Term.val σ)) at less
    rw [(rank_sound current.vars rankAt).2] at less
    exact less
  · rename_i ended
    rw [if_neg ended] at route
    exact ⟨effects,frame,Edge.widen stack history.1 history.2 route⟩

-- A unit call writes two roots in just one arm. The guard and the
-- destination of a second call also belong to the cut, unlike read-only inputs.
theorem touched_controls :
    let head := Cmd.atom (.cmp 1 0 .gt (.reg 1) (.num 0))
    let body := Cmd.branch 2 (.reg 0)
      (.atom (.call 3 none 0 [⟨.Ref,.reg 1⟩,⟨.RefMut,.reg 2⟩,
                               ⟨.Value,.reg 3⟩,⟨.RefMut,.reg 4⟩]))
      (.atom (.call 4 (some 5) 1 []))
    (List.range 7).filter (touched head body) = [0,2,4,5] := by decide

end Makoto.S1.Mutable
