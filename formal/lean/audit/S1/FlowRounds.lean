import FlowJumps
import FlowExits

/-! Each iteration checks a head, a guard and a body under one saved
variant. A local break selects an exit. Other jumps cross exactly one
loop boundary and carry their original state to their target. -/
namespace Makoto.S1.Bridge.Extended
open Emit Total

def roundAt (f : Proc) (site : Nat) (test : Arg) (eh eb : Engine) (fr : Target) : Engine :=
  fun k p => do
    let a ← eh (fr :: k) p
    guard (a.breaks.all (fun e => e.1 != 0))
    let some h := a.normal | return ⟨none,outward a.breaks,a.supply⟩
    let v ← argument h test
    let c := Cursor.mk h a.supply
    let b ← eb (fr :: k) (c.learn [.eq v (.bool true)])
    let w ← fall f site fr b
    let q ← exitJoin f site h (c.learn [.eq v (.bool false)]).path (localExits b.breaks) w
    return ⟨some q.path, outward a.breaks ++ outward b.breaks, q.supply⟩

def iteration (f : Proc) (site : Nat) (head : Stmt) (test : Arg) (qs : List Formula)
    (rank : List Formula) (body : Stmt) (eh eb : Engine) : Engine := fun k p => do
  let entry ← qs.mapM (expr p.path.vars none)
  let start := bundle p f site "invariant_entry" entry true
  let fresh ← cut f ⟨p.path,start.supply⟩ head body
  let assumptions ← qs.mapM (expr fresh.path.vars none)
  let prior ← rank.mapM (expr fresh.path.vars none)
  roundAt f site test eh eb ⟨qs,rank,prior⟩ k (fresh.learn assumptions)

def RoundPost (f : Proc) (old : State) (p : Path) (ρ : Env) (k : Stack)
    (fr : Target) (r : Paths) : Post State Int := fun t x =>
  if back x then Same f old t ∧ Descent (fr :: k) 0 t ρ
  else Outcome f old p ρ k r t (unwind x)

variable {ds : Table} {id site : Nat} {f : Proc} {test : Arg} {head body : Stmt}
    {eh eb : Engine} {p : Cursor} {k : Stack} {fr : Target} {r : Paths}
    {old t : State} {ρ σ : Env}

private theorem route {x : Flow Int} {b : Paths} {h : Path}
    (neq : x ≠ .next) (fits : FitsStack (fr :: k) p.path)
    (large : p.path.decls.length ≤ h.decls.length)
    (same : ∀ i, i < p.path.decls.length → ρ i = σ i)
    (inc : ∀ e ∈ outward b.breaks, e ∈ r.breaks)
    (exit : ∀ q τ, (0,q) ∈ b.breaks → Typed f t → Same f old t → Realizes q t τ →
      (∀ i, i < h.decls.length → σ i = τ i) → Outcome f old p.path ρ k r t .next)
    (out : Outcome f old h σ (fr :: k) b t x) :
    RoundPost f old p.path ρ k fr r t x := by
  cases x with
  | next => contradiction
  | brk d =>
    obtain ⟨ty,frame,q,τ,mem,live,ext⟩ := out
    cases d with
    | zero => exact exit q τ mem ty frame live ext
    | succ d =>
      exact ⟨ty,frame,_,_,inc _ (outer_mem.mpr mem),live,fun i hi =>
        (same i hi).trans (ext i (Nat.lt_of_lt_of_le hi large))⟩
  | cont d =>
    have descent := Descent.transport fits same out.2.2
    cases d with
    | zero => exact ⟨out.2.1,descent⟩
    | succ d =>
      obtain ⟨target,found,rest⟩ := descent
      exact ⟨out.1,out.2.1,target,found,rest⟩
  | _ => exact out

structure RoundCert (ds : Table) (id : Nat) (f : Proc) (site : Nat)
    (head : Stmt) (test : Arg) (body : Stmt) (fr : Target) (k : Stack)
    (p : Cursor) (r : Paths) : Prop where
  prior : Proved r.supply → Proved p.supply
  ready : Scoped p.path → Ready p.path r
  execute : ∀ {s old : State} {ρ : Env}, Proved r.supply → Scoped p.path →
    FitsStack (fr :: k) p.path → Typed f s → Same f old s → Realizes p.path s ρ →
    Smaller ds id f old → Triple ds (roundCode ds id f site head test body) s
      (RoundPost f old p.path ρ k fr r)


private theorem stopped {a : Paths} (left : Cert ds id f head (fr :: k) p a)
    (absent : a.normal = none) (bound : ∀ z, (0,z) ∉ a.breaks) :
    RoundCert ds id f site head test body fr k p ⟨none,outward a.breaks,a.supply⟩ := by
  refine ⟨left.prior,?_,?_⟩
  · intro sc
    exact ⟨by simp,fun _ _ mem => (left.ready sc).2 _ _ (outer_mem.mp mem)⟩
  intro s old ρ ok sc fits typed same real ih
  refine seq (left.execute ok sc fits typed same real ih) ?_ ?_
  · intro _ out
    obtain ⟨_,_,_,_,next,_⟩ := out
    simp [absent] at next
  · intro t x neq out
    exact route (p := p) neq fits (Nat.le_refl _) (fun _ _ => rfl)
      (fun _ m => m) (fun z _ mem => (bound z mem).elim) out

theorem round_sound (legal : Test f test)
    (hd : Sound ds id f head eh) (bd : Sound ds id f body eb)
    (done : roundAt f site test eh eb fr k p = some r) :
    RoundCert ds id f site head test body fr k p r := by
  simp only [roundAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨a,first,_,bound,rest⟩ := done
  simp [guard] at bound
  cases normal : a.normal with
  | none =>
    simp only [normal,Option.some.injEq] at rest
    subst r
    exact stopped (hd first) normal bound
  | some h =>
    simp only [normal,Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨v,arg,b,second,w,falling,q,joined,rfl⟩ := rest
    let c := Cursor.mk h a.supply
    let onPath := c.learn [.eq v (.bool true)]
    let off := (c.learn [.eq v (.bool false)]).path
    have left := hd first
    have right := bd second
    have exitOK (ok : Proved q.supply) : Proved w := by
      unfold Proved at ok
      rwa [exit_raised joined] at ok
    have bodyOK (ok : Proved q.supply) : Proved b.supply := fall_prior falling (exitOK ok)
    have headOK (ok : Proved q.supply) : Proved a.supply := right.prior (bodyOK ok)
    have headScope (sc : Scoped p.path) : Reach p.path h := (left.ready sc).1 h normal
    have active (sh : Scoped h) : Scoped onPath.path :=
      guard_scoped sh (argument_scoped sh arg)
    have exits (sh : Scoped h) : ∀ x ∈ off :: localExits b.breaks, Reach h x := by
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
    intro s old ρ ok sc fits typed same real ih
    refine seq (left.execute (headOK ok) sc fits typed same real ih) ?_ ?_
    · intro u result
      obtain ⟨ut,us,h',τ,eq,ur,stable⟩ := result
      cases Option.some.inj (normal.symm.trans eq)
      obtain ⟨ph,sh⟩ := headScope sc
      have large := ph.length_le
      have sf : FitsStack (fr :: k) onPath.path := fun x m y a => (fits x m y a).mono large
      have leave {x : Path} {v : State} {θ : Env} (edge : x ∈ off :: localExits b.breaks)
          (vt : Typed f v) (vs : Same f old v) (vr : Realizes x v θ)
          (ext : ∀ i, i < h.decls.length → τ i = θ i) :
          Outcome f old p.path ρ k ⟨some q.path,outward a.breaks ++ outward b.breaks,q.supply⟩
            v .next := by
        obtain ⟨η,live,keep⟩ := exit_sound joined sh (exits sh) (ur.stable sh ext).2.1 vt edge vr
        exact ⟨vt,vs,_,_,rfl,live,fun i hi =>
          have lt := Nat.lt_of_lt_of_le hi large
          (stable i hi).trans ((ext i lt).trans (keep i lt))⟩
      have valid := tested ut ur legal arg
      refine Total.choose valid ?_ ?_
      · intro yes
        have live := guarded (p := c) (b := true) ur arg yes
        refine Triple.mono (right.execute (bodyOK ok) (active sh) sf ut us live ih) ?_
        intro t x out
        by_cases nxt : x = .next
        · subst x
          obtain ⟨vt,vs,z,θ,next,vr,kept⟩ := out
          have unchanged := fun i hi => (stable i hi).trans (kept i (Nat.lt_of_lt_of_le hi large))
          exact ⟨vs,Descent.transport fits unchanged (fall_descent falling (exitOK ok) next vt vr)⟩
        · refine route (p := p) nxt fits large stable (fun _ m => List.mem_append_right _ m) ?_ out
          intro z θ mem vt vs vr kept
          exact leave (List.mem_cons_of_mem _ (local_mem.mpr mem)) vt vs vr kept
      · intro no
        have flag : read u test = 0 ∨ read u test = 1 := valid.2.2
        have inactive := guarded (p := c) (b := false) ur arg (flag.resolve_right no)
        exact brk (leave List.mem_cons_self ut us inactive (fun _ _ => rfl))
    · intro t x neq out
      refine route (p := p) neq fits (Nat.le_refl _) (fun _ _ => rfl)
        (fun _ m => List.mem_append_left _ m) ?_ out
      intro z θ mem
      exact (bound z mem).elim


private theorem widen {u : Path} {x : Flow Int}
    (fits : FitsStack k p.path) (large : p.path.decls.length ≤ u.decls.length)
    (same : ∀ i, i < p.path.decls.length → ρ i = σ i) (out : Outcome f old u σ k r t x) :
    Outcome f old p.path ρ k r t x := by
  by_cases nxt : x = .next
  · subst x
    obtain ⟨ty,frame,z,θ,mem,live,ext⟩ := out
    exact ⟨ty,frame,z,θ,mem,live,fun i hi =>
      (same i hi).trans (ext i (Nat.lt_of_lt_of_le hi large))⟩
  exact forward nxt fits large same (fun _ m => m) out

theorem iteration_sound {rank : List Formula} {qs : List Formula}
    (legal : Test f test)
    (hd : Sound ds id f head eh) (bd : Sound ds id f body eb) :
    Sound ds id f (.loop site head test qs rank body) (iteration f site head test qs rank body eh eb) := by
  intro k p r done
  simp only [iteration,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨entry,compiled,fresh,update,assumptions,assumed,prior,rankOK,round⟩ := done
  let top := fresh.learn assumptions
  let target : Target := ⟨qs,rank,prior⟩
  have checked := round_sound legal hd bd round
  have initial (ok : Proved r.supply) :
      Proved (bundle p f site "invariant_entry" entry true).supply := by
    have live : Proved fresh.supply := checked.prior ok
    unfold Proved at live
    rwa [cut_raised update] at live
  refine ⟨fun ok => bundle_prior (initial ok),?_,?_⟩
  · intro sc
    obtain ⟨pf,sf⟩ := cut_scope update sc
    have st : Scoped top.path := learn_scoped sf (expr_list_scoped sf.2 (by simp) assumed)
    have ready := checked.ready st
    have extend {x} (h : Reach top.path x) : Reach p.path x := ⟨pf.trans h.1,h.2⟩
    exact ⟨fun x mem => extend (ready.1 _ mem),fun d x mem => extend (ready.2 d x mem)⟩
  intro s old ρ ok scope typedStack typed same real ih
  let reached := fun t => Rounds ds id f site head test body s t ∧ Same f old t ∧ clauses t none qs
  have start : reached s := ⟨.start,same,loop_entry typed real compiled (initial ok)⟩
  have enter (t : State) (atHead : reached t) :
      ∃ σ, Scoped top.path ∧ Realizes top.path t σ ∧
        ∀ j, j < p.path.decls.length → ρ j = σ j := by
    obtain ⟨sc,σ,live,stable⟩ := cut_reached
      (p := ⟨p.path,(bundle p f site "invariant_entry" entry true).supply⟩)
      scope real typed atHead.1 update
    obtain ⟨scTop,realTop⟩ :=
      loop_head (atHead.1.frame.2.2 typed) live sc assumed atHead.2.2
    exact ⟨σ,scTop,realTop,fun j lt => (stable j lt).symm⟩
  have declared (t : State) (atHead : reached t) : inv qs rank t := by
    obtain ⟨σ,_,live,_⟩ := enter t atHead
    have bound := (rank_sound ((atHead.1.frame.2.2 typed).actual live) rankOK).1
    exact ⟨atHead.2.2,bound⟩
  refine Total.loop start declared ?_
  intro t atHead
  obtain ⟨σ,sc,live,history⟩ := enter t atHead
  have large : p.path.decls.length ≤ top.path.decls.length := (cut_scope update scope).1.length_le
  have fit : FitsStack (target :: k) top.path := by
    intro a mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact expr_list_scoped sc.2 (by simp) rankOK
    · exact fun y h => (typedStack _ m y h).mono large
  have ty := atHead.1.frame.2.2 typed
  refine Triple.mono_run (checked.execute ok sc fit ty atHead.2.1 live ih) ?_
  intro u x out g exec
  unfold RoundPost at out
  rw [loopPost]
  split
  · rename_i again
    rw [if_pos again] at out
    obtain ⟨frame,a,found,restored,_,lt⟩ := out
    cases Option.some.inj found
    refine ⟨⟨atHead.1.step exec again,frame,restored⟩,fun _ => ?_⟩
    change Tuple.Less (rankValues u rank) (prior.map (Term.val σ)) at lt
    rw [(rank_sound (ty.actual live) rankOK).2] at lt
    exact lt
  · rename_i ended
    rw [if_neg ended] at out
    exact widen (p := p) typedStack large history out

end Makoto.S1.Bridge.Extended
