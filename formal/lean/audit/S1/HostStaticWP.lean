import HostStaticSite
import HostSymbolicWP

/-! The checked statement and block rules connect the ordinary
    driver to the symbolic host walk. The driver can have arbitrary
    saved activations and an arbitrary suffix of the current block. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def staticBlock (p : Schema.Program) (f : Func) (views : List Nat) :
    List Stmt → Static.St → Option Static.St
  | [], st => some st
  | h::t, st => do
    let next ← StaticSite.advance p f views st h.kind
    staticBlock p f views t next

variable [Meaning] {p : Schema.Program} {f root : Func} {σ : Sym}
  {entry : List (Option Term)} {site n : Nat} {vers views : List Nat}
  {o : Out} {ℓ : Nat → Nat} {ρ : Valuation} {obs : Machine.Obs}
  {k : StmtKind} {original : Option Func} {sp : Schema.Span} {w : Effects.World}
  {C : Type} {cur : Raw.Cursor C} {c : Raw.Config C} {x next : C} {stack : Raw.Spine C}
  {m : Calls.State} {b : Raw.Budget} {fuel : Nat} {Q : Machine.Goal C}
  {st post : Static.St} {xs tail : List Stmt}

theorem checkedWP
    (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,site,sp⟩,next))
    (checked : StaticSite.advance p f views st k = some post)
    (live : StaticSite.Frame p f views st m)
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (agreement : Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ m.live.store) :
    Machine.WP cur p root obs b (fuel+1) c m w Q ↔
    c.ticks < b.steps ∧ ∀ a, Machine.check p m k = some (f,a) →
      ∀ out u, HostLive.Post obs a m.live.store w out u →
      ∀ r ρ' τ, HostLive.step p f k obs m.live.store w r = some (out,u) →
        SymbolicResult p f ℓ σ ρ n a o out r ρ' τ →
        StaticSite.Frame p f views post (Machine.put m out) →
        out.tickets = m.live.store.tickets →
        Machine.WP cur p root obs b fuel (Machine.after c next stack) (Machine.put m out) u Q := by
  obtain ⟨a,ok,_⟩ := StaticSite.site checked live
  rw [symbolicWP top found ok live.shape accepted (fun _ => agreement) state]
  constructor
  · rintro ⟨room,later⟩
    refine ⟨room,?_⟩
    intro a' chk
    rw [ok,Option.some.injEq,Prod.mk.injEq] at chk
    cases chk.2
    exact fun _ _ h _ _ _ done res _ _ => later _ _ h _ _ _ done res
  · rintro ⟨room,later⟩
    refine ⟨room,?_⟩
    intro out u h r ρ' τ done res
    obtain ⟨new,same⟩ := StaticSite.preserved checked live ok done
    exact later a ok out u h r ρ' τ done res new same

/-- A continuation using just the two successor models suffices.
    One tick and one fuel unit pay for each of the checked statements.
    The suffix is arbitrary, including non-host statements. -/
theorem prefixWP
    (top : c.live.stack = .block x :: stack)
    (code : cur.rest x = xs ++ tail)
    (checked : staticBlock p f views xs st = some post)
    (live : StaticSite.Frame p f views st m)
    (accepted : HostQuestions.block p f entry original xs n vers σ = some o)
    (agreement : Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ m.live.store)
    (room : c.ticks + xs.length ≤ b.steps)
    (later : ∀ (d : Raw.Config C) y out u ρ' τ, d.live.stack = .block y :: stack →
      cur.rest y = tail → d.ticks = c.ticks + xs.length → d.saved = c.saved →
      d.live.fid = c.live.fid → d.live.unlock = c.live.unlock →
      o.next = some τ → o.exits = [] → τ.cur.length = σ.cur.length →
      Agree n ρ ρ' → Holds p f ℓ ρ' τ out →
      StaticSite.Frame p f views post (Machine.put m out) → out.tickets = m.live.store.tickets →
      Machine.WP cur p root obs b fuel d (Machine.put m out) u Q) :
    Machine.WP cur p root obs b (fuel+xs.length) c m w Q := by
  induction xs generalizing c x m w st σ n vers ρ o with
  | nil =>
    simp only [staticBlock,Option.some.injEq] at checked
    simp only [HostQuestions.block,Option.some.injEq] at accepted
    subst post o
    exact later c x m.live.store w ρ σ top code rfl rfl rfl rfl rfl rfl rfl Agree.refl state live rfl
  | cons h xs ih =>
    obtain ⟨kind,j,span⟩ := h
    have current := cur.current x
    rw [code,List.cons_append,uncons] at current
    obtain ⟨⟨head,y⟩,fetch,eq⟩ := Option.map_eq_some_iff.mp current
    obtain ⟨rfl,rest⟩ := Prod.mk.inj eq
    simp only [staticBlock,Option.bind_eq_bind,Option.bind_eq_some_iff] at checked
    obtain ⟨st',first,more⟩ := checked
    rw [HostQuestions.block] at accepted
    obtain ⟨one,act,after⟩ := Option.bind_eq_some_iff.mp accepted
    rw [List.length_cons] at room ⊢
    rw [← Nat.add_assoc,checkedWP top fetch first live act agreement state]
    refine ⟨by omega,?_⟩
    intro a _ out u _ r ρ' τ _ result new same
    simp only [result.next,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at after
    obtain ⟨two,generated,rfl⟩ := after
    apply ih (x := y) (st := st') rfl rest more new generated result.model
    · simp only [Machine.after]; omega
    · intro d z t v ρ'' υ stack' rest' ticks saved fid unlock last exits width agree model final tickets
      apply later d z t v ρ'' υ stack' rest' _ saved fid unlock last _ (width.trans result.width)
        (result.same.trans (agree.less (by omega))) model final (tickets.trans same)
      · simp only [Machine.after] at ticks
        simp only [List.length_cons]
        omega
      · simp only [result.exits,exits,List.append_nil]

#print axioms checkedWP
#print axioms prefixWP
end Makoto.S1.Raw.Full.HostQuestions
