import DataCallLocalReached

/-! Compare each generated term with its claim using only that claim's
    concrete operands. The symbolic simulation suffices even if unrelated
    usize locals still contain holes. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f g : Func} {σ : Sym} {s : Store} {ρ : Valuation}
  {t : Term} {i : Nat} {args : List Arg} {ts : List Term}

theorem reads (h : Sim p f ρ σ.cur s) (available : Present s i)
    (ok : index f σ i = some t) :
    ∃ n : Nat, s.nat i = some n ∧ t.val p ρ = .int n := by
  obtain ⟨n,read⟩ := available
  simp only [index,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  exact ⟨n,read,indexed' h Below.refl ok read⟩

theorem row {c : Claim} (h : Sim p f ρ σ.cur s) (values : Inputs s c)
    (ok : formula f σ c = some t) : t.holds p ρ ↔ c.Holds s := by
  cases c <;> simp only [formula,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  case differ =>
    obtain ⟨_,l,_,r,rfl⟩ := ok
    obtain ⟨_,a,x⟩ := reads h values.1 l
    obtain ⟨_,b,y⟩ := reads h values.2 r
    simp [Claim.Holds,a,b,x,y,Image.int] <;> omega
  case outside =>
    obtain ⟨_,u,_,v,_,w,rfl⟩ := ok
    obtain ⟨_,a,x⟩ := reads h values.1 u
    obtain ⟨_,b,y⟩ := reads h values.2.1 v
    obtain ⟨_,c,z⟩ := reads h values.2.2 w
    simp [Claim.Holds,a,b,c,x,y,z]
  case between =>
    obtain ⟨_,u,_,v,_,w,_,r,rfl⟩ := ok
    obtain ⟨_,a,x⟩ := reads h values.1.1 u
    obtain ⟨_,b,y⟩ := reads h values.1.2 v
    obtain ⟨_,c,z⟩ := reads h values.2.1 w
    obtain ⟨_,d,q⟩ := reads h values.2.2 r
    simp [Claim.Holds,a,b,c,d,x,y,z,q,Image.int,Image.num]
    constructor
    · rintro _ _ _ _ _ rfl rfl rfl rfl
      omega
    · intro h
      specialize h _ _ _ _ rfl rfl rfl rfl
      omega

theorem exactRows (h : Sim p f ρ σ.cur s) (used : Ready s args)
    (made : generate f σ args = some ts) :
    (∀ t ∈ ts, t.holds p ρ) ↔ Disjoint s args := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
  obtain ⟨_,_,made⟩ := made
  unfold Ready at used
  unfold Disjoint
  generalize duties args = cs at made used ⊢
  induction cs generalizing ts with
  | nil => simp at made; simp [made]
  | cons c cs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at made
    obtain ⟨_,ok,_,tail,rfl⟩ := made
    rw [List.forall_mem_cons] at used
    simp only [List.forall_mem_cons,row h used.1 ok,ih tail used.2]

theorem atCall {state : State} {M : Nat → Nat} {c : Config Window} {w next : Window}
    {x : Stmt} {k : Spine Window} {dst : Option Nat} {ghosts : List Spec}
    (inv : Inv places p M c state)
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (kind : x.kind = .Call dst (.Fn i) args ghosts)
    (here : p.fns[state.live.fid]? = some f) (fn : p.fns[i]? = some g)
    (sim : Sim p f ρ σ.cur state.live.store) (made : generate f σ args = some ts) :
    (∀ t ∈ ts, t.holds p ρ) ↔ Disjoint state.live.store args :=
  exactRows sim (reached inv top found kind here fn) made

#print axioms exactRows
#print axioms atCall
end Makoto.S1.Raw.Full.Calls.Separation.Local
