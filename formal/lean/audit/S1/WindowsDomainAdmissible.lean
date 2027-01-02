import WindowsDomainProduct

/-! Relate the generated product to the exact argument premise for
    ordinary Windows calls before evaluating any entry clauses.
    No user-supplied samples determine the domain. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {ds : List LocalDecl} {limit total : Nat} {xs : Tuple}

theorem tupleFacts (ok : size limit ds = some total) (mem : xs ∈ tuples ds) :
    xs.length = ds.length ∧ (∀ v ∈ xs, v.live = true) ∧ xs.flatMap Value.owners = [] ∧
    ∀ (i : Nat) v d, xs[i]? = some v → ds[i]? = some d →
      fits p false 64 d.ty v = true ∧ ∀ t, d.ty ≠ .Slice t := by
  induction ds generalizing total xs with
  | nil =>
    simp [tuples] at mem
    subst xs
    simp
  | cons d ds ih =>
    obtain ⟨n,m,card,rest,_,_⟩ := productSize ok
    obtain ⟨v,here,tail,more,rfl⟩ := member.mp mem
    obtain ⟨yes,none,simple⟩ := scalarFacts here
    obtain ⟨len,live,empty,typed⟩ := ih rest more
    refine ⟨congrArg Nat.succ len,List.forall_mem_cons.mpr ⟨yes,live⟩,
      by simp [none,empty],?_⟩
    intro i x decl s t
    cases i with
    | zero =>
      cases s
      cases t
      exact ⟨(scalarExact card).mp here,simple⟩
    | succ j => exact typed j x decl s t

theorem tupleCovered (ok : size limit ds = some total) (len : xs.length = ds.length)
    (typed : ∀ (i : Nat) v d, xs[i]? = some v → ds[i]? = some d →
      fits p false 64 d.ty v = true) : xs ∈ tuples ds := by
  induction ds generalizing total xs with
  | nil =>
    have e : xs = [] := List.length_eq_zero_iff.mp len
    rw [e]
    exact List.mem_cons_self
  | cons d ds ih =>
    obtain ⟨n,m,card,rest,_,_⟩ := productSize ok
    cases xs with
    | nil => contradiction
    | cons v vs =>
      have head := (scalarExact card).mpr (typed 0 v d rfl rfl)
      have tail := ih rest (Nat.succ.inj len) fun i x e => typed (i+1) x e
      exact member.mpr ⟨v,head,vs,tail,rfl⟩

def slots (f : Func) := f.locals.take f.params.length

def candidates (f : Func) (limit : Nat) : Option (List Tuple) := do
  guard (f.params.length ≤ f.locals.length)
  let _ ← size limit (slots f)
  return tuples (slots f)

/-- A caller without a program for interpreting clauses can only use
    the full domain if there are no preconditions. -/
def enumerate (f : Func) (limit : Nat) : Option (List Tuple) := do
  guard (f.requires = [])
  candidates f limit

variable {f : Func} {domain : List Tuple}

theorem candidatesSize (ok : candidates f limit = some domain) :
    f.params.length ≤ f.locals.length ∧
    ∃ n, size limit (slots f) = some n ∧ domain = tuples (slots f) := by
  simp only [candidates,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,le,n,fit,rfl⟩ := ok
  exact ⟨le,n,fit,rfl⟩

theorem candidatesExact (p : Schema.Program) (ok : candidates f limit = some domain) :
    domain ≠ [] ∧ domain.length ≤ limit ∧
      (∀ xs, xs ∈ domain ↔ Static.Admissible p f xs ∧ Goal.Within p f xs) := by
  obtain ⟨enough,total,bound,rfl⟩ := candidatesSize ok
  have len : (slots f).length = f.params.length := by
    simp only [slots,List.length_take,Nat.min_eq_left enough]
  obtain ⟨count,pos,le⟩ := measured bound
  refine ⟨fun h => by rw [h,List.length_nil] at count; omega,count ▸ le,?_⟩
  intro args
  constructor
  · intro mem
    obtain ⟨l,live,none,typed⟩ := tupleFacts (p := p) bound mem
    have arity := l.trans len
    have access : ∀ (i : Nat) v, args[i]? = some v → (slots f)[i]? = f.locals[i]? := by
      intro i v h
      have near := (List.getElem?_eq_some_iff.mp h).choose
      rw [arity] at near
      exact List.getElem?_take_of_lt near
    refine ⟨⟨arity,fun i v d h s => (typed i v d h ((access i v h).trans s)).1,live,
      by rw [none]; exact List.nodup_nil⟩,?_⟩
    intro i v d t h s slice
    exact False.elim ((typed i v d h ((access i v h).trans s)).2 t slice)
  · rintro ⟨admit,_⟩
    apply tupleCovered (p := p) bound (admit.count.trans len.symm)
    intro i v d h s
    have near := (List.getElem?_eq_some_iff.mp h).choose
    rw [admit.count] at near
    rw [slots,List.getElem?_take_of_lt near] at s
    exact admit.typed i v d h s

theorem enumerable (ok : enumerate f limit = some domain) :
    f.requires = [] ∧ candidates f limit = some domain := by
  simp only [enumerate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,empty,hit⟩ := ok
  exact ⟨empty,hit⟩

theorem enumeratedSize (ok : enumerate f limit = some domain) :
    f.params.length ≤ f.locals.length ∧ f.requires = [] ∧
    ∃ n, size limit (slots f) = some n ∧ domain = tuples (slots f) := by
  obtain ⟨empty,hit⟩ := enumerable ok
  have found := candidatesSize hit
  exact ⟨found.1,empty,found.2⟩

theorem enumerated (p : Schema.Program) (ok : enumerate f limit = some domain) :
    domain ≠ [] ∧ domain.length ≤ limit ∧
      (∀ xs, xs ∈ domain ↔ Static.Admissible p f xs ∧ Goal.Within p f xs) :=
  candidatesExact p (enumerable ok).2

theorem enumeratedDistinct (ok : enumerate f limit = some domain) : domain.Nodup := by
  obtain ⟨_,_,_,_,rfl⟩ := enumeratedSize ok
  exact uniqueTuples _

#print axioms tupleFacts
#print axioms tupleCovered
#print axioms candidatesSize
#print axioms candidatesExact
#print axioms enumerable
#print axioms enumeratedSize
#print axioms enumerated
#print axioms enumeratedDistinct
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
