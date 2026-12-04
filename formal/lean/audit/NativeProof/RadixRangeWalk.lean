import audit.NativeProof.RadixRange
import audit.NativeProof.RadixCodecSource

namespace NativeProof.RadixRange
/-- The available work is threaded through both children in source order. -/
private def pairWalk (f : R a → R b → R c)
    (l : Option (R a × Nat)) (r : Nat → Option (R b × Nat)) : Option (R c × Nat) := do
  let (x,n) ← l
  let (y,m) ← r n
  return (f x y,m)

private def allowedWitness (x : Option Nat) (params : List Nat) (env : Aliases) :=
  match x with
  | none => true
  | some id => decide (id ∉ params) && (lookup id env).isNone

def walk (params : List Nat) : {k : K} → R k → Aliases → Nat → Option (R k × Nat)
  | _,_,_,0 => none
  | _,.iv x,env,n+1 => match lookup x env with
    | some v => some (v,n)
    | none => if x ∈ params then some (.iv x,n) else none
  | _,.seq x,_,n+1 => if x ∈ params then some (.seq x,n) else none
  | _,.lit v,_,n+1 => some (.lit v,n)
  | _,.ff,_,n+1 => some (.ff,n)
  | _,.len s,env,n+1 => (walk params s env n).map fun (t,k) => (.len t,k)
  | _,.le a b,env,n+1 => pairWalk .le (walk params a env n) (walk params b env)
  | _,.lt a b,env,n+1 => pairWalk .lt (walk params a env n) (walk params b env)
  | _,.both a b,env,n+1 => pairWalk .both (walk params a env n) (walk params b env)
  | _,.bindI x v body,env,n+1 => do
    if x ∈ params || (lookup x env).isSome then none else
      let (v',k) ← walk params v env n
      walk params body ((x,RadixSyntax.rangeAlias (.lit 0) v')::env) k
  | _,.when_ id c body,env,n+1 => if allowedWitness id params env then
      pairWalk (RadixSyntax.rangeJoin .both) (walk params c env n) (walk params body env) else none
termination_by _ t _ _ => sizeOf t

private theorem two (f : R a → R b → R c) (l : Option (R a × Nat)) (r : Nat → Option (R b × Nat))
    (t : R c) (k : Nat) (h : pairWalk f l r = some (t,k)) :
    ∃ x n y, l = some (x,n) ∧ r n = some (y,k) ∧ t=f x y := by
  cases h₁ : l with
  | none => simp [pairWalk,h₁] at h
  | some val =>
    obtain ⟨x,n⟩ := val
    cases h₂ : r n with
    | none => simp [pairWalk,h₁,h₂] at h
    | some val =>
      obtain ⟨y,m⟩ := val
      simp [pairWalk,h₁,h₂] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨x,n,y,rfl,h₂,rfl⟩

theorem walk_trace (params : List Nat) {k : K} (t : R k) (env : Aliases) (n : Nat)
    (out : R k) (spent : Nat) (done : walk params t env n = some (out,spent)) :
    Trace params env t out := by
  induction t generalizing env n spent with
  | iv x =>
    cases n <;> simp only [walk] at done <;> try contradiction
    cases h : lookup x env with
    | some v => simp [h] at done; exact done.1 ▸ Trace.alias_ h
    | none =>
      simp only [h] at done; split at done <;> try contradiction
      rename_i mem
      obtain ⟨rfl,rfl⟩ := Option.some.inj done
      exact .var mem h
  | seq x =>
    cases n <;> simp only [walk] at done <;> try contradiction
    split at done <;> try contradiction
    rename_i mem
    obtain ⟨rfl,rfl⟩ := Option.some.inj done
    exact .seq mem
  | lit v =>
    cases n <;> simp only [walk] at done <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Option.some.inj done
    exact .lit _
  | ff =>
    cases n <;> simp only [walk] at done <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Option.some.inj done
    exact .ff
  | len s ih =>
    cases n with
    | zero => simp [walk] at done
    | succ n =>
      cases sub : walk params s env n with
      | none => simp [walk,sub] at done
      | some val =>
        obtain ⟨child,m⟩ := val
        simp [walk,sub] at done
        exact done.1 ▸ Trace.len (ih _ _ _ _ sub)
  | le a b ia ib | lt a b ia ib | both a b ia ib =>
    cases n <;> simp only [walk] at done <;> try contradiction
    obtain ⟨a',n,b',ha,hb,rfl⟩ := two _ _ _ _ _ done
    first | exact .le (ia _ _ _ _ ha) (ib _ _ _ _ hb)
          | exact .lt (ia _ _ _ _ ha) (ib _ _ _ _ hb)
          | exact .both (ia _ _ _ _ ha) (ib _ _ _ _ hb)
  | bindI x v b iv ib =>
    cases n with
    | zero => simp [walk] at done
    | succ n =>
      simp only [walk] at done
      split at done <;> try contradiction
      rename_i fresh
      simp at fresh
      cases child : walk params v env n with
      | none => simp [child] at done
      | some val =>
        obtain ⟨value,k⟩ := val
        simp [child] at done
        exact .bindI fresh.1 fresh.2 (iv _ _ _ _ child) (ib _ _ _ _ done)
  | when_ id c b ic ib =>
    cases n <;> simp only [walk] at done <;> try contradiction
    split at done <;> try contradiction
    rename_i valid
    obtain ⟨a',n,b',ha,hb,rfl⟩ := two _ _ _ _ _ done
    apply Trace.cond _ (ic _ _ _ _ ha) (ib _ _ _ _ hb)
    intro x h
    cases id with
    | none => cases h
    | some y =>
      have eq : y=x := by simpa using h
      subst y
      simpa [allowedWitness] using valid

/-- A regenerated comparison chain stores zero, the cursor and the list
length in distinct integer locals before testing the two comparisons. -/
private def chain : R .prop :=
  .bindI 30 (.lit 0) (.bindI 31 (.iv 2) (.bindI 32 (.len (.seq 1))
    (.when_ (some 40) (.le (.iv 30) (.iv 31)) (.lt (.iv 31) (.iv 32)))))

theorem comparison_chain : (walk [1,2,3] chain [] 64).map Prod.fst = some (legal 1 2) := by
  simp [chain,legal,walk,pairWalk,lookup,allowedWitness,RadixSyntax.rangeAlias,RadixSyntax.rangeJoin]

theorem rejects_hidden_proof :
    (walk [1,2,3] (.when_ (some 40) (.le (.lit 0) (.iv 2))
      (.lt (.iv 40) (.len (.seq 1)))) [] 64).isNone = true := by
  simp [walk,lookup,allowedWitness,pairWalk]

theorem rejects_parameter_shadow :
    (walk [1,2,3] (.bindI 2 (.lit 0) (legal 1 2)) [] 64).isNone = true := by
  simp [walk,lookup]

end NativeProof.RadixRange
