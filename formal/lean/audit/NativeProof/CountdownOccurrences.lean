import audit.NativeProof.CountdownEmitted
import audit.NativeProof.CountdownGuardKeys

namespace NativeProof.CountdownOccurrences
open CountdownGuardKeys CountdownEmitted Descent RawGround DirectFormula

inductive Event where
  | guard (key : Nat) (term : Raw)
  | site (call : Call) (facts : List Triple)

private def sameGuard : GuardKey → GuardKey → Bool
  | .compare p a b,.compare q i j => p == q && a == i && b == j
  | .neg x,.neg y => sameGuard x y
  | .both a b,.both x y => sameGuard a x && sameGuard b y
  | _,_ => false

private theorem guard_eq (a b : GuardKey) (ok : sameGuard a b = true) : a=b := by
  induction a generalizing b with
  | compare op x y =>
    cases b <;> simp [sameGuard] at ok
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok; rfl
  | neg a ih =>
    cases b <;> simp [sameGuard] at ok
    rw [ih _ ok]
  | both a x ha hx =>
    cases b <;> simp [sameGuard] at ok
    rw [ha _ ok.1,hx _ ok.2]
  | other => cases b <;> simp [sameGuard] at ok

deriving instance DecidableEq for Call

/-- Each call stores the exact observed signed facts. At a branch, read the
guard event after the work evaluating the condition and before either arm. -/
inductive Linked (types : Types) (nodes : Nodes) : List Triple → Walk → Type where
  | empty : Linked types nodes scope .empty
  | site (call : Call) (facts : List Triple) (ok : facts = scope) : Linked types nodes scope (.site call)
  | pair (left : Linked types nodes scope a) (right : Linked types nodes scope b) : Linked types nodes scope (.pair a b)
  | branch (cond : Linked types nodes scope w) (k : Nat) (t : Raw)
      (matched : matchGuard types nodes nodes.length k t = some g)
      (left : Linked types nodes (scope ++ triples (guardFacts g true)) a)
      (right : Linked types nodes (scope ++ triples (guardFacts g false)) b) : Linked types nodes scope (.ite w g a b)

def events : Linked types nodes scope w → List Event
  | .empty => []
  | .site c fs _ => [.site c fs]
  | .pair a b => events a ++ events b
  | .branch g k t _ a b => events g ++ [.guard k t] ++ events a ++ events b

structure Parsed (types : Types) (nodes : Nodes) (scope : List Triple) (w : Walk) (input : List Event) where
  result : Linked types nodes scope w
  rest : List Event
  consumed : input = events result ++ rest

def scan (types : Types) (nodes : Nodes) (scope : List Triple) :
    (w : Walk) → (input : List Event) → Option (Parsed types nodes scope w input)
  | .empty, input => some ⟨.empty,input,rfl⟩
  | .site c, .site d facts :: more =>
    if hc : c=d then
      if hf : facts=scope then
        some ⟨.site c facts hf,more,by cases hc; rfl⟩
      else none
    else none
  | .site _,_ => none
  | .pair a b, input => do
    let x ← scan types nodes scope a input
    let y ← scan types nodes scope b x.rest
    return ⟨.pair x.result y.result,y.rest,by apply x.consumed.trans; simp only [events,List.append_assoc]; exact congrArg _ y.consumed⟩
  | .ite w g a b, input => do
    let cond ← scan types nodes scope w input
    match h : cond.rest with
    | .guard k term :: more =>
      match observed : matchGuard types nodes nodes.length k term with
      | none => none
      | some gg =>
        if eq : sameGuard gg g then
          let left ← scan types nodes (scope ++ triples (guardFacts g true)) a more
          let right ← scan types nodes (scope ++ triples (guardFacts g false)) b left.rest
          let built : Linked types nodes scope (.ite w g a b) :=
            .branch cond.result k term (observed.trans (congrArg some (guard_eq _ _ eq))) left.result right.result
          return ⟨built,right.rest,by
            apply cond.consumed.trans
            simp only [built,events,List.append_assoc,List.singleton_append]
            apply congrArg (events cond.result ++ ·)
            apply h.trans
            apply congrArg (Event.guard k term :: ·)
            exact left.consumed.trans (congrArg (events left.result ++ ·) right.consumed)⟩
        else none
    | _ => none

/-- Require a complete event log for the canonical emitted declaration. -/
def replay (types : Types) (nodes : Nodes) (own : Name) (budget : Nat) (env : CountdownEmitted.Env)
    (term : Input) (input : List Event) := do
  let r ← CountdownEmitted.run own budget env term
  let p ← scan types nodes [] r.tree input
  if p.rest.isEmpty then return (⟨r,p⟩ : (res : Result) × Parsed types nodes [] res.tree input) else none

def allSites (xs : List Event) : List (Call × List Triple) := xs.filterMap fun
  | .site c facts => some (c,facts) | .guard _ _ => none

theorem occurrence_count (l : Linked types nodes scope w) : (allSites (events l)).length = sites w := by
  induction l with
  | empty | site => rfl
  | pair _ _ a b => simp only [events,allSites,List.filterMap_append,List.length_append,sites] at *; omega
  | branch _ _ _ _ _ _ a b c =>
    simp [events,allSites,sites,List.filterMap_append] at *; omega

def active (env : RawGround.Env) : Linked types nodes scope w → List (Call × List Triple)
  | .empty => []
  | .site c facts _ => [(c,facts)]
  | .pair a b => active env a ++ active env b
  | .branch w _ t _ a b =>
    active env w ++ match original (nodes.length+2) t env with
      | some (.p true) => active env a | some (.p false) => active env b | _ => []

def valid (v : Nat → Int) (facts : List Triple) : Prop :=
  ∀ (r : Relation) (a b : Nat), (r,a,b) ∈ facts → holds r (v a) (v b)

private theorem add_facts (bound : Bindings types env v s) (linked : matchGuard types nodes nodes.length k t = some g)
    (taken : original (nodes.length+2) t env = some (.p p)) (outer : valid (CountdownGuardKeys.value types nodes v s) scope) :
    valid (CountdownGuardKeys.value types nodes v s) (scope ++ triples (guardFacts g p)) := by
  intro r i j member
  rcases List.mem_append.mp member with old | new
  · exact outer _ _ _ old
  · obtain ⟨fact,inside,ident⟩ := List.mem_map.mp new
    change (fact.relation,fact.left,fact.right) = (r,i,j) at ident
    simp only [Prod.mk.injEq] at ident
    obtain ⟨rfl,rfl,rfl⟩ := ident
    exact (scoped_facts _ _ _ _ _ _ _ _ _ bound linked p taken fact inside).2

/-- Source evaluation selects the recursive occurrences. Their emitted
branch tests select the same path and their observed facts hold. -/
theorem active_sound (l : Linked types nodes scope w) (bound : Bindings types env v s)
    (outer : valid (CountdownGuardKeys.value types nodes v s) scope) (c : Call) (facts : List Triple)
    (inside : (c,facts) ∈ active env l) : Reach (CountdownGuardKeys.value types nodes v s) c w ∧ valid (CountdownGuardKeys.value types nodes v s) facts := by
  induction l with
  | empty => contradiction
  | site call fs same =>
    simp only [active,List.mem_singleton,Prod.mk.injEq] at inside
    obtain ⟨rfl,rfl⟩ := inside; exact ⟨.here,same ▸ outer⟩
  | pair left right ha hb =>
    rcases List.mem_append.mp inside with a | b
    · obtain ⟨reach,h⟩ := ha outer a; exact ⟨.first reach,h⟩
    · obtain ⟨reach,h⟩ := hb outer b; exact ⟨.second reach,h⟩
  | branch cond k t checked left right hc ha hb =>
    rcases List.mem_append.mp inside with guardWork | other
    · obtain ⟨reach,h⟩ := hc outer guardWork; exact ⟨.cond reach,h⟩
    · have ⟨source,meaning⟩ := source_guard _ _ _ _ _ _ _ _ _ bound checked
      rename_i _ _ g _ _
      rw [source] at other
      cases testEq : test (CountdownGuardKeys.value types nodes v s) g with
      | true =>
        simp only [testEq] at other
        obtain ⟨reach,h⟩ := ha (add_facts bound checked (source.trans (by rw [testEq])) outer) other
        exact ⟨.yes (meaning.mpr testEq) reach,h⟩
      | false =>
        simp only [testEq] at other
        obtain ⟨reach,h⟩ := hb (add_facts bound checked (source.trans (by rw [testEq])) outer) other
        exact ⟨.no (fun yes => by have h := meaning.mp yes; rw [testEq] at h; contradiction) reach,h⟩

theorem replay_complete (types : Types) (nodes : Nodes) (own : Name) (budget : Nat) (locals : CountdownEmitted.Env)
    (term : Input) (input : List Event) (out : (r : Result) × Parsed types nodes [] r.tree input)
    (ok : replay types nodes own budget locals term input = some out) :
    requested own budget locals term = some out.1.tree ∧ input = events out.2.result ∧
    (allSites input).length = out.1.calls := by
  cases hr : CountdownEmitted.run own budget locals term with
  | none => simp [replay,hr] at ok
  | some r =>
    cases hs : scan types nodes [] r.tree input with
    | none => simp [replay,hr,hs] at ok
    | some p =>
      by_cases closed : p.rest = []
      · simp [replay,hr,hs,closed] at ok
        subst out
        have consumed : input = events p.result := by simpa [closed] using p.consumed
        exact ⟨(exact_calls hr).1,consumed, (congrArg (fun xs => (allSites xs).length) consumed).trans ((occurrence_count p.result).trans (exact_calls hr).2.symm)⟩
      · simp [replay,hr,hs,closed] at ok

theorem replayed_call (types : Types) (nodes : Nodes) (own : Name) (budget : Nat) (locals : CountdownEmitted.Env)
    (term : Input) (input : List Event) (out : (r : Result) × Parsed types nodes [] r.tree input)
    (ok : replay types nodes own budget locals term input = some out)
    (source : Bindings types env v s) (call : Call) (facts : List Triple)
    (reached : (call,facts) ∈ active env out.2.result) :
    requested own budget locals term = some out.1.tree ∧
    (allSites input).length = out.1.calls ∧ Reach (CountdownGuardKeys.value types nodes v s) call out.1.tree ∧
    valid (CountdownGuardKeys.value types nodes v s) facts := by
  have ⟨original,_,count⟩ := replay_complete _ _ _ _ _ _ _ out ok
  exact ⟨original,count,active_sound out.2.result source (by simp [valid]) call facts reached⟩

end NativeProof.CountdownOccurrences
