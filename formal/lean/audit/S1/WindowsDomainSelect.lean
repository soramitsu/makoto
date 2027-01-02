import WindowsDomainAdmissible

/-! Filter the complete finite input list at the exact entry view.
    A supported false clause removes only this tuple. Every clause
    must be supported even after a false one, or the whole selection
    fails. Preserve order and multiplicity using a reverse accumulator. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def entryView (args : Tuple) : Goal.View :=
  ⟨Goal.inputs args,Goal.inputs args,.unit,fun _ => .unit⟩

def predicate (p : Schema.Program) (f : Func) (args : Tuple) : List Clause → Option Bool
  | [] => some true
  | c::cs => do
    guard (c.prop.ty = .Bool)
    let z ← Post.eval p f 64 (entryView args) c.prop
    let rest ← predicate p f args cs
    return decide (z = .bit true) && rest

variable {p : Schema.Program} {f : Func} {args : Tuple} {cs : List Clause} {b : Bool}
    {xs ys acc : List Tuple}

theorem predicateIff [Goal.Meaning] (ok : predicate p f args cs = some b) :
    b = true ↔ ∀ c ∈ cs, (Goal.mean p (entryView args) c.prop).yes := by
  induction cs generalizing b with
  | nil =>
    cases ok
    simp
  | cons c cs ih =>
    simp only [predicate,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,z,evaluated,rest,more,rfl⟩ := ok
    rw [Bool.and_eq_true,decide_eq_true_eq,ih more,List.forall_mem_cons,
      ← Post.sound evaluated,Post.trueImage]

def filterRev (p : Schema.Program) (f : Func) :
    List Tuple → List Tuple → Option (List Tuple)
  | [],acc => some acc.reverse
  | a::tail,acc => do
    let keep ← predicate p f a f.requires
    filterRev p f tail (if keep then a::acc else acc)

def select (p : Schema.Program) (f : Func) (xs : List Tuple) : Option (List Tuple) :=
  if f.requires.isEmpty then some xs else filterRev p f xs []

theorem filtered (ok : filterRev p f xs acc = some ys) :
    ys = acc.reverse ++ xs.filter (fun a => (predicate p f a f.requires).getD false) ∧
      ∀ a ∈ xs, ∃ keep, predicate p f a f.requires = some keep := by
  induction xs generalizing acc with
  | nil =>
    cases ok
    simp
  | cons a xs ih =>
    simp only [filterRev,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨keep,checked,tail⟩ := ok
    obtain ⟨eq,total⟩ := ih tail
    rw [List.forall_mem_cons]
    refine ⟨?_,⟨keep,checked⟩,total⟩
    cases keep <;> simp [eq,List.filter,checked]

theorem selected (ok : select p f xs = some ys) :
    ys.Sublist xs ∧ ∀ (m : Goal.Meaning) (args : Tuple), Goal.Within p f args →
      (args ∈ ys ↔ args ∈ xs ∧ @Goal.Requires m p f args) := by
  unfold select at ok
  split at ok
  · rename_i empty
    cases ok
    refine ⟨List.Sublist.refl _,?_⟩
    intro m a within
    simp [Goal.Requires,List.isEmpty_iff.mp empty,within]
  · obtain ⟨eq,total⟩ := filtered ok
    simp only [List.reverse_nil,List.nil_append] at eq
    rw [eq]
    refine ⟨List.filter_sublist,?_⟩
    intro m a within
    rw [List.mem_filter]
    by_cases mem : a ∈ xs
    · obtain ⟨keep,checked⟩ := total a mem
      simp only [checked,Option.getD_some,@predicateIff p f a f.requires keep m checked,
        Goal.Requires,within,true_and,entryView]
    · simp [mem]

theorem selectEmpty (p : Schema.Program) {f : Func} (empty : f.requires = []) (xs : List Tuple) :
    select p f xs = some xs := by
  simp [select,empty]

#print axioms predicateIff
#print axioms filtered
#print axioms selected
#print axioms selectEmpty
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
