import Join

/-! Version allocation at the arbitrary pre-head of §2.6. The inputs
    describe the modified roots and the structural initialization masks of
    all incoming back edges (including continues to this depth). The
    separate round proof must justify these summaries on every such path. -/
namespace Makoto.S1.Cuts

open Join

variable {A V : Type} {n i j : Nat}

structure Layout (A : Type) (n : Nat) where
  width : Nat
  before : Nat → Option (Fin n)
  modified : Nat → Bool
  incoming : List (Nat → Bool)
  wf : Nat → A → Prop
  slice : Nat → Bool
  len : A → Nat

variable {c : Layout A n} {ρ σ : Valuation A} {s t : Store A}

def live (c : Layout A n) (i : Nat) : Bool :=
  (c.before i).isSome && c.incoming.all fun edge => edge i

theorem intersection : live c i = true ↔
    (∃ v, c.before i = some v) ∧ ∀ edge ∈ c.incoming, edge i = true := by
  simp only [live,Bool.and_eq_true,Option.isSome_iff_exists,List.all_eq_true]

-- This order is also the order of the two passes that emit facts.
def fresh (c : Layout A n) : List Nat :=
  (List.range c.width).filter fun i => c.modified i && live c i

theorem mem_fresh : i ∈ fresh c ↔ i < c.width ∧ c.modified i = true ∧ live c i = true := by
  simp [fresh]

theorem increasing (c : Layout A n) : (fresh c).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

def version (c : Layout A n) (i : Nat) := n + (fresh c).idxOf i

private theorem lookup {xs : List Nat} (mem : i ∈ xs) : xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = i
    · subst x
      simp
    · have found : i ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,ih found]

theorem inverse (mem : i ∈ fresh c) : (fresh c)[version c i - n]? = some i := by
  rw [version,Nat.add_sub_cancel_left]
  exact lookup mem

theorem distinct (a : i ∈ fresh c) (b : j ∈ fresh c)
    (eq : version c i = version c j) : i = j := by
  have h := inverse a
  rw [eq,inverse b] at h
  exact (Option.some.inj h).symm

def output (c : Layout A n) (i : Nat) : Option Nat :=
  if c.modified i then
    if live c i then some (version c i) else none
  else (c.before i).map Fin.val

theorem unaffected (h : c.modified i = false) :
    output c i = (c.before i).map Fin.val := by simp [output,h]

theorem modified (h : c.modified i = true) :
    (output c i).isSome = true ↔ live c i = true := by
  cases init : live c i <;> simp [output,h,init]

theorem allocated (mem : i ∈ fresh c) :
    output c i = some (version c i) ∧ n ≤ version c i ∧ version c i < n + (fresh c).length := by
  obtain ⟨_,h,l⟩ := mem_fresh.mp mem
  simp [output,h,l,version,List.idxOf_lt_length_iff,mem]

def extend (c : Layout A n) (s : Store A) (ρ : Valuation A) : Valuation A := fun j =>
  if j < n then ρ j else ((fresh c)[j-n]?.bind s).getD (ρ j)

theorem history (c : Layout A n) (s : Store A) (ρ : Valuation A) :
    restrict n (extend c s ρ) = restrict n ρ := by
  funext j
  exact if_pos j.isLt

-- Clauses checked on entry belong only to that step. The cut contributes
-- all fresh well-formedness facts first, then the slice lengths.
def facts (c : Layout A n) : List (Fact A) :=
  (fresh c).map (fun i σ => c.wf i (σ (version c i))) ++
  ((fresh c).filter c.slice).map (fun i σ =>
    ∀ j, c.before i = some j → c.len (σ (version c i)) = c.len (σ j))

-- Only a local with a current version may appear in an invariant or rank.
def visible (c : Layout A n) (s : Store A) : Store A := fun i =>
  if i < c.width ∧ (output c i).isSome = true then s i else none

def current (c : Layout A n) (σ : Valuation A) : Store A := fun i =>
  if i < c.width then (output c i).map σ else none

theorem readback (h : Matches c.width s σ (output c)) : current c σ = visible c s := by
  funext i
  by_cases hi : i < c.width
  · cases out : output c i with
    | none => simp [visible,current,hi,out]
    | some j => simp [visible,current,hi,out,h i hi j out]
  · simp [visible,current,hi]

structure AtHead (c : Layout A n) (ρ : Valuation A) (s : Store A) : Prop where
  unchanged : ∀ i, i < c.width → c.modified i = false →
    ∀ j, c.before i = some j → s i = some (ρ j)
  arbitrary : ∀ i ∈ fresh c, ∃ x, s i = some x ∧ c.wf i x ∧
    (c.slice i = true → ∀ j, c.before i = some j → c.len x = c.len (ρ j))

def Initial (c : Layout A n) (ρ : Valuation A) (s : Store A) : Prop :=
  ∀ i, i < c.width → ∀ j, c.before i = some j → s i = some (ρ j) ∧ c.wf i (ρ j)

theorem entry (start : Initial c ρ s) : AtHead c ρ s := by
  refine ⟨fun i hi _ j h => (start i hi j h).1, ?_⟩
  intro i mem
  obtain ⟨hi,_,h⟩ := mem_fresh.mp mem
  obtain ⟨j,hj⟩ := (intersection.mp h).1
  obtain ⟨bound,valid⟩ := start i hi j hj
  exact ⟨_,bound,valid,fun _ k hk => by cases Option.some.inj (hj.symm.trans hk); rfl⟩

-- Each normal fallthrough or Continue supplies its own incoming mask.
-- Size preservation compares the next state to the preceding pre-head.
def BackEdge (c : Layout A n) (s t : Store A) : Prop :=
  (∀ i, i < c.width → c.modified i = false → t i = s i) ∧
  (∃ edge ∈ c.incoming, ∀ i, i < c.width → edge i = true → ∃ x, t i = some x ∧ c.wf i x) ∧
  ∀ i, i < c.width → c.slice i = true → ∀ x y,
    s i = some x → t i = some y → c.len y = c.len x

theorem backedge (prev : AtHead c ρ s) (next : BackEdge c s t) : AtHead c ρ t := by
  obtain ⟨keep,⟨edge,taken,init⟩,size⟩ := next
  refine ⟨fun i hi fixed j h => (keep i hi fixed).trans (prev.unchanged i hi fixed j h), ?_⟩
  intro i mem
  obtain ⟨hi,_,all⟩ := mem_fresh.mp mem
  obtain ⟨x,hx,valid⟩ := init i hi ((intersection.mp all).2 edge taken)
  obtain ⟨old,ho,_,len⟩ := prev.arbitrary i mem
  exact ⟨x,hx,valid,fun sl j h => (size i hi sl old x ho hx).trans (len sl j h)⟩

private theorem installed (h : AtHead c ρ s) (mem : i ∈ fresh c) :
    s i = some (extend c s ρ (version c i)) := by
  obtain ⟨x,hx,_⟩ := h.arbitrary i mem
  simp [extend,Nat.not_lt.mpr (allocated mem).2.1,inverse mem,hx]

/-- Exactly the represented pre-head states satisfy the frame and cut
    requirements. The complete history remains fixed even when an old
    version belongs to a modified local. -/
theorem cut : AtHead c ρ s ↔ ∃ σ,
    restrict n σ = restrict n ρ ∧ Matches c.width s σ (output c) ∧
    ∀ f ∈ facts c, f σ := by
  constructor
  · intro h
    let σ := extend c s ρ
    have old : restrict n σ = restrict n ρ := history _ _ _
    refine ⟨σ,old,?_,?_⟩
    · intro i hi j hj
      cases m : c.modified i with
      | false =>
        rw [unaffected m] at hj
        obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hj
        exact (h.unchanged i hi m k hk).trans (congrArg some (congrFun old.symm k))
      | true =>
        have init := (modified m).mp (by rw [hj]; rfl)
        have mem := mem_fresh.mpr ⟨hi,m,init⟩
        cases Option.some.inj (hj.symm.trans (allocated mem).1)
        exact installed h mem
    · intro f hf
      simp only [facts,List.mem_append,List.mem_map,List.mem_filter] at hf
      rcases hf with ⟨i,mem,rfl⟩ | ⟨i,⟨mem,sl⟩,rfl⟩
      · obtain ⟨x,hx,wf,_⟩ := h.arbitrary i mem
        have eq : x = σ (version c i) := Option.some.inj (hx.symm.trans (installed h mem))
        exact eq ▸ wf
      · intro j hj
        obtain ⟨x,hx,_,len⟩ := h.arbitrary i mem
        have eq : x = σ (version c i) := Option.some.inj (hx.symm.trans (installed h mem))
        have kept : σ j = ρ j := congrFun old j
        rw [← eq,kept]
        exact len sl j hj
  · rintro ⟨σ,old,layout,valid⟩
    refine ⟨?_,?_⟩
    · intro i hi fixed j hj
      have out : output c i = some j.val := by rw [unaffected fixed,hj]; rfl
      exact (layout i hi _ out).trans (congrArg some (congrFun old j))
    · intro i mem
      refine ⟨_,layout i (mem_fresh.mp mem).1 _ (allocated mem).1,?_,?_⟩
      · exact valid _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,mem,rfl⟩))
      · intro sl j hj
        have kept : σ j = ρ j := congrFun old j
        rw [← kept]
        exact valid _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨mem,sl⟩,rfl⟩)) j hj

structure Clause (A : Type) where
  defined : Store A → Prop
  claim : Store A → Prop

structure Contract (A : Type) where
  clauses : List (Clause A)
  measureDefined : Store A → Prop
  order : Order (Store A)

-- On entry and back edges each clause must be proved before it is
-- available to the remainder. At an arbitrary pre-head it is assumed,
-- but only after its definedness obligation.
def verify (s : Store A) : List (Clause A) → Prop
  | [] => True
  | a :: rest => a.defined s ∧ a.claim s ∧ (a.claim s → verify s rest)

def assumeEach (s : Store A) (tail : Prop) : List (Clause A) → Prop
  | [] => tail
  | a :: rest => a.defined s ∧ (a.claim s → assumeEach s tail rest)

def claims (s : Store A) (cs : List (Clause A)) := ∀ a ∈ cs, a.claim s

private theorem verified {cs : List (Clause A)} (h : verify s cs) : claims s cs := by
  induction cs with
  | nil => simp [claims]
  | cons a cs ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact h.2.1
    · exact ih (h.2.2 h.2.1) b mem

private theorem discharge {cs : List (Clause A)} {P : Prop}
    (h : assumeEach s P cs) (proved : claims s cs) : P := by
  induction cs with
  | nil => exact h
  | cons a cs ih =>
    exact ih (h.2 (proved a List.mem_cons_self))
      (fun b mem => proved b (List.mem_cons_of_mem a mem))

def invariant (c : Layout A n) (ρ : Valuation A) (k : Contract A) (s : Store A) : Prop :=
  AtHead c ρ s ∧ claims (visible c s) k.clauses

def order (c : Layout A n) (k : Contract A) : Order (Store A) :=
  ⟨_,InvImage.wf (visible c) k.order.wf⟩

-- The saved source precedes the head. A break, return or false test
-- transfers the actual post-head state without assuming its invariant.
def post (c : Layout A n) (k : Contract A) (total : Bool) (saved s : Store A)
    (q : Post (Store A) V) : Post (Store A) V := fun t x =>
  if back x then
    BackEdge c s t ∧ verify (visible c t) k.clauses ∧
      (total = true → k.measureDefined (visible c t) ∧ k.order.less (visible c t) saved)
  else q t (unwind x)

variable {p : Program (Store A) V} {caller : Nat × Store A}
  {k : Contract A} {round : Code (Store A) V} {q : Post (Store A) V}

def Goals (p : Program (Store A) V) (caller : Nat × Store A) (c : Layout A n)
    (ρ : Valuation A) (k : Contract A) (round : Code (Store A) V)
    (q : Post (Store A) V) (s : Store A) : Prop :=
  let total := (p.lookup caller.1).total
  Initial c ρ s ∧ verify (visible c s) k.clauses ∧
  ∀ σ, restrict n σ = restrict n ρ → (∀ f ∈ facts c, f σ) →
    assumeEach (current c σ)
      ((total = true → k.measureDefined (current c σ)) ∧
        ∀ u, Matches c.width u σ (output c) →
          Forward.establishes (Forward.emit p caller round)
            (post c k total (current c σ) u q) u) k.clauses

theorem wp_cut (h : Goals p caller c ρ k round q s) :
    wp p caller (.loop (invariant c ρ k) (order c k) round) q s := by
  obtain ⟨init,start,arbitrary⟩ := h
  refine ⟨⟨entry init,verified start⟩,?_⟩
  intro u ih
  obtain ⟨σ,old,layout,exported⟩ := cut.mp ih.1
  have saved := readback layout
  have inv : claims (current c σ) k.clauses := saved.symm ▸ ih.2
  have body := (discharge (arbitrary σ old exported) inv).2 u layout
  apply (Forward.exact_wp _ _ _ _ _).mp
  refine ⟨body.1,?_⟩
  intro t x path
  have next := body.2 t x path
  rw [post,saved] at next
  rw [loopPost]
  cases repeatRound : back x with
  | false => simpa [repeatRound] using next
  | true =>
    rw [if_pos repeatRound] at next
    exact ⟨⟨backedge ih.1 next.1,verified next.2.1⟩,fun total => (next.2.2 total).2⟩

theorem forward (h : Goals p caller c ρ k round q s) :
    Forward.establishes (Forward.emit p caller (.loop (invariant c ρ k) (order c k) round)) q s :=
  (Forward.exact_wp _ _ _ _ _).mpr (wp_cut h)

namespace Controls

private def allLive (_ : Nat) := true
private def missed (i : Nat) := i != 2

-- Local 2 was moved on a continue edge, local 4 is absent only on entry.
-- 0 retains its old version. 1 and 3 get consecutive new versions.
private def sample : Layout (List Nat) 4 :=
  ⟨5,fun i => if h : i < 4 then some ⟨i,h⟩ else none,
    fun i => i != 0,[allLive,missed],fun _ _ => True,fun i => i == 3,List.length⟩

example : (List.range 5).map (output sample) =
    [some 0,some 4,none,some 5,none] := by decide
example : output { sample with incoming := [allLive] } 2 ≠ output sample 2 := by decide
example : output { sample with incoming := [] } 4 = none := by decide

private def before : Valuation (List Nat) := fun _ => [1]
private def changed (slice : List Nat) : Store (List Nat) :=
  fun i => if i == 3 then some slice else if i == 1 then some [2] else some [1]

-- The array contents can change, but the length of a slice cannot.
example : ¬ AtHead sample before (changed []) := by
  intro h
  obtain ⟨x,hx,_,size⟩ := h.arbitrary 3 (by decide)
  have bad := size rfl 3 rfl
  cases Option.some.inj hx
  contradiction

example : ¬ BackEdge sample (changed [2]) (fun _ => some [9]) := by
  intro h
  have bad := h.1 0 (by decide) rfl
  contradiction

private def counter : Layout Nat 1 :=
  ⟨1,fun _ => some 0,fun _ => true,[allLive],fun _ _ => True,fun _ => false,id⟩

private def atCounter (n : Nat) : Store Nat := fun _ => some n
private def count (s : Store Nat) := (s 0).getD 0
private def spec : Contract Nat :=
  ⟨[⟨fun _ => True,fun s => (s 0).isSome = true⟩],fun _ => True,measureOrder count⟩
private def dec : Code (Store Nat) Nat :=
  .branch (fun s => decide (0 < count s))
    (.seq (.act (.checked (fun s => .ok (atCounter (count s - 1))))) (.cont 0))
    (.brk 0)

-- The saved measure at a continue must be the counter at the arbitrary
-- pre-head. No equality with the original entry counter is required.
theorem countdown (p : Program (Store Nat) Nat) (caller : Nat × Store Nat) (n : Nat) :
    Goals p caller counter (fun _ => n) spec dec
      (fun t x => t 0 = some 0 ∧ x = .next) (atCounter n) := by
  refine ⟨fun _ _ _ _ => ⟨rfl,trivial⟩,⟨trivial,rfl,fun _ => trivial⟩,?_⟩
  intro σ _ _
  refine ⟨trivial,fun _ => ⟨fun _ => trivial,?_⟩⟩
  intro u layout
  have stored : u 0 = some (σ 1) := layout 0 (by decide) 1 rfl
  have val : count u = σ 1 := by simp [count,stored]
  apply (Forward.exact_wp _ _ _ _ _).mpr
  rw [dec,wp]
  constructor
  · intro yes
    have pos := of_decide_eq_true yes
    rw [wp,wp]
    refine ⟨⟨_,rfl⟩,?_⟩
    intro t eq
    change Except.ok (atCounter (count u - 1)) = (Except.ok t : Except Fault _) at eq
    cases eq
    rw [thenPost,wp]
    refine ⟨⟨?_,⟨allLive,List.mem_cons_self,fun _ _ _ => ⟨_,rfl,trivial⟩⟩,?_⟩,
      ⟨trivial,rfl,fun _ => trivial⟩,fun _ => ⟨trivial,?_⟩⟩
    · intro i _ fixed
      contradiction
    · intro i _ sl
      contradiction
    · change count u - 1 < σ 1
      omega
  · intro no
    have zero := of_decide_eq_false no
    exact ⟨stored.trans (congrArg some (show σ 1 = 0 by omega)),rfl⟩

-- Reusing the entry value as m₀ would prove 0 < 1 on this edge.
-- The actual saved value is 0, and the unchanged counter fails descent.
theorem stationary (p : Program (Store Nat) Nat) (caller : Nat × Store Nat)
    (total : (p.lookup caller.1).total = true) :
    ¬ Goals p caller counter (fun _ => 1) spec (.cont 0)
      (fun _ _ => True) (atCounter 1) := by
  intro h
  have reached : AtHead counter (fun _ => 1) (atCounter 0) := by
    refine ⟨?_,fun _ _ => ⟨0,rfl,trivial,?_⟩⟩
    · intro i _ fixed
      contradiction
    · intro sl
      contradiction
  obtain ⟨σ,old,layout,exported⟩ := cut.mp reached
  have saved := readback layout
  have good : claims (current counter σ) spec.clauses := by
    rw [saved]
    exact verified ⟨trivial,rfl,fun _ => trivial⟩
  have body := (discharge (h.2.2 σ old exported) good).2 _ layout
  have stuck := body.2 (atCounter 0) (.cont 0) ⟨rfl,rfl⟩
  rw [saved] at stuck
  have bad : 0 < (0 : Nat) := (stuck.2.2 total).2
  contradiction

end Controls

end Makoto.S1.Cuts
