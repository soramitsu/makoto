import MixedAdapter
import ArrayGoals
import ArrayRows
import ArrayPairs

/-! The disjointness rows of a mixed call. Compare projections in Core
argument order, stopping at the first difference in local slot IDs,
field IDs or variant tags. The slot map supplies the current symbolic
binder of each local. No difference means that one path is a prefix,
including when the two paths coincide. -/
namespace Makoto.S1.Mixed.Paths
open Loans ArrayCall
open Projection hiding separate

variable {slot : Nat → Nat} {ρ : Env} {s : Frame} {gs : List Loan}
    {g h : Loan} {ps qs : List Proj} {p : Plan} {ts : Facts} {c : Context} {j : Nat}

def terminal : List Proj → Bool
  | [] => true
  | .range .. :: ps => ps.isEmpty
  | _ :: ps => terminal ps

def Terminal (gs : List Loan) : Prop := ∀ g ∈ gs, terminal g.place.path = true

def uses : Proj → Nat → Prop
  | .index i,k => k = i
  | .range l h,k => k = l ∨ k = h
  | _,_ => False

def Loaded (slot : Nat → Nat) (ρ : Env) (s : Frame) (i : Nat) : Prop :=
  ∃ k, index s i = some k ∧ ρ.ints (slot i) = ↑k

def AlignedPath (slot : Nat → Nat) (ρ : Env) (s : Frame) (ps : List Proj) : Prop :=
  ∀ a ∈ ps, ∀ i, uses a i → Loaded slot ρ s i

def Aligned (slot : Nat → Nat) (ρ : Env) (s : Frame) (gs : List Loan) : Prop :=
  ∀ g ∈ gs, AlignedPath slot ρ s g.place.path

def first (slot : Nat → Nat) : List Proj → List Proj → Option Facts
  | .field i :: ps, .field j :: qs | .variant i :: ps, .variant j :: qs =>
    if i = j then first slot ps qs else some []
  | .deref :: ps, .deref :: qs => first slot ps qs
  | .index i :: ps, .index j :: qs =>
    if i = j then first slot ps qs else some [.ne (.iv (slot i)) (.iv (slot j))]
  | .index i :: _, [.range l h] | [.range l h], .index i :: _ =>
    some [outside (slot i) (slot l) (slot h)]
  | [.range a b], [.range c d] =>
    if a = c ∧ b = d then none
    else some [apartTerm [.range (slot a) (slot b)] [.range (slot c) (slot d)]]
  | _,_ => none

def pair (slot : Nat → Nat) (g h : Loan) : Option Facts :=
  if g.place.root == h.place.root && (g.exclusive || h.exclusive) then
    first slot g.place.path h.place.path
  else some []

private def join (a b : Option Facts) : Option Facts := do return (← a) ++ (← b)

def against (slot : Nat → Nat) (g : Loan) : List Loan → Option Facts
  | [] => some []
  | h :: gs => join (pair slot g h) (against slot g gs)

def collect (slot : Nat → Nat) : List Loan → Option Facts
  | [] => some []
  | g :: gs => join (against slot g gs) (collect slot gs)

def terms (slot : Nat → Nat) (gs : List Loan) : Option Facts :=
  if gs.all (fun g => terminal g.place.path) then collect slot gs else none

def Satisfied (ρ : Env) (result : Option Facts) : Prop :=
  ∃ ts, result = some ts ∧ Holds ρ ts

private theorem join_iff {a b : Option Facts} :
    Satisfied ρ (join a b) ↔ Satisfied ρ a ∧ Satisfied ρ b := by
  cases a <;> cases b <;> simp [Satisfied,join,holds_append]

private theorem mixed_iff {i l h : Nat} (pos : Loaded slot ρ s i)
    (left : Loaded slot ρ s l) (right : Loaded slot ρ s h) :
    separate s (.index i :: ps) [.range l h] = true ↔
      Satisfied ρ (some [outside (slot i) (slot l) (slot h)]) := by
  obtain ⟨k,idx,val⟩ := pos
  obtain ⟨lo,a,loVal⟩ := left
  obtain ⟨hi,b,hiVal⟩ := right
  change (match index s i,index s l,index s h with
    | some u,some v,some w => u < v || w ≤ u
    | _,_,_ => false) = true ↔ _
  simp [idx,a,b,Satisfied,holds_cons,holds_nil,outside,E.eval,val,loVal,hiVal]

private theorem ranges_iff {a b c d : Nat} (la : Loaded slot ρ s a)
    (ra : Loaded slot ρ s b) (lb : Loaded slot ρ s c) (rb : Loaded slot ρ s d) :
    separate s [.range a b] [.range c d] = true ↔
      Satisfied ρ (first slot [.range a b] [.range c d]) := by
  obtain ⟨lo₁,ha,va⟩ := la
  obtain ⟨hi₁,hb,vb⟩ := ra
  obtain ⟨lo₂,hc,vc⟩ := lb
  obtain ⟨hi₂,hd,vd⟩ := rb
  by_cases same : a = c ∧ b = d
  · simp [separate,first,same,Satisfied]
  simp [separate,first,same,Satisfied,holds_cons,holds_nil,apartTerm,E.eval,Kind.denote,
    ha,hb,hc,hd,va,vb,vc,vd]
  omega


private theorem aligned_tail {a : Proj} (ok : AlignedPath slot ρ s (a :: ps)) :
    AlignedPath slot ρ s ps :=
  fun u mem => ok u (List.mem_cons_of_mem _ mem)

theorem first_iff (left : AlignedPath slot ρ s ps) (right : AlignedPath slot ρ s qs) :
    separate s ps qs = true ↔ Satisfied ρ (first slot ps qs) := by
  induction ps generalizing qs with
  | nil => simp [separate,first,Satisfied]
  | cons a ps ih =>
    cases qs with
    | nil => cases a <;> simp [separate,first,Satisfied]
    | cons b qs =>
      have next := ih (aligned_tail left) (aligned_tail right)
      have l := left a List.mem_cons_self
      have r := right b List.mem_cons_self
      cases a <;> cases b
      case field.field i j | variant.variant i j =>
        by_cases eq : i = j
        · subst j
          simpa only [separate,first,bne_self_eq_false,Bool.false_or,if_pos rfl] using next
        simp [separate,first,eq,Satisfied,holds_nil]
      case deref.deref => exact next
      case index.index i j =>
        by_cases eq : i = j
        · subst j
          simpa only [separate,first,if_pos rfl] using next
        obtain ⟨k,hi,vi⟩ := l i rfl
        obtain ⟨m,hj,vj⟩ := r j rfl
        simp [separate,first,eq,hi,hj,Satisfied,holds_cons,holds_nil,E.eval,Kind.denote,vi,vj]
        omega
      case index.range i u v =>
        cases qs with
        | nil => exact mixed_iff (ps := ps) (l i rfl) (r u (Or.inl rfl)) (r v (Or.inr rfl))
        | cons => simp [separate,first,Satisfied]
      case range.index u v i =>
        cases ps with
        | nil => exact mixed_iff (ps := qs) (r i rfl) (l u (Or.inl rfl)) (l v (Or.inr rfl))
        | cons => simp [separate,first,Satisfied]
      case range.range u v a b =>
        cases ps <;> cases qs
        case nil.nil =>
          exact ranges_iff (l u (Or.inl rfl)) (l v (Or.inr rfl)) (r a (Or.inl rfl)) (r b (Or.inr rfl))
        all_goals simp [separate,first,Satisfied]
      all_goals simp [separate,first,Satisfied]


theorem pair_iff (left : AlignedPath slot ρ s g.place.path)
    (right : AlignedPath slot ρ s h.place.path) :
    apart s g h = true ↔ Satisfied ρ (pair slot g h) := by
  by_cases same : g.place.root = h.place.root
  · cases a : g.exclusive <;> cases b : h.exclusive <;>
      simp [apart,pair,same,a,b,first_iff left right] <;> simp [Satisfied,holds_nil]
  simp [apart,pair,same,Satisfied,holds_nil]

private theorem against_iff (left : AlignedPath slot ρ s g.place.path)
    (right : Aligned slot ρ s gs) :
    gs.all (apart s g) = true ↔ Satisfied ρ (against slot g gs) := by
  induction gs with
  | nil => simp [against,Satisfied,holds_nil]
  | cons h gs ih =>
    have tail := fun u (mem : u ∈ gs) => right u (List.mem_cons_of_mem _ mem)
    rw [against,join_iff,List.all_cons,Bool.and_eq_true,ih tail,
      pair_iff left (right h List.mem_cons_self)]

theorem collect_iff (ok : Aligned slot ρ s gs) :
    pairs s gs = true ↔ Satisfied ρ (collect slot gs) := by
  induction gs with
  | nil => simp [collect,pairs,Satisfied,holds_nil]
  | cons g gs ih =>
    have tail := fun u (mem : u ∈ gs) => ok u (List.mem_cons_of_mem _ mem)
    rw [collect,join_iff,pairs,Bool.and_eq_true,ih tail,
      against_iff (ok g List.mem_cons_self) tail]

theorem pairs_iff (ok : Aligned slot ρ s gs) :
    Terminal gs ∧ pairs s gs = true ↔ ∃ ts, terms slot gs = some ts ∧ Holds ρ ts := by
  rw [collect_iff ok,terms]
  by_cases shape : Terminal gs
  · rw [if_pos (List.all_eq_true.mpr shape),and_iff_right shape]
    rfl
  rw [if_neg (fun yes => shape (List.all_eq_true.mp yes))]
  simp [shape]

private theorem still {g : Loan} {a : Proj} {i : Nat}
    (checked : p.check s = true) (seen : g ∈ p.loans)
    (atPath : a ∈ g.place.path) (used : uses a i) :
    caller s p i = s i := by
  simp only [Plan.check,Bool.and_eq_true,List.all_eq_true] at checked
  have keep : p.moved i = false := by
    apply List.any_eq_false.mpr
    intro y mem
    have iso := checked.1.1.2 y mem g seen
    cases op : y.2 with
    | const v => simp [moving]
    | copy k => simp [moving]
    | move k =>
      simp only [op,isolated,Bool.and_eq_true,List.all_eq_true] at iso
      have off := iso.2 a atPath
      cases a <;> simp [away,uses,moving] at off used ⊢ <;> grind
  simp [caller,keep]

theorem Aligned.caller (ok : Aligned slot ρ s p.loans) (checked : p.check s = true) :
    Aligned slot ρ (Mixed.caller s p) p.loans := by
  intro g mem a pos i used
  obtain ⟨k,read,value⟩ := ok g mem a pos i used
  refine ⟨k,?_,value⟩
  simpa only [index,still checked mem pos used] using read


theorem numbered_pairs (checked : p.check s = true) (ok : Aligned slot ρ s p.loans)
    (generated : terms slot p.loans = some ts) (valid : Valid (numbered c j "disjoint" ts))
    (facts : Holds ρ c.facts) : pairs (caller s p) p.loans = true :=
  ((pairs_iff (ok.caller checked)).mpr ⟨ts,generated,numbered_holds valid facts⟩).2

theorem ready (checked : p.check s = true) (ok : Aligned slot ρ s p.loans)
    (generated : terms slot p.loans = some ts) (valid : Valid (numbered c j "disjoint" ts))
    (facts : Holds ρ c.facts)
    (values : ∀ b ∈ p.values, ∃ x t, operand s b.2 = some (x,t))
    (fixed : stable p.loans = true)
    (reads : ∀ l ∈ p.loans, ∃ x, read (caller s p) l = some x) : Ready s p :=
  ⟨checked,values,numbered_pairs checked ok generated valid facts,fixed,reads⟩

theorem prepared (checked : p.check s = true) (ok : Aligned slot ρ s p.loans)
    (generated : terms slot p.loans = some ts) (valid : Valid (numbered c j "disjoint" ts))
    (facts : Holds ρ c.facts)
    (values : ∀ b ∈ p.values, ∃ x t, operand s b.2 = some (x,t))
    (fixed : stable p.loans = true)
    (reads : ∀ l ∈ p.loans, ∃ x, read (caller s p) l = some x) :
    ∃ entry, prepare s p = some (caller s p,entry) ∧ Bound s p entry :=
  (ready checked ok generated valid facts values fixed reads).prepare

variable {n : Nat}

theorem array_aligned (ok : ∀ g ∈ gs, Linked ρ s n g) : Aligned id ρ s gs := by
  have loaded (i : Nat) (aligned : ArrayCall.Aligned ρ s i) : Loaded id ρ s i :=
    ⟨_,aligned.1,(Int.toNat_of_nonneg aligned.2).symm⟩
  intro l mem a atPath i used
  obtain ⟨shape,links⟩ := ok l mem
  cases shape with
  | @elem f ex pos k idx hk =>
    simp [Window.atIndex] at atPath
    subst a
    change i = pos at used
    subst i
    exact loaded _ links
  | range f ex r left right ord bound =>
    simp [Window.slice] at atPath
    subst a
    change i = r.start ∨ i = r.stop at used
    change ArrayCall.Aligned ρ s r.start ∧ ArrayCall.Aligned ρ s r.stop at links
    rcases used with rfl | rfl
    · exact loaded _ links.1
    exact loaded _ links.2

private theorem array_pair (left : Linked ρ s n g) (right : Linked ρ s n h)
    (fresh : freshPair g h = true) (rows : Holds ρ (pairTerm g h)) :
    pair id g h = some (pairTerm g h) := by
  have vg := left.valid
  have vh := right.valid
  rw [pair,vg.root_eq,vh.root_eq,pairTerm]
  simp only [beq_self_eq_true,Bool.true_and]
  split
  · rename_i active
    rw [freshPair,if_pos active] at fresh
    rw [pairTerm,if_pos active,holds_cons] at rows
    cases vg with
    | @elem f ex i k idx hk =>
      cases vh with
      | @elem j ey l m pos hm =>
        have test : ρ.ints i ≠ ρ.ints l := rows.1
        have ne : i ≠ l := fun eq => test (congrArg ρ.ints eq)
        simp [Window.atIndex,first,ne,apartTerm]
      | range => rfl
    | range f ex r left right ord bound =>
      cases vh with
      | elem => rfl
      | range =>
        simp [Window.slice,paths] at fresh
        simp [Window.slice,first]
        grind
  · rfl


private theorem array_against (left : Linked ρ s n g) (ok : ∀ h ∈ gs, Linked ρ s n h)
    (fresh : gs.all (freshPair g) = true) (rows : Holds ρ (gs.flatMap (pairTerm g))) :
    against id g gs = some (gs.flatMap (pairTerm g)) := by
  induction gs with
  | nil => rfl
  | cons h gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at fresh
    rw [List.flatMap_cons,holds_append] at rows
    have rest := fun u (mem : u ∈ gs) => ok u (List.mem_cons_of_mem _ mem)
    rw [against,array_pair left (ok h List.mem_cons_self) fresh.1 rows.1,ih rest fresh.2 rows.2]
    rfl

/-- In the decoded array-call fragment all roots are slot zero and the
checked slots already carry their corresponding binder ordinals. The
full projection generator produces exactly that fragment's ordered rows. -/
theorem array_terms (ok : ∀ g ∈ gs, Linked ρ s n g) (fresh : distinct gs = true)
    (rows : Holds ρ (pairTerms gs)) : terms id gs = some (pairTerms gs) := by
  have shape : Terminal gs := by
    intro g mem
    cases (ok g mem).valid <;> rfl
  rw [terms,if_pos (List.all_eq_true.mpr shape)]
  clear shape
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [distinct,Bool.and_eq_true] at fresh
    rw [pairTerms,holds_append] at rows
    have rest := fun u (mem : u ∈ gs) => ok u (List.mem_cons_of_mem _ mem)
    rw [collect,array_against (ok g List.mem_cons_self) rest fresh.1 rows.1,
      ih rest fresh.2 rows.2]
    rfl


namespace Controls

-- At depth four, slot 1 agrees. The next array level supplies the first
-- difference. The final field IDs do not rescue aliasing index values.
private def nested (tail : List Proj) : List Proj :=
  [.deref,.variant 2,.field 0,.index 1,.field 3] ++ tail

private def borrow (formal : Nat) (ex : Bool) (tail : List Proj) : Loan :=
  ⟨formal,⟨0,nested tail⟩,ex,false⟩

private def mutElem := borrow 3 true [.index 4,.field 0]
private def mutRange := borrow 2 true [.range 5 6]
private def sharedElem := borrow 1 false [.index 7,.field 1]
private def sharedRange := borrow 0 false [.range 8 9]
private def otherRoot : Loan := ⟨4,⟨12,[]⟩,true,false⟩
private def shifted (i : Nat) := i + 10

private def sample (x : Int) : Frame
  | 1 | 4 => some (.num .usize 0)
  | 5 => some (.num .usize 1)
  | 6 => some (.num .usize 2)
  | 7 => some (.num .usize x)
  | 8 => some (.num .usize 3)
  | 9 => some (.num .usize 4)
  | _ => none

theorem inventory :
    terms shifted [mutElem,mutRange,otherRoot,sharedElem,sharedRange] = some [
      outside 14 15 16,.ne (.iv 14) (.iv 17),outside 14 18 19,
      outside 17 15 16,apartTerm [.range 15 16] [.range 18 19]] ∧
    pairs (sample 3) [mutElem,mutRange,otherRoot,sharedElem,sharedRange] = true ∧
    pairs (sample 0) [mutElem,mutRange,otherRoot,sharedElem,sharedRange] = false ∧
    pairs (sample 1) [mutElem,mutRange,otherRoot,sharedElem,sharedRange] = false ∧
    pairs (sample 2) [mutElem,mutRange,otherRoot,sharedElem,sharedRange] = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem static_paths :
    terms shifted [mutElem,borrow 2 true [.index 4,.field 1]] = some [] ∧
    terms shifted [mutElem,⟨1,⟨0,[.deref,.variant 1,.field 0]⟩,true,false⟩] = some [] ∧
    terms shifted [mutRange,otherRoot] = some [] ∧ terms shifted [sharedElem,sharedElem] = some [] ∧
    terms shifted [mutElem,borrow 2 true [.index 4]] = none ∧
    terms shifted [borrow 2 false [],mutElem] = none ∧ terms shifted [mutRange,mutRange] = none ∧
    terms shifted [mutElem,borrow 2 true [.deref]] = none ∧
    terms shifted [borrow 1 false [.range 4 5,.field 0]] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls

end Makoto.S1.Mixed.Paths
