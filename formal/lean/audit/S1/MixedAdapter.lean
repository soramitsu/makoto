import MixedArgs
import WindowLoans

/-! Evaluate value operands in order, consuming moves before snapshot.
A moved slot must not occur in another argument, including a checked
index or range endpoint. Copies cannot alias an exclusive loan. -/
namespace Makoto.S1.Mixed
open Loans

abbrev Values := List (Nat × Operand)

def moving : Operand → Option Nat
  | .move i => some i
  | _ => none

def source : Operand → Option Nat
  | .move i | .copy i => some i
  | _ => none

def avoids (x y : Operand) := (moving x).all fun i => source y != some i

def independent : Values → Bool
  | [] => true
  | (_,o) :: rest => (rest.all fun b => avoids o b.2 && avoids b.2 o) && independent rest

def away (i : Nat) : Proj → Bool
  | .index j => i != j
  | .range l h => i != l && i != h
  | _ => true

def isolated (l : Loan) : Operand → Bool
  | .move i => i != l.place.root && l.place.path.all (away i)
  | .copy i => !l.exclusive || i != l.place.root
  | .const _ => true

def Plan.formals (p : Plan) :=
  p.loans.map Loan.formal ++ (p.values.map Prod.fst ++ p.supplied.map Prod.fst)

def Plan.check (p : Plan) (s : Frame) : Bool :=
  decide p.formals.Nodup && independent p.values &&
    (p.values.all fun b => p.loans.all fun l => isolated l b.2) &&
    (p.dst.all fun d => (s d).isNone) && (p.supplied.all fun b => b.2.allowed .read)

def Plan.moved (p : Plan) (i : Nat) := p.values.any fun b => moving b.2 == some i

def caller (s : Frame) (p : Plan) : Frame := fun i => if p.moved i then none else s i

def install : List (Nat × Value) → Frame
  | [] => fun _ => none
  | (i,x) :: vs => setSlot (install vs) i (some x)

def stage : Frame → Values → Frame → Option (Frame × Frame)
  | s,[],seed => some (s,seed)
  | s,(i,o) :: vs,seed => do
    let (x,t) ← operand s o
    let (u,rest) ← stage t vs seed
    return (u,setSlot rest i (some x))

def prepare (s : Frame) (p : Plan) : Option (Frame × Frame) := do
  guard (p.check s)
  let (u,seed) ← stage s p.values (install p.supplied)
  return (u,← snapshot u seed p.loans)

def returned (p : Plan) (out : Frame) :=
  p.loans.all fun l => !l.exclusive || (readSlot out l.formal).isSome

def result (p : Plan) (s : Frame) (v : Value) : Frame :=
  match p.dst with
  | none => s
  | some n => setSlot s n (some v)

def finish (p : Plan) (saved out : Frame) (v : Value) : Option Frame := do
  guard (returned p out)
  return result p (← restore out p.loans saved) v

structure Ready (s : Frame) (p : Plan) : Prop where
  checked : p.check s = true
  values : ∀ b ∈ p.values, ∃ x t, operand s b.2 = some (x,t)
  apart : pairs (caller s p) p.loans = true
  stable : Loans.stable p.loans = true
  reads : ∀ l ∈ p.loans, ∃ x, read (caller s p) l = some x

structure Bound (s : Frame) (p : Plan) (entry : Frame) : Prop where
  values : ∀ b ∈ p.values, ∃ x t, operand s b.2 = some (x,t) ∧ entry b.1 = some x
  loans : ∀ l ∈ p.loans, ∃ x, read (caller s p) l = some x ∧ entry l.formal = some x
  supplied : ∀ b ∈ p.supplied, entry b.1 = some b.2
  untouched : ∀ i, i ∉ p.formals → entry i = none

variable {s t u seed entry out : Frame} {p : Plan} {vs : Values}
  {o b : Operand} {x v : Value} {i n : Nat}

private def after (s : Frame) (vs : Values) : Frame :=
  fun i => if vs.any (fun y => moving y.2 == some i) then none else s i

private theorem effect (read : operand s o = some (x,t)) :
    ∀ i, t i = if moving o == some i then none else s i := by
  intro i
  cases o with
  | copy j =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp read
    cases h
    rfl
  | const z =>
    rw [operand] at read
    split at read <;> cases read
    rfl
  | move j =>
    by_cases eq : i = j
    · subst i
      simpa [moving] using (move_consumes read).1
    simpa [moving,Ne.symm eq] using (move_consumes read).2 i eq

private theorem after_step (read : operand s o = some (x,t)) :
    after t vs = after s ((n,o)::vs) := by
  funext i
  simp only [after,List.any_cons,effect read]
  have law (a b : Bool) : (if b then none else if a then none else s i) =
      if a || b then none else s i := by cases a <;> cases b <;> rfl
  exact law _ _

private theorem same_operand (read : operand s o = some (x,t)) (ok : avoids o b = true) :
    (operand t b).map Prod.fst = (operand s b).map Prod.fst := by
  cases b with
  | const z =>
    simp only [operand]
    split <;> rfl
  | copy j | move j =>
    have eq : t j = s j := by
      rw [effect read]
      cases k : moving o with
      | none => rfl
      | some n =>
        simp [avoids,source,k] at ok
        simp [Ne.symm ok]
    simp only [operand,readSlot,eq]
    cases s j with
    | none => rfl
    | some y =>
      cases e : y.allowed .read <;> cases f : y.allowed .copy <;>
        cases g : y.mustCopy <;> simp [guard,e,f,g] <;> rfl

private theorem present {r : Option (Value × Frame)} (ok : r.map Prod.fst = some x) :
    ∃ u, r = some (x,u) := by
  obtain ⟨⟨_,f⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨f,h⟩

private theorem stage_ok (base : Frame)
    (unique : (vs.map Prod.fst).Nodup) (disjoint : independent vs = true)
    (ready : ∀ y ∈ vs, ∃ z f, operand s y.2 = some (z,f)) :
    ∃ e, stage s vs base = some (after s vs,e) ∧
      (∀ y ∈ vs, ∃ z f, operand s y.2 = some (z,f) ∧ e y.1 = some z) ∧
      ∀ j, j ∉ vs.map Prod.fst → e j = base j := by
  induction vs generalizing s with
  | nil => exact ⟨_,rfl,by simp,fun _ _ => rfl⟩
  | cons y vs ih =>
    rcases y with ⟨j,arg⟩
    obtain ⟨z,f,one⟩ := ready _ List.mem_cons_self
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [independent,Bool.and_eq_true,List.all_eq_true] at disjoint
    have same (a) (ma : a ∈ vs) := same_operand one (disjoint.1 a ma).1
    have tail : ∀ a ∈ vs, ∃ x g, operand f a.2 = some (x,g) := by
      intro a ma
      obtain ⟨x,_,h⟩ := ready _ (List.mem_cons_of_mem _ ma)
      exact ⟨x,present (by rw [same a ma,h]; rfl)⟩
    obtain ⟨e,run,got,rest⟩ := ih unique.2 disjoint.2 tail
    refine ⟨setSlot e j (some z),?_,?_,?_⟩
    · rw [← after_step one]
      simp [stage,one,run]
    · intro a h
      rcases List.mem_cons.mp h with rfl | ma
      · exact ⟨_,_,one,if_pos rfl⟩
      obtain ⟨x,_,h,seen⟩ := got _ ma
      obtain ⟨u,before⟩ := present (x := x) (r := operand s a.2)
        (by rw [← same a ma,h]; rfl)
      have ne : a.1 ≠ j := fun eq => unique.1 (List.mem_map.mpr ⟨a,ma,eq⟩)
      exact ⟨_,_,before,(slot_frame _ _ ne).trans seen⟩
    · intro k off
      simp only [List.map_cons,List.mem_cons,not_or] at off
      exact (slot_frame _ _ off.1).trans (rest k off.2)

private theorem installed {xs : List (Nat × Value)} (ok : (xs.map Prod.fst).Nodup) :
    (∀ b ∈ xs, install xs b.1 = some b.2) ∧ ∀ j, j ∉ xs.map Prod.fst → install xs j = none := by
  induction xs with
  | nil => exact ⟨by simp,fun _ _ => rfl⟩
  | cons b bs ih =>
    simp only [List.map_cons,List.nodup_cons] at ok
    obtain ⟨get,off⟩ := ih ok.2
    constructor
    · intro c h
      rcases List.mem_cons.mp h with rfl | m
      · exact if_pos rfl
      have ne : c.1 ≠ b.1 := fun eq => ok.1 (List.mem_map.mpr ⟨_,m,eq⟩)
      exact (slot_frame _ _ ne).trans (get _ m)
    · intro k m
      simp only [List.map_cons,List.mem_cons,not_or] at m
      exact (slot_frame _ _ m.1).trans (off _ m.2)

theorem Ready.prepare (ok : Ready s p) :
    ∃ e, Mixed.prepare s p = some (caller s p,e) ∧ Bound s p e := by
  have unique := ok.checked
  simp only [Plan.check,Bool.and_eq_true,decide_eq_true_eq] at unique
  have names := unique.1.1.1.1
  simp only [Plan.formals,List.Nodup,List.pairwise_append] at names
  obtain ⟨loanIds,⟨valueIds,extraIds,split⟩,apart⟩ := names
  obtain ⟨base,run,get,miss⟩ := stage_ok (install p.supplied) valueIds unique.1.1.1.2 ok.values
  obtain ⟨e,snap,loans,clear⟩ := snapshot_bindings (seed := base) loanIds ok.apart ok.stable ok.reads
  obtain ⟨supplied,empty⟩ := installed extraIds
  refine ⟨e,?_,?_,loans,?_,?_⟩
  · change stage s p.values (install p.supplied) = some (caller s p,base) at run
    simp [Mixed.prepare,ok.checked,run,snap,guard]
  · intro y member
    obtain ⟨x,t,h,val⟩ := get _ member
    have ne : y.1 ∉ p.loans.map Loan.formal := fun m => apart _ m _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,member,rfl⟩)) rfl
    exact ⟨x,t,h,(clear _ ne).trans val⟩
  · intro y member
    have m := List.mem_map_of_mem (f := Prod.fst) member
    have ne : y.1 ∉ p.loans.map Loan.formal := fun h => apart _ h _ (List.mem_append_right _ m) rfl
    have off : y.1 ∉ p.values.map Prod.fst := fun h => split _ h _ m rfl
    exact (clear _ ne).trans ((miss _ off).trans (supplied _ member))
  · intro i off
    simp only [Plan.formals,List.mem_append,not_or] at off
    exact (clear _ off.1).trans ((miss _ off.2.1).trans (empty _ off.2.2))

private theorem staged (ok : stage s vs seed = some (t,entry)) : t = after s vs := by
  induction vs generalizing s entry with
  | nil => cases ok; rfl
  | cons b rest ih =>
    rcases b with ⟨j,arg⟩
    obtain ⟨⟨x,mid⟩,one,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨u,f⟩,more,last⟩ := Option.bind_eq_some_iff.mp next
    cases last
    exact (ih more).trans (after_step one)

theorem prepared (ok : prepare s p = some (t,entry)) :
    p.check s = true ∧ t = caller s p ∧ ∃ seed, snapshot t seed p.loans = some entry := by
  obtain ⟨_,check,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,seed⟩,run,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,read,last⟩ := Option.bind_eq_some_iff.mp next
  cases last
  exact ⟨by simpa [guard] using check,staged run,_,read⟩

theorem consumed (ok : prepare s p = some (t,entry)) (i : Nat) :
    t i = if p.moved i then none else s i := by rw [(prepared ok).2.1]; rfl

theorem checked_destination (ok : p.check s = true) (i : Nat) :
    p.dst ≠ some i ∨ s i = none := by
  simp only [Plan.check,Bool.and_eq_true] at ok
  by_cases eq : p.dst = some i
  · exact Or.inr (by simpa [eq] using ok.1.2)
  exact Or.inl eq

theorem move_loan (ok : p.check s = true) (m : p.moved i = true) :
    ∀ l ∈ p.loans, i ≠ l.place.root ∧ ∀ q ∈ l.place.path, away i q = true := by
  simp only [Plan.check,Bool.and_eq_true] at ok
  obtain ⟨⟨k,o⟩,mem,mv⟩ := List.any_eq_true.mp m
  cases o <;> simp [moving] at mv
  subst i
  intro l h
  have clear := List.all_eq_true.mp (List.all_eq_true.mp ok.1.1.2 _ mem) _ h
  simpa [isolated] using clear

theorem copy_loan (ok : p.check s = true) (copy : (n,.copy i) ∈ p.values)
    {l : Loan} (mem : l ∈ p.loans) (exclusive : l.exclusive = true) : i ≠ l.place.root := by
  simp only [Plan.check,Bool.and_eq_true] at ok
  have clear := List.all_eq_true.mp (List.all_eq_true.mp ok.1.1.2 _ copy) _ mem
  simpa [isolated,exclusive] using clear

private theorem no_alias (ok : independent vs = true)
    {a b : Nat × Operand} (left : a ∈ vs) (right : b ∈ vs) (ne : a.1 ≠ b.1) :
    avoids a.2 b.2 = true := by
  induction vs with
  | nil => contradiction
  | cons y vs ih =>
    simp only [independent,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp left with rfl | ma
    · rcases List.mem_cons.mp right with rfl | mb
      · exact False.elim (ne rfl)
      exact (ok.1 _ mb).1
    rcases List.mem_cons.mp right with rfl | mb
    · exact (ok.1 _ ma).2
    exact ih ok.2 ma mb

theorem move_unique (ok : p.check s = true) (m : (n,.move i) ∈ p.values)
    {a : Nat × Operand} (ma : a ∈ p.values) (used : source a.2 = some i) : a.1 = n := by
  by_cases eq : a.1 = n
  · exact eq
  simp only [Plan.check,Bool.and_eq_true] at ok
  have sep := no_alias ok.1.1.1.2 m ma (Ne.symm eq)
  simp [avoids,moving,used] at sep

private theorem operand_source (ok : operand s o = some (v,t)) (mv : moving o = some i) :
    s i = some v := by
  cases o <;> try contradiction
  cases mv
  obtain ⟨x,h,next⟩ := Option.bind_eq_some_iff.mp ok
  split at next
  · contradiction
  cases next
  obtain ⟨_,hit,more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  exact hit

theorem Bound.transfer (bound : Bound s p entry) (mem : (n,.move i) ∈ p.values) :
    ∃ x, s i = some x ∧ entry n = some x ∧ caller s p i = none := by
  obtain ⟨x,t,ok,put⟩ := bound.values _ mem
  have moved : p.moved i = true := List.any_eq_true.mpr ⟨_,mem,by simp [moving]⟩
  exact ⟨x,operand_source ok rfl,put,by simp [caller,moved]⟩

/-- Every exclusive formal must be readable. Its write is checked against the
current caller after all earlier writes, with the original loan order. -/
def Writes (saved out : Frame) (ls : List Loan) :=
  ∀ pre l post f, ls = pre ++ l :: post → l.exclusive = true →
    restore out pre saved = some f → ∃ x u, out l.formal = some x ∧ write f l x = some u

variable {ls : List Loan}

private theorem writes_done (safe : Writes s out ls) :
    ∃ t, restore out ls s = some t := by
  induction ls generalizing s with
  | nil => exact ⟨_,rfl⟩
  | cons l ls ih =>
    cases ex : l.exclusive with
    | false =>
      rw [restore,if_neg (by simp [ex])]
      apply ih
      intro pre a post f eq exclusive prior
      exact safe (l :: pre) a post f (by rw [eq]; rfl) exclusive (by simpa [restore,ex] using prior)
    | true =>
      obtain ⟨x,u,val,one⟩ := safe [] l ls s rfl ex rfl
      have tail : Writes u out ls := by
        intro pre a post f eq exclusive prior
        exact safe (l :: pre) a post f (by rw [eq]; rfl) exclusive
          (by simpa [restore,ex,val,one] using prior)
      obtain ⟨t,h⟩ := ih tail
      exact ⟨t,by simp [restore,ex,val,one,h]⟩

private theorem done_writes (ok : restore out ls s = some t) : Writes s out ls := by
  intro pre l post f eq exclusive prior
  subst ls
  induction pre generalizing s with
  | nil =>
    cases prior
    simp only [List.nil_append,restore,exclusive,if_true] at ok
    obtain ⟨x,val,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,one,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨x,u,val,one⟩
  | cons a pre ih =>
    cases ex : a.exclusive with
    | false =>
      simp only [List.cons_append,restore,ex,Bool.false_eq_true,if_false] at prior ok
      exact ih prior ok
    | true =>
      simp only [List.cons_append,restore,ex,if_true] at ok
      obtain ⟨_,val,h⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp h
      exact ih (by simpa [restore,ex,val,one] using prior) rest

theorem writes_iff : Writes s out ls ↔ ∃ t, restore out ls s = some t :=
  ⟨writes_done,fun ⟨_,h⟩ => done_writes h⟩

theorem finish_iff :
    (∃ t, finish p s out v = some t) ↔ returned p out = true ∧ Writes s out p.loans := by
  rw [writes_iff]
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨_,live,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,done,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨by simpa [guard] using live,_,done⟩
  · rintro ⟨live,t,ok⟩
    exact ⟨result p t v,by simp [finish,guard,live,ok]⟩

theorem finished (ok : finish p s out v = some t) :
    ∃ u, restore out p.loans s = some u ∧ t = result p u v := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,done,ret⟩ := Option.bind_eq_some_iff.mp h
  cases ret
  exact ⟨_,done,rfl⟩

theorem finish_consumed (ready : Ready s p) (ok : finish p (caller s p) out v = some t)
    (moved : p.moved i = true) : t i = none := by
  obtain ⟨u,restore,rfl⟩ := finished ok
  have safe : protectedSlot p.loans i := fun l m _ => (move_loan ready.checked moved l m).1
  have keep := restore_frame restore safe
  have gone : u i = none := by simpa [caller,moved] using keep
  have ne : p.dst ≠ some i := by
    rcases checked_destination ready.checked i with h | vacant
    · exact h
    obtain ⟨b,mem,mv⟩ := List.any_eq_true.mp moved
    obtain ⟨x,_,run⟩ := ready.values b mem
    have full := operand_source run (beq_iff_eq.mp mv)
    rw [vacant] at full
    contradiction
  cases d : p.dst with
  | none => simpa [result,d] using gone
  | some j =>
    have diff : i ≠ j := fun eq => ne (eq.symm ▸ d)
    simpa [result,d,setSlot,diff] using gone

theorem finish_frame (init : prepare s p = some (u,entry)) (ok : finish p u out v = some t)
    {a : Dynamic.Address} (ret : p.dst ≠ some a.root)
    (moved : p.moved a.root = false) (free : a.free u p.loans) : a.get t = a.get s := by
  obtain ⟨_,_,seed,snap⟩ := prepared init
  obtain ⟨z,back,rfl⟩ := finished ok
  have keep := Dynamic.restore_preserves snap back free
  have same : a.get u = a.get s := by simp [Dynamic.Address.get,consumed init,moved]
  cases d : p.dst with
  | none => simpa [result,d] using keep.trans same
  | some j =>
    have ne : a.root ≠ j := fun eq => ret (eq.symm ▸ d)
    simpa [result,d,Dynamic.Address.get,setSlot,ne] using keep.trans same

end Makoto.S1.Mixed
