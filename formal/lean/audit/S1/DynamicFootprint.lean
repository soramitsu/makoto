import ProjectedRanges

/-! An address names a component by its actual indices, independent of the slots
used by a projected loan. Box and option payloads have index zero, enum payloads
use field indices. A prefix is not outside a write into its descendants. -/
namespace Makoto.S1.Loans.Dynamic

def children : Value → List Value
  | .record _ xs | .variant _ _ xs | .array xs | .vector xs _ => xs
  | .optional (some x) | .box x | .shared x => [x]
  | _ => []

def observe : List Nat → Value → Option Value
  | [], v => some v
  | k :: ks, v => (children v)[k]?.bind (observe ks)

def Outside (s : Frame) : List Nat → List Proj → Prop
  | [], _ => False
  | k :: ks, .field i :: ps
  | k :: ks, .variant _ :: .field i :: ps => k ≠ i ∨ Outside s ks ps
  | k :: ks, .deref :: ps => k ≠ 0 ∨ Outside s ks ps
  | k :: ks, .index slot :: ps =>
    ∃ i, index s slot = some i ∧ (k ≠ i ∨ Outside s ks ps)
  | k :: _, [.range l h] =>
    ∃ lo hi, index s l = some lo ∧ index s h = some hi ∧ (k < lo ∨ hi ≤ k)
  | _, _ => False

variable {s t out : Frame} {path : List Proj} {x y z r : Value} {v w : View}
  {i j k : Nat} {xs : List Value}

private def Keeps (s : Frame) (path : List Proj) (x y : Value) :=
  ∀ a, Outside s a path → observe a y = observe a x

private theorem set_keeps (prior : xs[i]? = some x) (safe : Keeps s path x y)
    (ks : List Nat) (sep : k ≠ i ∨ Outside s ks path) :
    ((xs.set i y)[k]?).bind (observe ks) = xs[k]?.bind (observe ks) := by
  rcases sep with ne | h
  · rw [List.getElem?_set_ne ne.symm]
  by_cases eq : k = i
  · subst k
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp prior
    rw [List.getElem?_set_self lt,prior]
    exact safe ks h
  rw [List.getElem?_set_ne (Ne.symm eq)]

private theorem window_keeps {lo hi l h : Nat} {build : List Value → Value}
    (before : children v.value = xs) (after : ∀ ys, children (build ys) = ys)
    (left : index s l = some lo) (right : index s h = some hi)
    (got : window v xs build lo hi = some w) (ok : w.replace z = some r) :
    ∃ y, v.replace y = some r ∧ Keeps s [.range l h] v.value y := by
  unfold window at got
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at got
  split at got
  · rename_i bounds
    cases got
    cases z <;> try contradiction
    rename_i ys
    simp only [beq_iff_eq] at ok
    split at ok
    · rename_i size
      refine ⟨_,ok,?_⟩
      rintro (_ | ⟨k,ks⟩) sep
      · contradiction
      simp only [Outside,left,right,Option.some.injEq] at sep
      obtain ⟨_,_,rfl,rfl,off⟩ := sep
      rw [observe,observe,before,after,(splice_frame bounds.1 bounds.2 size).2 k off]
    contradiction
  contradiction

private theorem descend_keeps {path : List Proj} {v : View} (got : descend s v path = some w) (ok : w.replace z = some r) :
    ∃ y, v.replace y = some r ∧ Keeps s path v.value y := by
  cases path with
  | nil =>
    cases got
    exact ⟨_,ok,by rintro (_ | _) h <;> contradiction⟩
  | cons p ps =>
    cases p with
    | field i =>
      cases src : v.value <;> simp only [descend,src] at got <;> try contradiction
      rename_i id vals
      obtain ⟨x,h,rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨y,eq,safe⟩ := descend_keeps rest ok
      refine ⟨.record id (vals.set i y),eq,?_⟩
      rintro (_ | ⟨k,ks⟩) sep
      · contradiction
      exact set_keeps h safe ks sep
    | index slot =>
      rw [descend] at got
      obtain ⟨n,idx,tail⟩ := Option.bind_eq_some_iff.mp got
      cases src : v.value <;> rw [src] at tail <;> try contradiction
      all_goals
        obtain ⟨x,h,rest⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨y,eq,safe⟩ := descend_keeps rest ok
        change v.replace _ = some r at eq
        refine ⟨_,eq,?_⟩
        rintro (_ | ⟨k,ks⟩) sep
        · contradiction
        obtain ⟨m,lookup,diff⟩ := sep
        cases Option.some.inj (lookup.symm.trans idx)
        exact set_keeps h safe ks diff
    | deref =>
      cases src : v.value <;> simp only [descend,src] at got <;> try contradiction
      · obtain ⟨y,eq,safe⟩ := descend_keeps got ok
        refine ⟨.box y,eq,?_⟩
        rintro (_ | ⟨k,ks⟩) sep
        · contradiction
        exact set_keeps (xs := [_]) (i := 0) rfl safe ks sep
      · obtain ⟨_,eq,_⟩ := descend_keeps got ok
        contradiction
    | range l h =>
      cases ps with
      | cons => contradiction
      | nil =>
        rw [descend] at got
        obtain ⟨lo,left,rest⟩ := Option.bind_eq_some_iff.mp got
        obtain ⟨hi,right,tail⟩ := Option.bind_eq_some_iff.mp rest
        cases src : v.value <;> rw [src] at tail <;> try contradiction
        all_goals
          rw [← src]
          exact window_keeps (by rw [src]; rfl) (fun _ => rfl) left right tail ok
    | variant tag =>
      cases ps with
      | nil => contradiction
      | cons q qs =>
        cases q <;> try contradiction
        rename_i i
        cases src : v.value <;> simp only [descend,src] at got <;> try contradiction
        · rename_i id j vals
          obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp got
          obtain ⟨x,h,rest⟩ := Option.bind_eq_some_iff.mp tail
          obtain ⟨y,eq,safe⟩ := descend_keeps rest ok
          refine ⟨.variant id j (vals.set i y),eq,?_⟩
          rintro (_ | ⟨k,ks⟩) sep
          · contradiction
          exact set_keeps h safe ks sep
        · rename_i opt
          cases opt with
          | none => contradiction
          | some x =>
            obtain ⟨_,check,tail⟩ := Option.bind_eq_some_iff.mp got
            have hi : i = 0 := by
              simp [guard] at check
              exact check.2
            subst i
            obtain ⟨y,eq,safe⟩ := descend_keeps tail ok
            refine ⟨.optional (some y),eq,?_⟩
            rintro (_ | ⟨k,ks⟩) sep
            · contradiction
            exact set_keeps (xs := [x]) (i := 0) rfl safe ks sep
termination_by path.length

structure Address where
  root : Nat
  path : List Nat

def Address.get (a : Address) (s : Frame) := (s a.root).bind (observe a.path)

def Address.clear (a : Address) (s : Frame) (p : Place) :=
  a.root ≠ p.root ∨ Outside s a.path p.path

def Address.free (a : Address) (s : Frame) (ls : List Loan) :=
  ∀ l ∈ ls, l.exclusive = true → a.clear s l.place

variable {a : Address} {p : Place} {ls : List Loan} {l : Loan}

theorem assign_preserves (done : assign s p x = some t) (off : a.clear s p) :
    a.get t = a.get s := by
  rcases off with ne | sep
  · rw [Address.get,assign_frame done ne]; rfl
  rcases p with ⟨root,ps⟩
  cases ps with
  | nil =>
    cases ha : a.path <;> rw [ha] at sep <;> contradiction
  | cons pr ps =>
    unfold assign at done
    split at done
    · contradiction
    obtain ⟨_,_,work⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨w,seen,rest⟩ := Option.bind_eq_some_iff.mp work
    obtain ⟨_,src,pathStep⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨_,ok,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    obtain ⟨_,eq,safe⟩ := descend_keeps pathStep ok
    cases eq
    by_cases same : a.root = root
    · simp only [Address.get,same,setSlot]
      change s root = _ at src
      rw [src]
      exact safe _ sep
    · exact congrArg (fun v => v.bind (observe a.path)) (slot_frame _ _ same)

private def fixed (ls : List Loan) : Proj → Prop
  | .index i => protectedSlot ls i
  | .range i j => protectedSlot ls i ∧ protectedSlot ls j
  | _ => True

private theorem stable_path (stableSlots : stable ls = true) (member : l ∈ ls) :
    ∀ q ∈ l.place.path, fixed ls q := by
  simp only [stable,List.all_eq_true] at stableSlots
  intro q h
  have good := stableSlots l member q h
  cases q <;> simp [fixed,protectedSlot] at *
  all_goals grind

private theorem moved_index (aligned : ∀ n, protectedSlot ls n → t n = s n)
    (off : protectedSlot ls i) : index t i = index s i := by
  simp only [index,aligned i off]

private theorem Outside.align (aligned : ∀ n, protectedSlot ls n → t n = s n)
    {addr : List Nat} (ok : ∀ q ∈ path, fixed ls q) (away : Outside s addr path) :
    Outside t addr path := by
  induction addr generalizing path with
  | nil => contradiction
  | cons n ns ih =>
    cases path with
    | nil => contradiction
    | cons pr ps =>
      have tail := fun q h => ok q (List.mem_cons_of_mem pr h)
      have head := ok pr List.mem_cons_self
      cases pr with
      | field | deref => exact Or.imp_right (ih tail) away
      | index slot =>
        obtain ⟨k,idx,rest⟩ := away
        exact ⟨k,(moved_index aligned head).trans idx,Or.imp_right (ih tail) rest⟩
      | range i j =>
        cases ps with
        | cons => contradiction
        | nil =>
          obtain ⟨lo,hi,left,right,off⟩ := away
          exact ⟨lo,hi,(moved_index aligned head.1).trans left,
            (moved_index aligned head.2).trans right,off⟩
      | variant tag =>
        cases ps with
        | nil => contradiction
        | cons q qs =>
          cases q <;> try contradiction
          exact Or.imp_right (ih fun p h => tail p (List.mem_cons_of_mem _ h)) away

private theorem restore_aux (stableSlots : stable ls = true) (off : a.free s ls)
    {rest : List Loan} {u : Frame} (sub : ∀ l ∈ rest, l ∈ ls)
    (aligned : ∀ n, protectedSlot ls n → u n = s n)
    (done : restore out rest u = some t) : a.get t = a.get u := by
  induction rest generalizing u with
  | nil => cases done; rfl
  | cons l rest ih =>
    have tail : ∀ z ∈ rest, z ∈ ls := fun z h => sub z (List.mem_cons_of_mem _ h)
    cases ex : l.exclusive with
    | false => exact ih tail aligned (by simpa [restore,ex] using done)
    | true =>
      simp only [restore,ex,if_true] at done
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨v,written,finish⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,changed⟩ := Option.bind_eq_some_iff.mp written
      have mem := sub l List.mem_cons_self
      have next : ∀ n, protectedSlot ls n → v n = s n := fun n h =>
        (assign_frame changed (h l mem ex)).trans (aligned n h)
      have sep := Or.imp_right (Outside.align aligned (stable_path stableSlots mem)) (off l mem ex)
      exact (ih tail next finish).trans (assign_preserves changed sep)

theorem restore_preserves {entry seed : Frame}
    (checked : snapshot s seed ls = some entry)
    (done : restore out ls s = some t) (off : a.free s ls) : a.get t = a.get s :=
  restore_aux (snapshot_reads checked).2.1 off (fun _ h => h) (fun _ _ => rfl) done

theorem resume_preserves {site : Loans.Site} {entry : Frame}
    (enter : site.enter (some s) = some entry)
    (resume : site.resume (some s) (some out) x = some t)
    (fresh : site.dst ≠ some a.root) (off : a.free s site.loans) :
    a.get t = a.get s := by
  simp only [Site.enter] at enter
  split at enter
  · obtain ⟨u,done,fin⟩ := Option.bind_eq_some_iff.mp
      (show (restore out site.loans s).bind (fun f =>
        match site.dst with | none => some f | some n => some (setSlot f n (some x))) = some t
        from resume)
    have keep := restore_preserves enter done off
    cases d : site.dst with
    | none =>
      simp only [d] at fin
      cases fin
      exact keep
    | some n =>
      have ne : a.root ≠ n := fun eq => fresh (eq.symm ▸ d)
      simp only [d] at fin
      cases fin
      rw [Address.get,slot_frame _ _ ne]
      exact keep
  contradiction

end Makoto.S1.Loans.Dynamic
