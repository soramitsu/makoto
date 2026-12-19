import Loans

/-! Projected loans with an arbitrary shared path. A focus reconstructs
the enclosing value from a changed subtree. The law quantifies over the
current subtree, so a second write recomputes its view on the new root. -/
namespace Makoto.S1.Loans

def projected (root formal : Nat) (path : List Proj) : Loan :=
  ⟨formal,⟨root,path⟩,true,false⟩

def field (root formal i : Nat) (pre : List Proj := []) : Loan :=
  projected root formal (pre ++ [.field i])

structure Focus (s : Frame) (root : Nat) (path : List Proj) (pack : Value → Value) : Prop where
  focus : ∀ x tail,
    let t := setSlot s root (some (pack x))
    view t ⟨root,path ++ tail⟩ = descend t ⟨x,fun y => some (pack y)⟩ tail

variable {s out seed : Frame} {root i j id k l : Nat} {a b x y : Value} {xs : List Value}
  {p q : List Proj} {pack : Value → Value}

theorem Focus.here (s : Frame) (root : Nat) : Focus s root [] (fun v => v) := by
  constructor
  intro x tail
  simp [view,setSlot]

theorem Focus.field (h : Focus s root p pack) (tag : Nat) (inBounds : k < xs.length) :
    Focus s root (p ++ [.field k]) (fun v => pack (.record tag (xs.set k v))) := by
  constructor
  intro x tail
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h.focus]
  simp [descend,List.getElem?_set_self inBounds,View.child]

theorem Focus.deref (h : Focus s root p pack) :
    Focus s root (p ++ [.deref]) (fun v => pack (.box v)) := by
  constructor
  intro x tail
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [h.focus]
  simp [descend,View.child]

theorem Focus.element (h : Focus s root p pack) (fixed : i ≠ root)
    (idx : index s i = some k) (inBounds : k < xs.length) :
    Focus s root (p ++ [.index i]) (fun v => pack (.array (xs.set k v))) := by
  constructor
  intro x tail
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h.focus]
  have safe (v : Value) : index (setSlot s root (some v)) i = some k := by
    simpa [index,setSlot,fixed] using idx
  simp [descend,safe,List.getElem?_set_self inBounds,View.child]

private theorem unchanged (source : s root = some a) : setSlot s root (some a) = s := by
  funext n
  by_cases h : n = root <;> simp [setSlot,h,source]

private theorem last_set (s : Frame) (root : Nat) (x y : Value) :
    setSlot (setSlot s root (some x)) root (some y) = setSlot s root (some y) := by
  funext n
  by_cases h : n = root <;> simp [setSlot,h]

theorem Focus.view_at (h : Focus s root p pack) (v : Value) :
    view (setSlot s root (some (pack v))) ⟨root,p⟩ =
      some ⟨v,fun z => some (pack z)⟩ := by
  simpa [descend] using h.focus v []

theorem Focus.read_at (h : Focus s root p pack) (ok : a.allowed .read = true) :
    read (setSlot s root (some (pack a))) (projected root i p) = some a := by
  simp [read,readView,projected,h.view_at,ok,guard]

theorem Focus.write_at (h : Focus s root p pack) (nonempty : p ≠ [])
    (v z : Value) :
    write (setSlot s root (some (pack v))) (projected root i p) z =
    some (setSlot s root (some (pack z))) := by
  change assign _ ⟨root,p⟩ z = _
  simp [assign,nonempty,h.view_at,last_set]

/-- Two projections into one root, each writable while preserving
arbitrary data in the other. The two paths need not have equal depths. -/
structure Fork (s : Frame) (root : Nat) (p q : List Proj) (put : Value → Value → Value) : Prop where
  first : p ≠ []
  second : q ≠ []
  left : ∀ b, Focus s root p (fun a => put a b)
  right : ∀ a, Focus s root q (put a)

theorem Focus.fork (h : Focus s root p pack) (tag : Nat) (hk : k < xs.length)
    (hl : l < xs.length) (ne : k ≠ l) :
    Fork s root (p ++ [.field k]) (p ++ [.field l])
      (fun a b => pack (.record tag ((xs.set k a).set l b))) := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro b
    have eq (a : Value) := List.set_comm a b (l := xs) ne
    simp only [eq]
    exact h.field tag (by simpa using hk)
  · intro a
    exact h.field tag (by simpa using hl)

theorem Focus.elements (h : Focus s root p pack) (fi : i ≠ root) (fj : j ≠ root)
    (left : index s i = some k) (right : index s j = some l)
    (hk : k < xs.length) (hl : l < xs.length) (ne : k ≠ l) :
    Fork s root (p ++ [.index i]) (p ++ [.index j])
      (fun a b => pack (.array ((xs.set k a).set l b))) := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro b
    have eq (a : Value) := List.set_comm a b (l := xs) ne
    simp only [eq]
    exact h.element fi left (by simpa using hk)
  · intro a
    exact h.element fj right (by simpa using hl)

variable {put : Value → Value → Value}

theorem Fork.symm (h : Fork s root p q put) :
    Fork s root q p (fun v w => put w v) := ⟨h.second,h.first,h.right,h.left⟩

theorem Fork.field (h : Fork s root p q put) (tag : Nat) (hk : k < xs.length) :
    Fork s root (p ++ [.field k]) q (fun a b => put (.record tag (xs.set k a)) b) :=
  ⟨by simp,h.second,fun b => (h.left b).field tag hk,fun _ => h.right _⟩

theorem Fork.element (h : Fork s root p q put) (fixed : i ≠ root)
    (idx : index s i = some k) (hk : k < xs.length) :
    Fork s root (p ++ [.index i]) q (fun a b => put (.array (xs.set k a)) b) :=
  ⟨by simp,h.second,fun b => (h.left b).element fixed idx hk,fun _ => h.right _⟩

theorem Fork.deref (h : Fork s root p q put) :
    Fork s root (p ++ [.deref]) q (fun a b => put (.box a) b) :=
  ⟨by simp,h.second,fun b => (h.left b).deref,fun _ => h.right _⟩

theorem Fork.read_pair (h : Fork s root p q put) (source : s root = some (put a b))
    (ra : a.allowed .read = true) (rb : b.allowed .read = true) :
    read s (projected root i p) = some a ∧ read s (projected root j q) = some b := by
  have left := (h.left b).read_at (i := i) ra
  have right := (h.right a).read_at (i := j) rb
  rw [unchanged source] at left right
  exact ⟨left,right⟩

theorem Fork.restore_left (h : Fork s root p q put) (source : s root = some (put a b))
    (ya : out i = some x) (yb : out j = some y) :
    restore out [projected root i p,projected root j q] s =
      some (setSlot s root (some (put x y))) := by
  have left := (h.left b).write_at (i := i) h.first a x
  have right := (h.right x).write_at (i := j) h.second b y
  rw [unchanged source] at left
  simp only [restore,show (projected root i p).exclusive = true from rfl,
    show (projected root j q).exclusive = true from rfl, if_true,
    show (projected root i p).formal = i from rfl,
    show (projected root j q).formal = j from rfl, ya, yb,
    Option.bind_eq_bind,Option.bind_some,left,right]

theorem Fork.restore_pair (h : Fork s root p q put) (source : s root = some (put a b))
    (ya : out i = some x) (yb : out j = some y) :
    restore out [projected root i p,projected root j q] s =
      some (setSlot s root (some (put x y))) ∧
    restore out [projected root j q,projected root i p] s =
      some (setSlot s root (some (put x y))) :=
  ⟨h.restore_left source ya yb,h.symm.restore_left source yb ya⟩

theorem Fork.readback (h : Fork s root p q put) (source : s root = some (put a b))
    (ya : out i = some x) (yb : out j = some y) (rx : x.allowed .read = true)
    (ry : y.allowed .read = true) :
    ∃ t, restore out [projected root i p,projected root j q] s = some t ∧
      restore out [projected root j q,projected root i p] s = some t ∧
      read t (projected root i p) = some x ∧ read t (projected root j q) = some y ∧
      ∀ n, n ≠ root → t n = s n :=
  ⟨_,h.restore_left source ya yb,h.symm.restore_left source yb ya,
    (h.left y).read_at rx,(h.right x).read_at ry,fun _ ne => slot_frame _ _ ne⟩

theorem two_fields (source : s root = some (.record id xs))
    (hk : k < xs.length) (hl : l < xs.length) (ne : k ≠ l)
    (ya : out i = some x) (yb : out j = some y) :
    ∃ ws : List Value,
      restore out [field root i k,field root j l] s =
        some (setSlot s root (some (.record id ws))) ∧
      restore out [field root j l,field root i k] s =
        some (setSlot s root (some (.record id ws))) ∧
      ws.length = xs.length ∧ ws[k]? = some x ∧ ws[l]? = some y ∧
      ∀ n, n ≠ k → n ≠ l → ws[n]? = xs[n]? := by
  have h := (Focus.here s root).fork id hk hl ne
  have installed := h.restore_pair (a := xs[k]) (b := xs[l])
    (by simpa only [List.set_getElem_self] using source) ya yb
  refine ⟨(xs.set k x).set l y,installed.1,installed.2,by simp,?_,?_,?_⟩
  · rw [List.getElem?_set_ne ne.symm, List.getElem?_set_self hk]
  · exact List.getElem?_set_self (by simpa using hl)
  · intro n nk nl
    rw [List.getElem?_set_ne nl.symm,List.getElem?_set_ne nk.symm]

theorem restore_pair (source : s root = some (.record id [a,b]))
    (ya : out i = some x) (yb : out j = some y) :
    restore out [field root i 0,field root j 1] s =
      some (setSlot s root (some (.record id [x,y]))) ∧
    restore out [field root j 1,field root i 0] s =
      some (setSlot s root (some (.record id [x,y]))) := by
  have h := (Focus.here s root).fork (xs := [a,b]) (k := 0) (l := 1) id
    (by simp) (by simp) (by decide)
  exact h.restore_pair (a := a) (b := b) source ya yb

theorem snapshot_two {l r : Loan}
    (distinct : l.formal ≠ r.formal) (ok : apart s l r = true) (safe : stable [l,r] = true)
    (ra : read s l = some a) (rb : read s r = some b) :
    snapshot s seed [l,r] = some (setSlot (setSlot seed r.formal (some b)) l.formal (some a)) := by
  unfold snapshot
  rw [if_pos (by simp [distinct,pairs,ok,safe])]
  change (read s l).bind (fun x =>
    ((read s r).bind (fun y => some (setSlot seed r.formal (some y)))).bind
      fun t => some (setSlot t l.formal (some x))) = _
  rw [ra,rb]
  rfl

theorem snapshot_pair (source : s root = some (.record id [a,b]))
    (ra : a.allowed .read = true) (rb : b.allowed .read = true) (ne : i ≠ j) :
    snapshot s seed [field root i 0,field root j 1] =
      some (setSlot (setSlot seed j (some b)) i (some a)) := by
  have h := (Focus.here s root).fork (xs := [a,b]) (k := 0) (l := 1) id
    (by simp) (by simp) (by decide)
  obtain ⟨left,right⟩ := h.read_pair (i := i) (j := j) (a := a) (b := b) source ra rb
  exact snapshot_two ne (by simp [apart,field,projected,separate]) rfl left right

theorem snapshot_fields (source : s root = some (.record id xs))
    (left : xs[k]? = some a) (right : xs[l]? = some b)
    (ra : a.allowed .read = true) (rb : b.allowed .read = true)
    (keys : k ≠ l) (ne : i ≠ j) :
    snapshot s seed [field root i k,field root j l] =
      some (setSlot (setSlot seed j (some b)) i (some a)) := by
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.mp right
  have h := (Focus.here s root).fork id hk hl keys
  obtain ⟨first,last⟩ := h.read_pair (i := i) (j := j)
    (by simpa only [List.set_getElem_self] using source) ra rb
  exact snapshot_two ne (by simp [apart,field,projected,separate,keys]) rfl first last

theorem Focus.variant (h : Focus s root p pack) (name tag : Nat) (hk : k < xs.length) :
    Focus s root (p ++ [.variant tag,.field k])
      (fun v => pack (.variant name tag (xs.set k v))) := by
  constructor
  intro x tail
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [h.focus]
  simp [descend,guard,List.getElem?_set_self hk,View.child]

theorem Focus.vector (h : Focus s root p pack) (fixed : i ≠ root)
    (idx : index s i = some k) (inBounds : k < xs.length) (cap : Nat) :
    Focus s root (p ++ [.index i]) (fun v => pack (.vector (xs.set k v) cap)) := by
  constructor
  intro x tail
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [h.focus]
  have safe (v : Value) : index (setSlot s root (some v)) i = some k := by
    simpa [index,setSlot,fixed] using idx
  simp [descend,safe,List.getElem?_set_self inBounds,View.child]

end Makoto.S1.Loans
