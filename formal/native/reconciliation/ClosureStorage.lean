import ConcreteRamBlocks

/- Model the linked lists in rts.c following successful allocation. A
   payload is observed by array indexing. No two nodes or payloads share
   writable storage. The same lookup and insertion algorithm is used
   for byte memory and tags. -/
namespace NiuePay.ClosureStorage
open NiuePay.ConcreteRam
set_option autoImplicit false

def base (a : Address) := a &&& ~~~(0xffffff#64)
def offset (a : Address) := a &&& 0xffffff#64

theorem validOffset (a : Address) : offset a < 0x1000000#64 := by
  rw [BitVec.lt_def,offset,BitVec.toNat_and]
  exact Nat.and_lt_two_pow (n := 24) _ (by decide)

theorem separate (a b : Address) : base a = base b ∧ offset a = offset b ↔ a = b := by
  have rebuild (p : Address) : offset p ||| base p = p := by
    rw [offset,base,← BitVec.and_or_distrib_left,BitVec.or_not_self,BitVec.and_allOnes]
  constructor
  · rintro ⟨h,g⟩
    calc
      a = offset a ||| base a := (rebuild a).symm
      _ = offset b ||| base b := by rw [g,h]
      _ = b := rebuild b
  · rintro rfl
    exact ⟨rfl,rfl⟩

abbrev Page (α : Type) := Address → α
abbrev Chain (α : Type) := List (Address × Page α)
variable {α : Type}

/-- A read walks from the head to the first matching block. -/
def load (zero : α) (a : Address) : Chain α → α
  | [] => zero
  | (id,bytes)::rest => if id = base a then bytes (offset a) else load zero a rest

def set (a : Address) (v : α) (bytes : Page α) : Page α :=
  fun i => if i = offset a then v else bytes i

/-- A hit mutates one payload without moving its node. A miss reaches NULL. -/
def search (a : Address) (v : α) : Chain α → Option (Chain α)
  | [] => none
  | (id,bytes)::rest =>
    if id = base a then some ((id,set a v bytes)::rest)
    else (search a v rest).map ((id,bytes) :: ·)

def store (zero : α) (a : Address) (v : α) (xs : Chain α) : Chain α :=
  match search a v xs with
  | some ys => ys
  | none => (base a,set a v (fun _ => zero)) :: xs

theorem miss (a : Address) (v : α) (xs : Chain α) :
    search a v xs = none ↔ base a ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp [search]
  | cons item rest ih =>
    rcases item with ⟨id,bytes⟩
    by_cases same : id = base a
    · simp [search,same]
    · simp [search,same,Ne.symm same,ih]

theorem absent (z : α) (a : Address) (xs : Chain α)
    (h : base a ∉ xs.map Prod.fst) : load z a xs = z := by
  induction xs with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨id,bytes⟩
    simp only [List.map_cons,List.mem_cons,not_or] at h
    exact (if_neg (Ne.symm h.1) : load z a ((id,bytes)::rest) = _).trans (ih h.2)

theorem hit (z : α) (a b : Address) (v : α) (xs ys : Chain α)
    (h : search a v xs = some ys) :
    ys.map Prod.fst = xs.map Prod.fst ∧
    load z b ys = if b = a then v else load z b xs := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons item rest ih =>
    rcases item with ⟨id,bytes⟩
    by_cases same : id = base a
    · subst id
      simp only [search,if_true,Option.some.injEq] at h
      subst ys
      refine ⟨rfl,?_⟩
      by_cases eq : b = a
      · simp [eq,load,set]
      · by_cases e : base a = base b
        · have diff : offset b ≠ offset a := fun k => eq ((separate b a).mp ⟨e.symm,k⟩)
          simp [load,set,e,diff,eq]
        · simp [load,e,eq]
    · simp only [search,if_neg same] at h
      cases found : search a v rest with
      | none => simp [found] at h
      | some zs =>
        simp [found] at h
        subst ys
        obtain ⟨ids,read⟩ := ih zs found
        refine ⟨by simp [ids],?_⟩
        by_cases e : id = base b
        · have diff : b ≠ a := fun k => same (e.trans (congrArg base k))
          simp [load,e,diff]
        · simp [load,e,read]

theorem loadStore (z : α) (a b : Address) (v : α) (xs : Chain α) :
    load z b (store z a v xs) = if b = a then v else load z b xs := by
  unfold store
  cases h : search a v xs with
  | some ys => exact (hit z a b v xs ys h).2
  | none =>
    by_cases eq : b = a
    · simp [eq,load,set]
    · by_cases e : base a = base b
      · have diff : offset b ≠ offset a := fun k => eq ((separate b a).mp ⟨e.symm,k⟩)
        have empty := absent z b xs (e ▸ (miss a v xs).mp h)
        simp [load,set,e,diff,eq,empty]
      · simp [load,e,eq]

def Unique (xs : Chain α) := (xs.map Prod.fst).Nodup

theorem uniqueStore (z : α) (a : Address) (v : α) (xs : Chain α) (ok : Unique xs) :
    Unique (store z a v xs) := by
  unfold Unique store
  cases h : search a v xs with
  | some ys => simpa only [(hit z a a v xs ys h).1] using (show (xs.map Prod.fst).Nodup from ok)
  | none => exact List.nodup_cons.mpr ⟨(miss a v xs).mp h,ok⟩

#print axioms validOffset
#print axioms separate
#print axioms miss
#print axioms absent
#print axioms hit
#print axioms loadStore
#print axioms uniqueStore
end NiuePay.ClosureStorage
