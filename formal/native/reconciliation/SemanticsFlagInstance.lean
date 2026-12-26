import SemanticsFlagHeap

/-! Instances of the premises. `small` is a GMP that keeps the contract of
`Lawful` with one limb. `sampleHeap` gives, for every register state,
execution state, feature vector and old exception, a heap and a layout that
satisfy every premise of the decoder theorems. -/
namespace NiuePay.SemanticsFlagInstance
open SemanticsPending SemanticsFlagMachine SemanticsFlagMemory SemanticsFlagSimulation SemanticsFlagImage
open SemanticsFlagHeap
open SemanticsMachine (Word Val Res Ty join split fetch put within apart fetch_same fetch_put put_outside
  split_length join_split apart_symm)
open SemanticsBodies (Regs wide words Stored Represents join_lt fetch_length)
set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### A GMP with one limb -/

def signed (v : Int) : Nat := if v = 0 then 0 else if v < 0 then 2^32-1 else 1

/-- Store a value of at most 64 bits. An integer without a limb cannot hold
one, and this GMP does not allocate. -/
def assignOne (h : Heap) (a : Nat) (v : Int) : Res (Option Word × Heap) :=
  match fetch h a 4,fetch h (a+8) 8 with
  | some cap,some d =>
    if v = 0 then .ok (none,put h (a+4) ((split 4 0).map some))
    else if join cap = 0 then .error .exhausted
    else .ok (none,put (put h (join d) ((split 8 v.natAbs).map some)) (a+4) ((split 4 (signed v)).map some))
  | _,_ => .error .undefined

def readOne (h : Heap) (a : Nat) : Res (Option Word × Heap) :=
  match fetch h (a+4) 4,fetch h (a+8) 8 with
  | some size,some d =>
    if join size = 0 then .ok (some 0,h) else
      match fetch h (join d) 8 with
      | some limb => .ok (some (BitVec.ofNat 64 (join limb)),h)
      | none => .error .undefined
  | _,_ => .error .undefined

def small : Gmp where
  run name args h :=
    match args with
    | [.ptr a,.int x] => assignOne h a (if name = "__gmpz_set_si" then RuntimeMixed.setSi x else RuntimeMixed.setUi x)
    | [.ptr a] => readOne h a
    | _ => .error .undefined

theorem mpz_same {l : Space} {h k : Heap} {a : Nat} {v : Int} {s : Shape} (m : Mpz l h a v s)
    (words : ∀ x, Contains ⟨a,16⟩ x → k x = h x) (limbs : ∀ x, Contains ⟨s.d,8*s.alloc⟩ x → k x = h x) :
    Mpz l k a v s where
  alloc := by
    obtain ⟨bs,got,eq⟩ := m.alloc
    exact ⟨bs,(fetch_same _ _ _ _ fun x lo hi =>
      words x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩).trans got,eq⟩
  size := by
    obtain ⟨bs,got,eq⟩ := m.size
    exact ⟨bs,(fetch_same _ _ _ _ fun x lo hi =>
      words x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩).trans got,eq⟩
  d := by
    obtain ⟨bs,got,eq⟩ := m.d
    exact ⟨bs,(fetch_same _ _ _ _ fun x lo hi =>
      words x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩).trans got,eq⟩
  aligned := m.aligned
  room := m.room
  limbs := by
    rw [← m.limbs]
    have := m.room
    exact fetch_same _ _ _ _ fun x lo hi => limbs x ⟨lo,by change x < s.d + 8*s.alloc; omega⟩
  value := m.value
  normal := m.normal
  arena := m.arena

theorem fetch_split (h : Heap) (a n x : Nat) : fetch (put h a ((split n x).map some)) a n = some (split n x) := by
  have := fetch_put h a (split n x)
  rwa [split_length] at this

theorem put_split (h : Heap) (a n x y : Nat) (out : y < a ∨ a + n ≤ y) :
    put h a ((split n x).map some) y = h y := by
  apply put_outside
  rwa [List.length_map,split_length]

theorem fetch_front {h : Heap} {a n m : Nat} {bs : List UInt8} (got : fetch h a n = some bs) (le : m ≤ n) :
    fetch h a m = some (bs.take m) := by
  induction m generalizing a n bs with
  | zero => rfl
  | succ m ih =>
    match n with
    | 0 => omega
    | n+1 =>
      simp only [fetch] at got ⊢
      cases first : h a with
      | none => simp [first] at got
      | some b =>
        cases more : fetch h (a+1) n with
        | none => simp [first,more] at got
        | some cs =>
          simp only [first,more,Option.some.injEq] at got
          subst got
          rw [ih more (by omega)]
          rfl

theorem join_take (bs : List UInt8) (n : Nat) (le : n ≤ bs.length) : join (bs.take n) = join bs % 256^n := by
  induction n generalizing bs with
  | zero => simp [join,Nat.mod_one]
  | succ n ih =>
    cases bs with
    | nil => simp at le
    | cons b bs =>
      simp only [List.length_cons,Nat.add_le_add_iff_right] at le
      have lt := b.toNat_lt
      simp only [List.take_succ_cons,join,ih bs le,Nat.pow_succ,Nat.mul_comm (256^n) 256]
      have low : (b.toNat + 256 * join bs) % 256 = b.toNat := by omega
      have high : (b.toNat + 256 * join bs) / 256 = join bs := by omega
      rw [Nat.mod_mul,low,high]

/-- The bytes of an integer of at most one limb. -/
theorem one_limb {l : Space} {h : Heap} {a alloc d : Nat} {v : Int} (bound : v.natAbs < 2^64)
    (cap : ∃ bs, fetch h a 4 = some bs ∧ join bs = alloc) (size : fetch h (a+4) 4 = some (split 4 (signed v)))
    (at_ : ∃ bs, fetch h (a+8) 8 = some bs ∧ join bs = d) (aligned : d % 8 = 0) (enough : v ≠ 0 → 1 ≤ alloc)
    (limb : v ≠ 0 → fetch h d 8 = some (split 8 v.natAbs))
    (arena : ∀ x, Contains ⟨d,8*alloc⟩ x → l.arena x = true) :
    Mpz l h a v ⟨alloc,signed v,d,if v = 0 then [] else split 8 v.natAbs⟩ := by
  have count : (⟨alloc,signed v,d,if v = 0 then [] else split 8 v.natAbs⟩ : Shape).count = if v = 0 then 0 else 1 := by
    simp only [Shape.count,signed]
    split
    · simp
    · split <;> simp
  have total : join (split 8 v.natAbs) = v.natAbs := by
    rw [join_split]
    exact Nat.mod_eq_of_lt bound
  refine {
    alloc := cap, size := ⟨_,size,?_⟩, d := at_, aligned := aligned
    room := ?_, limbs := ?_, value := ?_, normal := ?_, arena := arena }
  · rw [join_split]
    change signed v % 256^4 = signed v
    unfold signed
    split
    · rfl
    · split <;> rfl
  · rw [count]
    change _ ≤ alloc
    split
    · omega
    · rename_i nz; exact enough nz
  · rw [count]
    change fetch h d _ = some (if v = 0 then [] else split 8 v.natAbs)
    by_cases zero : v = 0
    · simp [zero,fetch]
    · simp only [if_neg zero,Nat.mul_one]
      exact limb zero
  · change v = if signed v < 2^31 then ((join (if v = 0 then [] else split 8 v.natAbs) : Nat) : Int)
      else -((join (if v = 0 then [] else split 8 v.natAbs) : Nat) : Int)
    by_cases zero : v = 0
    · simp [zero,signed,join]
    · rw [if_neg zero,total]
      by_cases neg : v < 0
      · rw [show signed v = 2^32-1 by simp [signed,zero,neg],if_neg (by omega)]
        omega
      · rw [show signed v = 1 by simp [signed,zero,neg],if_pos (by omega)]
        omega
  · by_cases zero : v = 0
    · exact .inl (by rw [count,if_pos zero])
    · refine .inr ?_
      rw [count,if_neg zero]
      change 1 ≤ join (if v = 0 then [] else split 8 v.natAbs)
      rw [if_neg zero,total]
      omega

theorem set_ok {l : Space} {h : Heap} {full : Prop} {live : Nat → Prop} {value : RuntimeMixed.Heap}
    (all : Integers l h full live value) {a : Nat} (la : live a) (v : Int) (bound : v.natAbs < 2^64) :
    (∃ k, assignOne h a v = .ok (none,k) ∧ Integers l k full live (RuntimeMixed.put value a v) ∧
      ∀ x, ¬ Contains ⟨a,16⟩ x → l.arena x = false → k x = h x) ∨
    (assignOne h a v = .error .exhausted ∧ ¬ full) := by
  obtain ⟨shape,each,pair⟩ := all
  obtain ⟨number,dark,limb⟩ := each a la
  obtain ⟨cap,gotc,eqc⟩ := number.alloc
  obtain ⟨d,gotd,eqd⟩ := number.d
  by_cases none_ : v ≠ 0 ∧ (shape a).alloc = 0
  · refine .inr ⟨?_,fun yes => ?_⟩
    · simp only [assignOne,gotc,gotd,if_neg none_.1,eqc,none_.2,if_true]
    · have := limb yes
      omega
  · -- the new heap differs from the old one in the size word and one limb
    have keyed : ∃ k, assignOne h a v = .ok (none,k) ∧
        fetch k (a+4) 4 = some (split 4 (signed v)) ∧ (v ≠ 0 → fetch k (shape a).d 8 = some (split 8 v.natAbs)) ∧
        ∀ x, ¬ (a+4 ≤ x ∧ x < a+8) → ¬ (v ≠ 0 ∧ (shape a).d ≤ x ∧ x < (shape a).d + 8) → k x = h x := by
      by_cases zero : v = 0
      · refine ⟨put h (a+4) ((split 4 0).map some),by simp only [assignOne,gotc,gotd,if_pos zero],?_,
          fun no => absurd zero no,fun x out _ => put_split _ _ _ _ _ (by omega)⟩
        rw [show signed v = 0 by simp [signed,zero]]
        exact fetch_split _ _ _ _
      · have some_ : (shape a).alloc ≠ 0 := fun no => none_ ⟨zero,no⟩
        refine ⟨put (put h (shape a).d ((split 8 v.natAbs).map some)) (a+4) ((split 4 (signed v)).map some),
          by simp only [assignOne,gotc,gotd,if_neg zero,eqc,if_neg some_,eqd],fetch_split _ _ _ _,fun _ => ?_,
          fun x out out' => ?_⟩
        · refine (fetch_same _ _ _ _ fun x lo hi => ?_).trans (fetch_split h _ _ _)
          refine put_split _ _ _ _ _ ?_
          have lit := number.arena x ⟨lo,by change x < (shape a).d + 8*(shape a).alloc; omega⟩
          by_cases inside : a+4 ≤ x ∧ x < a+8
          · have := dark x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩
            rw [lit] at this
            cases this
          · omega
        · rw [put_split _ _ _ _ _ (by omega),put_split _ _ _ _ _ (by omega)]
    obtain ⟨k,ran,size,limbs,same⟩ := keyed
    -- one limb lies in the storage of `a`
    have inlimb : ∀ x, v ≠ 0 → (shape a).d ≤ x → x < (shape a).d + 8 → Contains ⟨(shape a).d,8*(shape a).alloc⟩ x := by
      intro x nz lo hi
      have : (shape a).alloc ≠ 0 := fun no => none_ ⟨nz,no⟩
      exact ⟨lo,by change x < (shape a).d + 8*(shape a).alloc; omega⟩
    refine .inl ⟨k,ran,?_,fun x out lit => ?_⟩
    · let new : Shape := ⟨(shape a).alloc,signed v,(shape a).d,if v = 0 then [] else split 8 v.natAbs⟩
      refine ⟨fun b => if b = a then new else shape b,fun b lb => ?_,fun b c lb lc ne => ?_⟩
      · by_cases here : b = a
        · subst here
          simp only [if_true,RuntimeMixed.put]
          refine ⟨?_,dark,limb⟩
          have quiet : ∀ x, (b ≤ x ∧ x < b+4) ∨ (b+8 ≤ x ∧ x < b+16) → k x = h x := by
            intro x where_
            refine same x (by omega) fun ⟨nz,lo,hi⟩ => ?_
            have lit := number.arena x (inlimb x nz lo hi)
            rw [dark x ⟨by change b ≤ x; omega,by change x < b+16; omega⟩] at lit
            cases lit
          exact one_limb bound ⟨cap,(fetch_same _ _ _ _ fun x lo hi => quiet x (by omega)).trans gotc,eqc⟩ size
            ⟨d,(fetch_same _ _ _ _ fun x lo hi => quiet x (by omega)).trans gotd,eqd⟩ number.aligned
            (fun nz => Nat.one_le_iff_ne_zero.mpr fun no => none_ ⟨nz,no⟩) limbs number.arena
        · obtain ⟨other,dark',limb'⟩ := each b lb
          obtain ⟨words_,limbs_⟩ := pair b a lb la here
          simp only [if_neg here,RuntimeMixed.put]
          refine ⟨mpz_same other (fun x seen => ?_) (fun x seen => ?_),dark',limb'⟩
          · refine same x (fun in_ => ?_) (fun ⟨nz,lo,hi⟩ => ?_)
            · simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at words_
              obtain ⟨lo,hi⟩ := seen
              change b ≤ x at lo
              change x < b+16 at hi
              omega
            · have lit := number.arena x (inlimb x nz lo hi)
              rw [dark' x seen] at lit
              cases lit
          · refine same x (fun in_ => ?_) (fun ⟨nz,lo,hi⟩ => ?_)
            · have lit := other.arena x seen
              rw [dark x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩] at lit
              cases lit
            · have := inlimb x nz lo hi
              simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at limbs_
              simp only [Contains] at this seen
              omega
      · have ds : ∀ b, (if b = a then new else shape b).d = (shape b).d ∧
            (if b = a then new else shape b).alloc = (shape b).alloc := by
          intro b
          by_cases here : b = a
          · subst here; simp [new]
          · simp [here]
        rw [(ds b).1,(ds b).2,(ds c).1,(ds c).2]
        exact pair b c lb lc ne
    · refine same x (fun in_ => out ⟨by change a ≤ x; omega,by change x < a+16; omega⟩) (fun ⟨nz,lo,hi⟩ => ?_)
      rw [number.arena x (inlimb x nz lo hi)] at lit
      cases lit

theorem get_ok {l : Space} {h : Heap} {a : Nat} {v : Int} {s : Shape} (m : Mpz l h a v s) :
    readOne h a = .ok (some (RuntimeMixed.getUi v),h) := by
  obtain ⟨size,gots,eqs⟩ := m.size
  obtain ⟨d,gotd,eqd⟩ := m.d
  have abs : v.natAbs = join s.limbs := by
    rw [m.value]
    split <;> omega
  have len := fetch_length m.limbs
  simp only [readOne,gots,gotd,eqs,eqd,RuntimeMixed.getUi,abs]
  by_cases zero : s.size = 0
  · have none_ : s.count = 0 := by simp [Shape.count,zero]
    have empty : s.limbs = [] := List.length_eq_zero_iff.mp (by rw [len,none_])
    simp [zero,empty,join]
  · have lt : s.size < 2^32 := by
      have := join_lt size
      rw [fetch_length gots,eqs] at this
      exact this
    have one : 1 ≤ s.count := by
      unfold Shape.count
      split <;> omega
    rw [if_neg zero,fetch_front m.limbs (m := 8) (by omega)]
    simp only [join_take _ 8 (by omega : 8 ≤ s.limbs.length)]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp

/-- The stated contract of GMP has an instance in every address space. -/
theorem small_lawful (l : Space) : Lawful l small := by
  intro value name args a n answer after contract h full live all la
  cases contract with
  | set_ui a x =>
    change _ ∨ (assignOne h a (RuntimeMixed.setUi x) = _ ∧ _)
    exact set_ok all la _ (by simpa [RuntimeMixed.setUi] using x.isLt)
  | set_si a x =>
    refine set_ok all la (RuntimeMixed.setSi x) ?_
    have := x.isLt
    simp only [RuntimeMixed.setSi,BitVec.toInt]
    split <;> omega
  | get_ui a =>
    obtain ⟨shape,each,_⟩ := all
    exact .inl ⟨h,get_ok (each a la).1,⟨shape,each,by assumption⟩,fun _ _ _ => rfl⟩

/-! ### A heap for every state -/

def puts (h : Heap) : List (Nat × List UInt8) → Heap
  | [] => h
  | w::ws => puts (put h w.1 (w.2.map some)) ws

theorem puts_outside (ws : List (Nat × List UInt8)) (h : Heap) (x : Nat)
    (out : ∀ w ∈ ws, x < w.1 ∨ w.1 + w.2.length ≤ x) : puts h ws x = h x := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    rw [puts,ih _ fun q mem => out q (List.mem_cons_of_mem _ mem)]
    apply put_outside
    rw [List.length_map]
    exact out w List.mem_cons_self

theorem puts_fetch (ws : List (Nat × List UInt8)) (h : Heap)
    (sep : ws.Pairwise fun p q => p.1 + p.2.length ≤ q.1 ∨ q.1 + q.2.length ≤ p.1) :
    ∀ w ∈ ws, fetch (puts h ws) w.1 w.2.length = some w.2 := by
  induction ws generalizing h with
  | nil => intro _ mem; cases mem
  | cons w ws ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sep
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine (fetch_same _ _ _ _ fun x lo hi => puts_outside ws _ x fun r hr => ?_).trans (fetch_put _ _ _)
      have := first r hr
      omega
    · exact ih _ rest q mem

theorem fetch_append {h : Heap} {a : Nat} {xs ys : List UInt8} (got : fetch h a (xs.length + ys.length) = some (xs ++ ys)) :
    fetch h a xs.length = some xs ∧ fetch h (a + xs.length) ys.length = some ys := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,by simpa using got⟩
  | cons x xs ih =>
    have shape : (x::xs).length + ys.length = (xs.length + ys.length) + 1 := by simp only [List.length_cons]; omega
    rw [shape] at got
    simp only [fetch,List.cons_append,List.length_cons] at got ⊢
    cases first : h a with
    | none => simp [first] at got
    | some b =>
      cases more : fetch h (a+1) (xs.length + ys.length) with
      | none => simp [first,more] at got
      | some cs =>
        simp only [first,more,Option.some.injEq,List.cons.injEq] at got
        obtain ⟨rfl,rfl⟩ := got
        obtain ⟨one,two⟩ := ih more
        rw [one]
        exact ⟨rfl,by rw [← two]; congr 1; omega⟩

theorem fetch_index {h : Heap} {a n : Nat} {bs : List UInt8} (got : fetch h a n = some bs) (i : Nat) (lt : i < n) :
    h (a+i) = some (bs.getD i 0) := by
  induction n generalizing a bs i with
  | zero => omega
  | succ n ih =>
    simp only [fetch] at got
    cases first : h a with
    | none => simp [first] at got
    | some b =>
      cases more : fetch h (a+1) n with
      | none => simp [first,more] at got
      | some cs =>
        simp only [first,more,Option.some.injEq] at got
        subst got
        match i with
        | 0 => simpa using first
        | i+1 =>
          have := ih more i (by omega)
          rw [show a + (i+1) = a + 1 + i by omega,this]
          rfl

def sampleBase (i : Nat) : Nat := 4096 + 512*i
def samplePlace (k : Nat) : Nat := match cells[k]? with
  | some e => sampleBase e.1 + e.2.1
  | none => 0
def limbAt : Nat := 24576
def sampleStrings : Strings := ⟨⟨14336,8⟩,⟨14400,8⟩⟩

/-- Stack slots from 16384, new heap objects from 20480 and one limb. -/
def sampleSpace (m : Machine) (known : Bool) : Space where
  regions := objects.mapIdx fun i s => ⟨sampleBase i,s.2⟩
  place := samplePlace
  slot n := some (16384 + 16*n)
  grant n := some (if n = 0 then 14336 else bif m.owns && n.beq 1 then 14400 else 20480 + 64*n)
  arena x := decide (limbAt ≤ x ∧ x < limbAt + 8)
  known := known

/-- The bytes of block `k`. -/
def content (m : Machine) (k : Nat) : List UInt8 :=
  if k < 9 then split 8 (((words m.regs)[k]?).getD 0).toNat else
  match k with
  | 9 => split 8 (samplePlace 26)
  | 10 => split 1 m.pending.toNat
  | 11 => split 8 (samplePlace 27)
  | 18 => split 8 m.it.toNat
  | 19 => (split 4 1 ++ split 4 (signed m.scratch)) ++ split 8 limbAt
  | 20 => split 8 0 ++ split 8 (samplePlace 25)
  | 21 => split 8 m.thumb.toNat
  | 22 => split 8 m.nrw.toNat
  | 25 => (List.range 258).map fun i => UInt8.ofNat (SemanticsFlagHeap.bit (m.feature i)).toNat
  | 26 => (split 4 m.tag.val ++ split 4 0) ++ split 8 14400
  | 27 => split 8 14336
  | k => (chars k).map UInt8.ofNat

def sampleWrites (m : Machine) : List (Nat × List UInt8) :=
  (limbAt,split 8 m.scratch.natAbs) :: (List.range 28).map fun k => (samplePlace k,content m k)

def sampleHeap (m : Machine) : Heap := puts (fun _ => some 0) (sampleWrites m)

theorem object_sizes : ∀ i s, objects[i]? = some s → i < 20 ∧ 0 < s.2 ∧ s.2 ≤ 512 := by
  have all : ∀ s ∈ objects, 0 < s.2 ∧ s.2 ≤ 512 := by decide
  intro i s hs
  exact ⟨(List.getElem?_eq_some_iff.mp hs).1,all s (List.mem_of_getElem? hs)⟩

theorem sample_region {m : Machine} {known : Bool} {p : Span} (mem : p ∈ (sampleSpace m known).regions) :
    4096 ≤ p.base ∧ p.base + p.size ≤ 14336 := by
  obtain ⟨i,lt,rfl⟩ := List.mem_mapIdx.mp mem
  have := object_sizes i _ (List.getElem?_eq_getElem lt)
  simp only [sampleBase]
  omega

theorem sample_linked (m : Machine) (known : Bool) : Linked (sampleSpace m known) sampleBase where
  objects i s hs := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hs
    exact List.mem_mapIdx.mpr ⟨i,lt,by rw [eq]⟩
  disjoint i j s t ne hs ht := by
    have := object_sizes i s hs
    have := object_sizes j t ht
    simp only [apart,sampleBase,Bool.or_eq_true,decide_eq_true_eq]
    omega
  aligned i s _ _ := by simp only [sampleBase]; omega
  place k e he := by simp only [sampleSpace,samplePlace,he]
  dark p mem := by
    have := sample_region mem
    refine ⟨by omega,fun x seen => ?_⟩
    simp only [Contains] at seen
    simp only [sampleSpace,limbAt,decide_eq_false_iff_not]
    omega

theorem content_length (m : Machine) : ∀ k < 28, (content m k).length = width k := by
  intro k lt
  by_cases small : k < 9
  · simp only [content,if_pos small,split_length]
    have all : ∀ k < 9, 8 = width k := by decide
    exact all k small
  · match k with
    | 9 | 10 | 11 | 18 | 19 | 20 | 21 | 22 | 26 | 27 =>
      simp only [content,if_neg small,List.length_append,split_length]
      decide
    | 25 =>
      simp only [content,if_neg small,List.length_map,List.length_range]
      decide
    | 12 | 13 | 14 | 15 | 16 | 17 | 23 | 24 =>
      simp only [content,if_neg small,List.length_map]
      decide
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
    | k+28 => omega

theorem place_low (k : Nat) (lt : k < 28) : samplePlace k + width k ≤ 14336 := by
  have all : ∀ k < 28, samplePlace k + width k ≤ 14336 := by decide
  exact all k lt

theorem sample_apart (m : Machine) : (sampleWrites m).Pairwise fun p q =>
    p.1 + p.2.length ≤ q.1 ∨ q.1 + q.2.length ≤ p.1 := by
  refine List.pairwise_cons.mpr ⟨?_,?_⟩
  · intro q mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hk
    have := place_low k lt
    dsimp only
    rw [content_length m k lt]
    exact .inr (by simp only [limbAt]; omega)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 28))
    intro j k hj hk ne
    have lj := List.mem_range.mp hj
    have lk := List.mem_range.mp hk
    dsimp only
    rw [content_length m j lj,content_length m k lk]
    have := glob_apart (sample_linked m true) lj lk ne
    simpa only [apart,Bool.or_eq_true,decide_eq_true_eq] using this

theorem sample_bytes (m : Machine) (k : Nat) (lt : k < 28) :
    fetch (sampleHeap m) (samplePlace k) (content m k).length = some (content m k) :=
  puts_fetch _ _ (sample_apart m) (samplePlace k,content m k)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩))

theorem stored_split {h : Heap} {a n x : Nat} {w : Word} (got : fetch h a n = some (split n x))
    (eq : BitVec.ofNat 64 (x % 256^n) = w) : Stored h a n w := ⟨_,got,by rw [join_split]; exact eq⟩

theorem sample_shows (m : Machine) (bound : m.scratch.natAbs < 2^64) (known : Bool) :
    Shows (sampleSpace m known) (sampleHeap m) m sampleStrings := by
  have eight : ∀ k x, k < 28 → content m k = split 8 x → fetch (sampleHeap m) (samplePlace k) 8 = some (split 8 x) := by
    intro k x lt eq
    have := sample_bytes m k lt
    rwa [eq,split_length] at this
  have wide8 : ∀ {n} (b : BitVec n), n ≤ 64 → BitVec.ofNat 64 (b.toNat % 256^8) = wide b := by
    intro n b le
    have lt : b.toNat < 2^64 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) le)
    apply BitVec.eq_of_toNat_eq
    simp [wide]
  have front19 := fetch_append (xs := split 4 1 ++ split 4 (signed m.scratch)) (ys := split 8 limbAt)
    (by rw [← List.length_append]; exact sample_bytes m 19 (by omega))
  have inner19 := fetch_append (xs := split 4 1) (ys := split 4 (signed m.scratch))
    (by rw [← List.length_append]; exact front19.1)
  have back20 := fetch_append (xs := split 8 0) (ys := split 8 (samplePlace 25))
    (by rw [← List.length_append]; exact sample_bytes m 20 (by omega))
  have front26 := fetch_append (xs := split 4 m.tag.val ++ split 4 0) (ys := split 8 14400)
    (by rw [← List.length_append]; exact sample_bytes m 26 (by omega))
  have inner26 := fetch_append (xs := split 4 m.tag.val) (ys := split 4 0)
    (by rw [← List.length_append]; exact front26.1)
  simp only [List.length_append,split_length] at front19 inner19 back20 front26 inner26
  refine {
    regs := represents_iff.mpr fun k lt x hx => ?_
    it := stored_split (eight 18 _ (by omega) rfl) (wide8 _ (by omega))
    thumb := stored_split (eight 21 _ (by omega) rfl) (wide8 _ (by omega))
    nrw := stored_split (eight 22 _ (by omega) rfl) (wide8 _ (by omega))
    pending := ?_, error := ?_, location := ?_, tag := ?_, text := ?_, payload := fun _ => ?_, array := ?_
    features := ?_, scratch := ?_, literals := ?_ }
  · refine stored_split (eight k x.toNat (by omega) (by
      simp only [content,if_pos lt,Option.mem_def.mp hx,Option.getD_some])) ?_
    exact SemanticsMachine.norm_size .i64 x
  · have got := sample_bytes m 10 (by omega)
    change fetch _ _ (split 1 m.pending.toNat).length = some (split 1 m.pending.toNat) at got
    rw [split_length] at got
    refine stored_split got ?_
    have lt := m.pending.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp [wide]
  · exact ⟨_,eight 9 _ (by omega) rfl,by rw [join_split]; rfl⟩
  · exact ⟨_,eight 11 _ (by omega) rfl,by rw [join_split]; rfl⟩
  · refine stored_split inner26.1 ?_
    have := m.tag.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  · exact ⟨_,eight 27 _ (by omega) rfl,by rw [join_split]; decide⟩
  · exact ⟨_,front26.2,by rw [join_split]; decide⟩
  · exact ⟨_,back20.2,by rw [join_split]; rfl⟩
  · intro i lt
    have got := sample_bytes m 25 (by omega)
    have one := fetch_index got i (by
      change i < ((List.range 258).map _).length
      rw [List.length_map,List.length_range]
      exact lt)
    change _ = some (((List.range 258).map fun i => UInt8.ofNat (SemanticsFlagHeap.bit (m.feature i)).toNat).getD i 0) at one
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.getD_some] at one
    have small : (SemanticsFlagHeap.bit (m.feature i)).toNat < 256 := by
      cases m.feature i <;> decide
    have := (byte_stored small).mp one
    rwa [BitVec.ofNat_toNat,BitVec.setWidth_eq] at this
  · refine ⟨_,one_limb bound ⟨_,inner19.1,rfl⟩ inner19.2 ⟨_,front19.2,rfl⟩ (by rw [join_split]; decide)
      (fun _ => by rw [join_split]; decide) (fun _ => ?_) (fun x seen => ?_)⟩
    · rw [join_split]
      have := puts_fetch (sampleWrites m) (fun _ => some 0) (sample_apart m) (limbAt,split 8 m.scratch.natAbs)
        List.mem_cons_self
      rwa [split_length] at this
    · rw [join_split,join_split] at seen
      simp only [Contains] at seen
      exact decide_eq_true seen
  · intro q mem i lt
    obtain ⟨which,eq⟩ := texts_all q mem
    have small : q.1 < 28 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      omega
    have same : content m q.1 = (chars q.1).map UInt8.ofNat := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
    have got := sample_bytes m q.1 small
    rw [same] at got
    rw [eq] at lt ⊢
    have one := fetch_index got i (by rwa [List.length_map])
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some] at one
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    exact one

theorem sample_owns (m : Machine) (known : Bool) : Owns (sampleSpace m known) m sampleStrings := by
  have both : ∀ q ∈ held m sampleStrings, q.2 = ⟨14336,8⟩ ∨ q.2 = ⟨14400,8⟩ := by
    intro q mem
    unfold held at mem
    cases h : m.owns <;> simp [h] at mem
    · subst mem; exact .inl rfl
    · rcases mem with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  refine ⟨fun q mem => ?_,fun q mem => ?_,fun q mem p hp => ?_,fun _ => rfl⟩
  · rcases both q mem with h | h <;> rw [h] <;> decide
  · refine ⟨by rcases both q mem with h | h <;> rw [h] <;> decide,fun x seen => ?_⟩
    simp only [sampleSpace,limbAt,decide_eq_false_iff_not]
    rcases both q mem with h | h <;> rw [h] at seen <;> simp only [Contains] at seen <;> omega
  · have := sample_region hp
    simp only [apart,Bool.or_eq_true,decide_eq_true_eq]
    rcases both q mem with h | h <;> rw [h] <;> dsimp only <;> omega

theorem sample_granted (m : Machine) (known : Bool) : Granted (sampleSpace m known) m sampleStrings := by
  intro q mem
  unfold held at mem
  cases h : m.owns <;> simp [h] at mem
  · subst mem; rfl
  · rcases mem with rfl | rfl
    · rfl
    · simp [sampleSpace,h,sampleStrings]

theorem sample_room (m : Machine) (known : Bool) :
    (setup (sampleSpace m known) (sampleHeap m) m sampleStrings).room := by
  have far : ∀ p ∈ (sampleSpace m known).regions ++ (held m sampleStrings).map Prod.snd, p.base + p.size ≤ 14408 := by
    intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · have := sample_region mem
      omega
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      unfold held at hq
      cases h : m.owns <;> simp [h] at hq
      · subst hq; decide
      · rcases hq with rfl | rfl <;> decide
  refine ⟨?_,16384,20480,?_⟩
  · have front := fetch_append (xs := split 4 1 ++ split 4 (signed m.scratch)) (ys := split 8 limbAt)
      (by rw [← List.length_append]; exact sample_bytes m 19 (by omega))
    have inner := fetch_append (xs := split 4 1) (ys := split 4 (signed m.scratch))
      (by rw [← List.length_append]; exact front.1)
    simp only [split_length] at inner
    exact ⟨_,inner.1,by rw [join_split]; decide⟩
  · refine {
      slot := fun _ _ => rfl, grant := ?_, stack := ?_, heap := ?_, both := rfl, top := ⟨by change 16384 + 16*160 < _; decide,by change 20480 + 64*3 < _; decide⟩
      aligned := by decide, arena := ?_ }
    · intro n lo hi
      change (held m sampleStrings).length ≤ n at lo
      change some _ = some (20480 + 64*n)
      unfold held at lo
      cases h : m.owns with
      | false =>
        simp [h] at lo
        rw [if_neg (by omega)]
        rfl
      | true =>
        simp [h] at lo
        rw [if_neg (by omega)]
        have : n.beq 1 = false := by
          match n with
          | 0 | 1 => omega
          | n+2 => rfl
        rw [this]
        rfl
    · intro p mem
      have := far p mem
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq]
      omega
    · intro p mem
      have := far p mem
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq]
      omega
    · intro x seen
      change decide _ = false
      simp only [Contains,setup,slotLimit,heapLimit] at seen
      simp only [limbAt,decide_eq_false_iff_not]
      omega

/-- Every premise of the decoder theorems holds together, for every machine
state whose scratch integer fits one limb and for both replies of
`llvm.objectsize`. -/
theorem premises (m : Machine) (bound : m.scratch.natAbs < 2^64) (known : Bool) :
    ∃ l base h s g, l.known = known ∧ Linked l base ∧ Shows l h m s ∧ Owns l m s ∧ Granted l m s ∧
      Lawful l g ∧ (setup l h m s).room :=
  ⟨sampleSpace m known,sampleBase,sampleHeap m,sampleStrings,small,rfl,sample_linked m known,
    sample_shows m bound known,sample_owns m known,sample_granted m known,small_lawful _,sample_room m known⟩

#print axioms mpz_same
#print axioms fetch_split
#print axioms put_split
#print axioms fetch_front
#print axioms join_take
#print axioms one_limb
#print axioms set_ok
#print axioms get_ok
#print axioms small_lawful
#print axioms puts_outside
#print axioms puts_fetch
#print axioms fetch_append
#print axioms fetch_index
#print axioms object_sizes
#print axioms sample_region
#print axioms sample_linked
#print axioms content_length
#print axioms place_low
#print axioms sample_apart
#print axioms sample_bytes
#print axioms stored_split
#print axioms sample_shows
#print axioms sample_owns
#print axioms sample_granted
#print axioms sample_room
#print axioms premises
end NiuePay.SemanticsFlagInstance
