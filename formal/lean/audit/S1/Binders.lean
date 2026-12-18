import Join

/- Ukehi's join keeps the common prefix and collects each surviving
   edge's suffix. A global Bid can have gaps from other branches or
   concurrent allocations. The position of a variable is its identity's
   first occurrence in the resulting declaration, independent of name. -/
namespace Makoto.S1.Binders

abbrev Bid := UInt64

inductive Spelling where
  | fixed (name : String)
  | witness
  | matchLet
  deriving DecidableEq

inductive Carrier where
  | unit | bool | int | prop
  | list (c : Carrier)
  | vector (c : Carrier)
  | map (k v : Carrier)
  | set (c : Carrier)
  | option (c : Carrier)
  | named (moduleName name : String)
  deriving DecidableEq

structure Binder where
  id : Bid
  carrier : Carrier
  spelling : Spelling
  deriving DecidableEq

abbrev Layout := List Binder
abbrev Ordered (bs : Layout) := bs.Pairwise (fun a b => a.id < b.id)

private def before (a b : Binder) := decide (a.id ≤ b.id)

-- Keep the first occurrence of each consecutive group of equal keys.
def dedup (last : Option Bid) : Layout → Layout
  | [] => []
  | b :: bs =>
    let tail := dedup (some b.id) bs
    if last = some b.id then tail else b :: tail

def normalize (bs : Layout) := dedup none (bs.mergeSort before)

variable {xs ys bs : Layout} {b : Binder} {last : Option Bid} {k : Bid}

private theorem sorted (xs : Layout) :
    (xs.mergeSort before).Pairwise (fun a b => a.id ≤ b.id) := by
  have tr : ∀ a b c, before a b → before b c → before a c := by
    simp only [before,decide_eq_true_eq]
    exact fun _ _ _ => UInt64.le_trans
  have tot : ∀ a b, (before a b || before b a) = true := by
    simp only [before,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => UInt64.le_total _ _
  simpa [before] using List.pairwise_mergeSort tr tot xs

private theorem dedup_strict (ordered : xs.Pairwise (fun a b => a.id ≤ b.id))
    (floor : ∀ a ∈ xs, ∀ i, last = some i → i ≤ a.id) :
    Ordered (dedup last xs) ∧ ∀ a ∈ dedup last xs, ∀ i, last = some i → i < a.id := by
  induction xs generalizing last with
  | nil => simp [Ordered,dedup]
  | cons a rest ih =>
    obtain ⟨lower,tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨strict,higher⟩ := ih (last := some a.id) tail
      (fun x hx i eq => by cases eq; exact lower x hx)
    rw [dedup]
    by_cases eq : last = some a.id
    · subst last
      simp only [if_pos]
      exact ⟨strict,higher⟩
    · simp only [if_neg eq,List.pairwise_cons,List.forall_mem_cons]
      have lt : ∀ i, last = some i → i < a.id := by
        intro i hi
        have le := floor a (by simp) i hi
        have ne : i ≠ a.id := by rintro rfl; contradiction
        exact UInt64.lt_of_le_of_ne le ne
      exact ⟨⟨fun x hx => higher x hx _ rfl,strict⟩,lt,
        fun x hx i hi => UInt64.lt_trans (lt i hi) (higher x hx _ rfl)⟩

theorem ordered (xs : Layout) : Ordered (normalize xs) :=
  (dedup_strict (last := none) (sorted xs) (by simp)).1

private theorem retained (h : b ∈ dedup last xs) : b ∈ xs := by
  induction xs generalizing last with
  | nil => contradiction
  | cons a rest ih =>
    simp only [dedup] at h
    split at h
    · exact .tail _ (ih h)
    · rcases List.mem_cons.mp h with rfl | m
      · exact .head _
      · exact .tail _ (ih m)

private theorem present (h : b ∈ xs) (fresh : last ≠ some b.id) :
    ∃ c ∈ dedup last xs, c.id = b.id := by
  induction xs generalizing last with
  | nil => contradiction
  | cons a rest ih =>
    by_cases same : a.id = b.id
    · exact ⟨a,by simp [dedup,same,fresh],same⟩
    · have mem : b ∈ rest := (List.mem_cons.mp h).resolve_left fun he => same (congrArg Binder.id he.symm)
      obtain ⟨c,hc,e⟩ := ih (last := some a.id) mem (by simpa)
      refine ⟨c,?_,e⟩
      rw [dedup]
      split <;> simp [hc]

abbrev Coherent (xs : Layout) :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b

theorem normalized (ok : Coherent xs) : b ∈ normalize xs ↔ b ∈ xs := by
  have subset : normalize xs ⊆ xs := fun _ m => List.mem_mergeSort.mp (retained m)
  refine ⟨fun h => subset h,fun h => ?_⟩
  obtain ⟨c,hc,e⟩ := present (last := none) ((List.mem_mergeSort (le := before)).mpr h) (by simp)
  rw [← ok c (subset hc) b h e]
  exact hc

-- The observer uses position by identity, never the numeric Bid as an
-- array index. The result is bounded by the binder count.
def position (bs : Layout) (id : Bid) : Option (Fin bs.length) :=
  let j := bs.findIdx (fun b => b.id == id)
  if h : j < bs.length then some ⟨j,h⟩ else none

theorem resolve (ord : Ordered bs) (j : Fin bs.length) :
    position bs k = some j ↔ bs[j.val].id = k := by
  have idx : bs.findIdx (fun b => b.id == k) = j.val ↔ bs[j.val].id = k := by
    rw [List.findIdx_eq j.isLt]
    simp only [beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨And.left, fun eq => ⟨eq,?_⟩⟩
    intro i lt
    have earlier := List.pairwise_iff_getElem.mp ord i j.val (Nat.lt_trans lt j.isLt) j.isLt lt
    rw [eq] at earlier
    exact UInt64.ne_of_lt earlier
  rw [← idx]
  unfold position
  dsimp
  split
  · simp [Fin.ext_iff]
  · simp only [false_iff, reduceCtorEq]
    omega

theorem missing : position bs k = none ↔ ¬ ∃ b ∈ bs, b.id = k := by
  simp [position, List.findIdx_lt_length]

theorem located (ord : Ordered bs) (mem : b ∈ bs) :
    ∃ j : Fin bs.length, position bs b.id = some j ∧ bs[j.val] = b := by
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
  exact ⟨⟨i,h⟩, (resolve ord _).mpr rfl, rfl⟩

theorem distinct (i j : Fin bs.length) (ord : Ordered bs)
    (same : bs[i.val].id = bs[j.val].id) : i = j := by
  have hi := (resolve ord i).mpr same
  have hj := (resolve ord j).mpr (Eq.refl bs[j.val].id)
  exact Option.some.inj (hi.symm.trans hj)

private theorem initial (left : Ordered xs) (right : Ordered ys)
    (subset : xs ⊆ ys) (early : ∀ u ∈ xs, ∀ v ∈ ys, v ∉ xs → u.id < v.id) :
    xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have mx := subset (List.mem_cons_self (a := x) (l := xs))
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hx,tx⟩ := List.pairwise_cons.mp left
      obtain ⟨hy,ty⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        by_cases ne : x = y
        · exact ne
        exfalso
        have hyx := hy x ((List.mem_cons.mp mx).resolve_left ne)
        apply UInt64.lt_asymm hyx
        by_cases mem : y ∈ xs
        · exact hx y mem
        · exact early x (by simp) y (by simp) (by simp [Ne.symm ne,mem])
      subst y
      have suffix : xs <+: ys := by
        apply ih tx ty
        · intro a ha
          have mem := subset (List.mem_cons_of_mem x ha)
          exact (List.mem_cons.mp mem).resolve_left fun e =>
            UInt64.ne_of_lt (hx a ha) (congrArg Binder.id e.symm)
        · intro a ha b hb missing
          have ne : b ≠ x := fun e => UInt64.ne_of_lt (hy b hb) (congrArg Binder.id e.symm)
          exact early a (.tail _ ha) b (.tail _ hb) (by simp [ne,missing])
      obtain ⟨tail,rfl⟩ := suffix
      exact ⟨tail,rfl⟩

variable {A : Type}

structure Arm (A : Type) where
  binders : Layout
  guard : Join.Prior A binders.length
  learned : List (Join.Prior A binders.length)
  current : List (Option Bid)

def pool (pre : Layout) (arms : List (Arm A)) : Layout :=
  pre ++ arms.flatMap (fun a => a.binders.drop pre.length)

def inScope (decl : Layout) : Option Bid → Bool
  | none => true
  | some id => (position decl id).isSome

def Admissible (pre : Layout) (arms : List (Arm A)) (w : Nat) : Prop :=
  arms.isEmpty = false ∧ Ordered pre ∧ Coherent (pool pre arms) ∧
  ∀ a ∈ arms, pre <+: a.binders ∧ Ordered a.binders ∧
    a.current.length = w ∧ a.current.all (inScope a.binders) = true

instance (pre : Layout) (arms : List (Arm A)) (w : Nat) :
    Decidable (Admissible pre arms w) := by
  unfold Admissible Ordered Coherent
  infer_instance

-- The Rust join relies on the allocation discipline of its inputs.
-- Validate that discipline before discarding duplicate declarations.
def collect (pre : Layout) (arms : List (Arm A)) (w : Nat) : Option Layout :=
  if Admissible pre arms w then some (normalize (pool pre arms)) else none

variable {pre : Layout} {arms : List (Arm A)} {a : Arm A} {w : Nat}

theorem accepted :
    collect pre arms w = some bs ↔ Admissible pre arms w ∧ bs = normalize (pool pre arms) := by
  unfold collect
  split <;> simp_all [eq_comm]

private theorem unique (left : Ordered xs) (right : Ordered ys)
    (same : ∀ b, b ∈ xs ↔ b ∈ ys) : xs = ys := by
  have l := initial left right (fun b m => (same b).mp m)
    (fun _ _ b m no => False.elim (no ((same b).mpr m)))
  have r := initial right left (fun b m => (same b).mpr m)
    (fun _ _ b m no => False.elim (no ((same b).mp m)))
  exact l.eq_of_length (Nat.le_antisymm l.length_le r.length_le)

/-- Bid order and exact membership uniquely characterize the joined
declarations, even when several arms share a loop-body suffix. -/
theorem exact_layout :
    collect pre arms w = some bs ↔
      Admissible pre arms w ∧ Ordered bs ∧ (∀ b, b ∈ bs ↔ b ∈ pool pre arms) := by
  rw [accepted]
  constructor
  · rintro ⟨ok,rfl⟩
    exact ⟨ok,ordered _,fun _ => normalized ok.2.2.1⟩
  · rintro ⟨ok,ord,same⟩
    exact ⟨ok,unique ord (ordered _) fun b => (same b).trans (normalized ok.2.2.1).symm⟩

theorem collected (h : collect pre arms w = some bs) :
    Ordered bs ∧ pre <+: bs ∧ ∀ a ∈ arms, a.binders ⊆ bs := by
  obtain ⟨⟨_,ord,ok,edge⟩,rfl⟩ := accepted.mp h
  refine ⟨ordered _,initial ord (ordered _) ?_ ?_,?_⟩
  · exact fun _ m => (normalized ok).mpr (List.mem_append_left _ m)
  · intro x hx y hy external
    have suffix := (List.mem_append.mp ((normalized ok).mp hy)).resolve_left external
    obtain ⟨a,mem,later⟩ := List.mem_flatMap.mp suffix
    obtain ⟨prefixOf,strict,_⟩ := edge a mem
    obtain ⟨tail,eq⟩ := prefixOf
    rw [← eq] at later strict
    rw [List.drop_left] at later
    exact (List.pairwise_append.mp strict).2.2 x hx y later
  · intro a ha b m
    obtain ⟨tail,eq⟩ := (edge a ha).1
    rw [← eq] at m
    apply (normalized ok).mpr
    rcases List.mem_append.mp m with before | after
    · exact List.mem_append_left _ before
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a,ha,by rw [← eq,List.drop_left]; exact after⟩)

theorem prefix_position (h : collect pre arms w = some bs) (j : Fin pre.length) :
    ∃ i : Fin bs.length, position bs pre[j.val].id = some i ∧
      i.val = j.val ∧ bs[i.val] = pre[j.val] := by
  obtain ⟨ord,start,_⟩ := collected h
  refine ⟨⟨j.val,Nat.lt_of_lt_of_le j.isLt start.length_le⟩,?_,rfl,?_⟩
  · exact (resolve ord _).mpr (congrArg Binder.id (start.getElem j.isLt).symm)
  · exact (start.getElem j.isLt).symm

theorem clash {b c : Binder} (m : b ∈ pool pre arms) (n : c ∈ pool pre arms)
    (duplicate : b.id = c.id) (mismatch : b ≠ c) : collect pre arms w = none := by
  have invalid : ¬ Admissible pre arms w := fun h => mismatch (h.2.2.1 b m c n duplicate)
  exact if_neg invalid

theorem unbound (edge : a ∈ arms) (used : some k ∈ a.current)
    (absent : position a.binders k = none) : collect pre arms w = none := by
  have invalid : ¬ Admissible pre arms w := by
    intro ok
    have scope := List.all_eq_true.mp (ok.2.2.2 a edge).2.2.2 _ used
    simp [inScope,absent] at scope
  exact if_neg invalid

def Arm.version (a : Arm A) (i : Nat) : Option Bid := a.current[i]?.join

/-- Reindex any predicate over the original arm's declaration order.
Every source binder needs an actual slot, including unused binders. -/
def translate (bs src : Layout) (q : Join.Prior A src.length) : Join.Prior A bs.length :=
  fun dense => ∃ v : Fin src.length → A,
    (∀ i, (position bs src[i.val].id).map dense = some (v i)) ∧ q v

def Arm.edge (a : Arm A) (bs : Layout) : Join.Edge A bs.length :=
  ⟨translate bs a.binders a.guard, a.learned.map (translate bs a.binders),
    fun i => (a.version i).bind (position bs)⟩

def edges (bs : Layout) (arms : List (Arm A)) := arms.map fun a => a.edge bs

theorem occurrence (ord : Ordered bs) (i : Nat) (j : Fin bs.length) :
    (a.edge bs).current i = some j ↔ a.version i = some bs[j.val].id := by
  change (a.version i).bind (position bs) = some j ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨id,cur,slot⟩
    rwa [(resolve ord j).mp slot]
  · exact fun cur => ⟨_,cur,(resolve ord j).mpr rfl⟩

-- Reversing the map recovers every original version, including absence.
-- In particular an unbound variable cannot be silently treated as moved.
theorem version (h : collect pre arms w = some bs) (mem : a ∈ arms) (i : Nat) :
    ((a.edge bs).current i).map (fun j => bs[j.val].id) = a.version i := by
  obtain ⟨ord,_,sub⟩ := collected h
  cases v : a.version i with
  | none => simp [Arm.edge,v]
  | some id =>
    have used : some id ∈ a.current := by
      unfold Arm.version at v
      cases eq : a.current[i]? with
      | none => simp [eq] at v
      | some u =>
        simp [eq] at v
        exact v ▸ List.mem_of_getElem? eq
    have scope := List.all_eq_true.mp ((accepted.mp h).1.2.2.2 a mem).2.2.2 _ used
    obtain ⟨slot,found⟩ := Option.isSome_iff_exists.mp scope
    obtain ⟨j,jpos,eq⟩ := located ord (sub a mem (List.getElem_mem slot.isLt))
    have same := (resolve ((accepted.mp h).1.2.2.2 a mem).2.1 slot).mp found
    rw [same] at jpos
    simp [Arm.edge,v,jpos,eq,same]

theorem shared_version (h : collect pre arms w = some bs) (mem : a ∈ arms)
    {i : Nat} {j : Fin bs.length} (plan : Join.plan (edges bs arms) i = .same j) :
    a.version i = some bs[j.val].id :=
  (occurrence (collected h).1 _ _).mp
    (Join.shared (show a.edge bs ∈ edges bs arms from List.mem_map_of_mem mem) plan)

inductive Decision where
  | absent
  | same (id : Bid)
  | fresh
  deriving DecidableEq

def classify (arms : List (Arm A)) (i : Nat) : Decision :=
  match arms with
  | [] => .absent
  | e :: rest =>
    match e.version i with
    | none => .absent
    | some id =>
      if ∀ a ∈ rest, (a.version i).isSome = true then
        if ∀ a ∈ rest, a.version i = some id then .same id else .fresh
      else .absent

def expand (bs : Layout) : Join.Plan bs.length → Decision
  | .absent => .absent
  | .same j => .same bs[j.val].id
  | .fresh => .fresh

/-- The version equality and initialization tests on global identities
make exactly the same decisions as the bounded positions in Join. -/
theorem plan_exact (h : collect pre arms w = some bs) (i : Nat) :
    expand bs (Join.plan (edges bs arms) i) = classify arms i := by
  cases arms with
  | nil => rfl
  | cons x xs =>
    have init : (∀ e ∈ xs, ((e.edge bs).current i).isSome = true) ↔
        (∀ e ∈ xs, (e.version i).isSome = true) := by
      apply forall_congr'
      intro e
      apply forall_congr'
      intro mem
      rw [← version h (.tail _ mem) i, Option.isSome_map]
    have same (j : Fin bs.length) :
        (∀ e ∈ xs, (e.edge bs).current i = some j) ↔
        (∀ e ∈ xs, e.version i = some bs[j.val].id) := by
      exact forall_congr' fun e => forall_congr' fun _ => occurrence (a := e) (collected h).1 i j
    simp only [Join.plan,edges,List.map_cons,classify,← version h (.head _) i]
    cases cur : (x.edge bs).current i with
    | none => rfl
    | some j =>
      simp only [List.all_map,List.all_eq_true,Function.comp_apply,beq_iff_eq,
        init,same,Option.map_some]
      split <;> try rfl
      split <;> rfl

-- Join valuations have arbitrary length so new local versions can be
-- appended. Only positions below bs.length refer to these global IDs.
def dense (bs : Layout) (σ : Bid → A) : Join.Valuation A :=
  fun i => σ ((bs[i]?.map Binder.id).getD 0)

def read (bs : Layout) (σ : Bid → A) : Fin bs.length → A :=
  fun i => σ bs[i.val].id

theorem dense_read (bs : Layout) (σ : Bid → A) :
    Join.restrict bs.length (dense bs σ) = read bs σ := by
  funext i
  simp [dense,read,Join.restrict]

theorem translate_iff (ord : Ordered bs) (sub : xs ⊆ bs) (σ : Bid → A)
    (q : Join.Prior A xs.length) :
    translate bs xs q (read bs σ) ↔ q (read xs σ) := by
  have locatedAll : ∀ i : Fin xs.length,
      (position bs xs[i.val].id).map (read bs σ) = some (read xs σ i) := by
    intro i
    obtain ⟨j,h,eq⟩ := located ord (sub (List.getElem_mem i.isLt))
    simp [h,read,eq]
  constructor
  · rintro ⟨v,loc,ok⟩
    have eq : v = read xs σ := funext fun i =>
      Option.some.inj ((loc i).symm.trans (locatedAll i))
    exact eq ▸ ok
  · exact fun ok => ⟨_,locatedAll,ok⟩

structure Arrived (arms : List (Arm A)) (w : Nat) (s : Join.Store A)
    (σ : Bid → A) (a : Arm A) : Prop where
  member : a ∈ arms
  taken : a.guard (read a.binders σ)
  exclusive : ∀ e ∈ arms, e.guard (read e.binders σ) → e = a
  learned : ∀ q ∈ a.learned, q (read a.binders σ)
  current : ∀ i, i < w → ∀ id, a.version i = some id → s i = some (σ id)

variable {σ : Bid → A} {s : Join.Store A}

theorem arrival (h : collect pre arms w = some bs) (raw : Arrived arms w s σ a) :
    Join.Arrived (edges bs arms) w s (dense bs σ) (a.edge bs) := by
  obtain ⟨ord,_,sub⟩ := collected h
  have selected : ∀ e ∈ arms, Join.selected (e.edge bs) (dense bs σ) ↔
      e.guard (read e.binders σ) := by
    intro e mem
    rw [Join.selected,dense_read]
    exact translate_iff ord (sub e mem) σ _
  refine ⟨List.mem_map_of_mem raw.member, (selected a raw.member).mpr raw.taken,?_,?_,?_⟩
  · intro edge member taken
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp member
    exact congrArg (fun z => Arm.edge z bs) (raw.exclusive e mem ((selected e mem).mp taken))
  · intro q member
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp member
    rw [dense_read]
    exact (translate_iff ord (sub a raw.member) σ r).mpr (raw.learned r mem)
  · intro i hi j cur
    have current := raw.current i hi _ ((occurrence ord i j).mp cur)
    exact current.trans (congrArg some (congrFun (dense_read bs σ).symm j))

theorem join (h : collect pre arms w = some bs) (raw : Arrived arms w s σ a) :
    ∃ ρ : Join.Valuation A,
      Join.restrict pre.length ρ = read pre σ ∧
      (∀ b ∈ bs, ∃ j : Fin bs.length, position bs b.id = some j ∧ ρ j.val = σ b.id) ∧
      Join.Matches w s ρ (Join.output (edges bs arms)) ∧
      ∀ f ∈ Join.facts (edges bs arms) w, f ρ := by
  obtain ⟨ρ,old,matching,facts⟩ := Join.join (arrival h raw)
  rw [dense_read] at old
  refine ⟨ρ,?_,?_,matching,facts⟩
  · funext i
    obtain ⟨j,_,place,eq⟩ := prefix_position h i
    have keep : ρ j.val = σ bs[j.val].id := congrFun old j
    rw [eq,place] at keep
    exact keep
  · intro b mem
    obtain ⟨j,pos,eq⟩ := located (collected h).1 mem
    exact ⟨j,pos,(congrFun old j).trans (congrArg (fun x : Binder => σ x.id) eq)⟩

-- The shared loop history appears twice. The two distinct final
-- variables use the same preferred spelling and occur in reverse order.
private def arg : Binder := ⟨3,.int,.fixed "x0"⟩
private def common : Binder := ⟨41,.int,.fixed "x1"⟩
private def temp (k : Bid) : Binder := ⟨k,.int,.fixed "t"⟩

private def branch (shared : Binder) (id : Bid) (taken : Bool) : Arm Nat :=
  ⟨[arg,shared,temp id], fun v => if taken then v 0 = 3 else v 0 ≠ 3,
   [fun v => v 2 = id.toNat], [some 41,some id,if taken then some 3 else none]⟩

private def first := branch common 9000 true
private def second := branch common 77 false
private def layout := [arg,common,temp 77,temp 9000]

theorem sparse : collect [arg] [first,second] 3 = some layout ∧
    (List.range 3).map (Join.output (edges layout [first,second])) = [some 1,some 4,none] := by
  refine ⟨exact_layout.mpr ⟨by decide +kernel,by decide +kernel,?_⟩,by decide +kernel⟩
  intro b
  simp [pool,layout,first,second,branch]
  grind

theorem rejected :
    collect [arg] [first,branch {common with carrier := .bool} 77 false] 3 = none ∧
    collect [arg] [first,branch {common with spelling := .witness} 77 false] 3 = none ∧
    collect [arg] [{first with current := [some 41,some 77,none]},second] 3 = none ∧
    collect [temp 3] [first,second] 3 = none ∧
    collect [arg] ([] : List (Arm Nat)) 3 = none := by
  decide +kernel

private def store : Join.Store Nat := fun i => [41,9000,3][i]?

theorem sparse_join : ∃ ρ : Join.Valuation Nat, ρ 0 = 3 ∧ ρ 4 = 9000 ∧
    ∀ f ∈ Join.facts (edges layout [first,second]) 3, f ρ := by
  have raw : Arrived [first,second] 3 store UInt64.toNat first := by
    refine ⟨by simp, rfl, ?_, ?_, ?_⟩
    · intro a mem taken
      rcases List.mem_cons.mp mem with same | last
      · exact same
      · obtain rfl := List.mem_singleton.mp last
        exact False.elim (taken rfl)
    · intro q mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
    · intro i hi k cur
      have small : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases small with rfl | rfl | rfl <;> cases cur <;> rfl
  obtain ⟨ρ,start,_,matchesStore,proofs⟩ := join sparse.1 raw
  have copied := matchesStore 1 (by decide) 4 (by decide +kernel)
  exact ⟨ρ,congrFun start 0,(Option.some.inj copied).symm,proofs⟩

end Makoto.S1.Binders
