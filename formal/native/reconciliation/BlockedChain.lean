import BlockedSource

/-! Compose the grouped batch over the sixteen contiguous slices of the
retail driver. We start from typed rows with eight equal-length columns.
The caller tests the returned count and low status byte after each call.
The global accepted index is an observation of that trace. It is not a
value published by a failing assertion handler. Byte loads, descriptor
addresses and the instruction semantics remain separate premises. -/
namespace NiuePay.BlockedChain
open Batch
open BlockedSource (raw input pack execute inputs checkedStep)
open BlockedLoop (Octet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Take n consecutive slices with stride w. -/
def slices {α : Type} (w : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | n+1, rs => rs.take w :: slices w n (rs.drop w)

theorem concat {α : Type} (w n : Nat) (rs : List α) :
    (slices w n rs).flatten = rs.take (n*w) := by
  induction n generalizing rs with
  | zero => simp [slices]
  | succ n ih =>
    rw [slices, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, List.take_add]

theorem widths {α : Type} {w n : Nat} {rs : List α} (size : n*w ≤ rs.length) :
    (slices w n rs).map List.length = List.replicate n w := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at size
    rw [slices, List.map_cons, List.length_take_of_le (by omega),
        ih (by rw [List.length_drop]; omega), List.replicate_succ]

private theorem full {α : Type} {w n : Nat} {rs chunk : List α}
    (size : n*w ≤ rs.length) (mem : chunk ∈ slices w n rs) :
    chunk.length = w := by
  have x : chunk.length ∈ (slices w n rs).map List.length := List.mem_map_of_mem mem
  rw [widths size, List.mem_replicate] at x
  exact x.2

def lanes (xs : List Row) : Octet :=
  fun i => raw (xs[i.val]?.getD ⟨0,0,0,0,0,0,0,0⟩)

theorem laneOrder {xs : List Row} (size : xs.length = 8) :
    (BlockedLoop.ordered (lanes xs)).map input = xs := by
  have slots : BlockedLoop.slots = List.finRange 8 := by decide
  rw [BlockedLoop.ordered, slots]
  apply List.ext_getElem (by simp [size])
  intro i hi hx
  rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
  change input (raw (xs[i]?.getD _)) = _
  rw [List.getElem?_eq_getElem hx]
  rfl

def group (xs : List Row) := (slices 8 32 xs).map lanes
def groups (rs : List Row) := (slices 256 (rs.length / 256) rs).map group
def tail (rs : List Row) := (rs.drop (rs.length / 256 * 256)).map raw

theorem groupOrder {xs : List Row} (size : xs.length = 256) :
    (group xs).length = 32 ∧ (BlockedLoop.rows (group xs)).map input = xs := by
  have enough : 32*8 ≤ xs.length := by omega
  have count := congrArg List.length (widths enough)
  refine ⟨by simp only [List.length_map, List.length_replicate] at count; simpa [group] using count, ?_⟩
  have merge : (slices 8 32 xs).map (List.map input ∘ BlockedLoop.ordered ∘ lanes) =
      slices 8 32 xs := by
    suffices h : (slices 8 32 xs).map (List.map input ∘ BlockedLoop.ordered ∘ lanes) =
        (slices 8 32 xs).map id by rwa [List.map_id] at h
    apply List.map_congr_left
    intro x hx
    exact laneOrder (full enough hx)
  rw [BlockedLoop.rows, List.flatMap_def, group, List.map_map, List.map_flatten,
      List.map_map, merge, concat, List.take_of_length_le (by omega)]

theorem order (rs : List Row) : inputs (tail rs) (groups rs) = rs := by
  have enough := Nat.div_mul_le_self rs.length 256
  let chunks := slices 256 (rs.length / 256) rs
  have merge : chunks.map (List.map input ∘ BlockedLoop.rows ∘ group) = chunks := by
    suffices h : chunks.map (List.map input ∘ BlockedLoop.rows ∘ group) = chunks.map id by
      rwa [List.map_id] at h
    apply List.map_congr_left
    intro x hx
    exact (groupOrder (full enough hx)).2
  have inverse : input ∘ raw = id := rfl
  rw [inputs, groups, List.map_append, List.map_map, List.map_flatten, List.map_map,
      merge, tail, List.map_map, inverse, List.map_id]
  unfold chunks
  rw [concat, List.take_append_drop]

theorem geometry (rs : List Row) :
    (groups rs).length = rs.length / 256 ∧
    (∀ g ∈ groups rs, g.length = 32) ∧ (tail rs).length = rs.length % 256 := by
  have enough := Nat.div_mul_le_self rs.length 256
  have count := congrArg List.length (widths enough)
  simp only [List.length_map, List.length_replicate] at count
  refine ⟨by simpa [groups] using count, ?_, ?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact (groupOrder (full enough hx)).1
  · rw [tail, List.length_map, List.length_drop]
    omega

def shape (rs : List Row) : Lengths :=
  let n := BitVec.ofNat 64 rs.length
  ⟨n,n,n,n,n,n,n,n⟩

def call (s : Totals) (rs : List Row) : Outcome Totals :=
  pack (execute (shape rs) s (tail rs) (groups rs))

theorem checked (s : Totals) (rs : List Row) (bound : rs.length ≤ 65535) :
    let n := shape rs
    let machine := batchMachine (referenceEntry n s) (referenceIteration checkedStep n) rs
    let out := call s rs
    machine.returns .entry out ∧ (∀ other, machine.returns .entry other → out = other) ∧
      Exact step s rs out := by
  have size : rs.length = (shape rs).kind.toNat := by
    change rs.length = (BitVec.ofNat 64 rs.length).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have valid : (shape rs).valid := ⟨by rw [← size]; exact bound,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have post := BlockedSource.batch (shape rs) s (tail rs) (groups rs)
    (fun _ => by rw [order, size])
  dsimp only at post
  rw [order] at post
  exact ⟨post.1, post.2.1, (post.2.2.shape.resolve_left (fun bad => bad.1 valid)).2⟩

/-- The twelve words in the order used by the successful caller. -/
def publish (t : Totals) : List Word :=
  [t.sl,t.sh,t.cl,t.ch,t.wl,t.wh,t.ql,t.qh,t.m,t.p,t.pl,t.ph]

abbrev Mismatch := Word × BitVec 8 × Word

structure Report where
  outcome : Outcome Totals
  calls : Nat
  assertion : Option Mismatch
  published : Option (List Word)

def good (o : Outcome Totals) (n : Nat) : Prop :=
  o.accepted = BitVec.ofNat 64 n ∧ BitVec.ofNat 8 o.code = 0

instance (o : Outcome Totals) (n : Nat) : Decidable (good o n) := by
  unfold good
  infer_instance

def advance (o : Outcome Totals) (r : Report) : Report :=
  ⟨⟨r.outcome.totals, o.accepted + r.outcome.accepted, r.outcome.code⟩,
    r.calls+1, r.assertion, r.published⟩

def stop (o : Outcome Totals) (n : Nat) : Report :=
  ⟨o,1,some (o.accepted, BitVec.ofNat 8 o.code, BitVec.ofNat 64 n),none⟩

def drive (s : Totals) : List (List Row) → Report
  | [] => ⟨⟨s,0,0⟩,0,none,some (publish s)⟩
  | rs :: rest =>
    let o := call s rs
    if good o rs.length then advance o (drive o.totals rest)
    else stop o rs.length

variable {s : Totals} {rs : List Row} {o : Outcome Totals}

theorem pair (ok : Exact step s rs o) : good o rs.length ↔ o.code = 0 := by
  obtain ⟨status, _, complete⟩ := ok.bounds
  constructor
  · intro h
    have c := congrArg BitVec.toNat h.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at c
    exact c
  · intro c
    rw [good, c, ← complete.mp c, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨rfl,rfl⟩

private theorem concatAccepted {t u : Totals} {xs ys : List Row}
    (a : Accepted step s xs t) (b : Accepted step t ys u) :
    Accepted step s (xs ++ ys) u := by
  induction b with
  | nil => simpa using a
  | snoc _ update ih =>
    rw [← List.append_assoc]
    exact .snoc ih update

theorem refused (ok : Exact step s rs o) (bad : o.code ≠ 0) (more : List Row) :
    Exact step s (rs ++ more) o := by
  obtain ⟨done,rest,rfl,used,history,halt⟩ := ok
  cases rest with
  | nil => exact (bad halt).elim
  | cons x xs =>
    exact ⟨done,x :: (xs ++ more),by rw [List.append_assoc]; rfl,used,history,halt⟩

theorem committed {more : List Row} {r : Report} (ok : Exact step s rs o) (pass : o.code = 0)
    (suffix : Exact step o.totals more r.outcome) (fits : (rs ++ more).length < 2^64) :
    Exact step s (rs ++ more) (advance o r).outcome ∧
    (advance o r).outcome.accepted.toNat = rs.length + r.outcome.accepted.toNat := by
  have count := ok.bounds.2.2.mp pass
  have done : Accepted step s rs o.totals := by
    obtain ⟨done,rest,rfl,_,history,halt⟩ := ok
    cases rest with
    | nil => simpa using history
    | cons => exact (halt.1 pass).elim
  have index : (advance o r).outcome.accepted.toNat =
      rs.length + r.outcome.accepted.toNat := by
    have bound := suffix.bounds.2.1
    rw [List.length_append] at fits
    change (o.accepted + r.outcome.accepted).toNat = _
    rw [BitVec.toNat_add, count, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ys,rest,parts,used,history,halt⟩ := suffix
  refine ⟨⟨rs ++ ys,rest,by rw [parts, List.append_assoc],?_,concatAccepted done history,?_⟩,index⟩
  · rw [List.length_append, used, index]
  · cases rest <;> exact halt

/-- Failure ends the trace in the first refusing slice. The failing
count is local to that slice. Publication occurs only after all tests. -/
structure Correct (s : Totals) (parts : List (List Row)) (r : Report) : Prop where
  exactPrefix : Exact step s parts.flatten r.outcome
  success : r.outcome.code = 0 →
    r.calls = parts.length ∧ r.assertion = none ∧ r.published = some (publish r.outcome.totals)
  failure : r.outcome.code ≠ 0 → ∃ before block after used,
    parts = before ++ block :: after ∧ r.calls = before.length + 1 ∧
    r.outcome.accepted.toNat = before.flatten.length + used ∧ used < block.length ∧
    r.assertion = some (BitVec.ofNat 64 used, BitVec.ofNat 8 r.outcome.code,
                        BitVec.ofNat 64 block.length) ∧ r.published = none

theorem chain (opening : Totals) (parts : List (List Row))
    (small : ∀ xs ∈ parts, xs.length ≤ 65535) (size : parts.flatten.length < 2^64) :
    Correct opening parts (drive opening parts) := by
  induction parts generalizing opening with
  | nil =>
    exact ⟨⟨[],[],rfl,rfl,.nil opening,rfl⟩, fun _ => ⟨rfl,rfl,rfl⟩,fun h => (h rfl).elim⟩
  | cons xs rest ih =>
    have localOK := (checked opening xs (small xs (by simp))).2.2
    rw [List.flatten_cons] at size
    rw [drive]
    split
    · rename_i valid
      have pass := (pair localOK).mp valid
      have later := ih (call opening xs).totals
        (fun ys mem => small ys (List.mem_cons_of_mem _ mem))
        (by rw [List.length_append] at size; omega)
      obtain ⟨joined,next⟩ := committed localOK pass later.exactPrefix size
      refine ⟨by rw [List.flatten_cons]; exact joined, ?_, ?_⟩
      · intro done
        obtain ⟨count,none,words⟩ := later.success done
        exact ⟨congrArg Nat.succ count,none,words⟩
      · intro fail
        obtain ⟨before,block,after,used,splitAt,count,offset,bound,miss,none⟩ := later.failure fail
        refine ⟨xs :: before,block,after,used,by rw [splitAt]; rfl,?_,?_,bound,miss,none⟩
        · exact congrArg Nat.succ count
        · rw [next,offset,List.flatten_cons,List.length_append,Nat.add_assoc]
    · rename_i invalid
      have bad := mt (pair localOK).mpr invalid
      have lt : (call opening xs).accepted.toNat < xs.length := by
        have := localOK.bounds
        omega
      refine ⟨by rw [List.flatten_cons]; exact refused localOK bad _, fun h => (bad h).elim, ?_⟩
      intro _
      refine ⟨[],xs,rest,(call opening xs).accepted.toNat,rfl,rfl,?_,lt,?_,rfl⟩
      · exact (Nat.zero_add _).symm
      · simp only [stop, BitVec.ofNat_toNat, BitVec.setWidth_eq]


def partition (rs : List Row) := slices 65535 15 rs ++ [rs.drop (15*65535)]

theorem layout (size : rs.length = 1000000) :
    (partition rs).flatten = rs ∧
    (partition rs).map List.length = List.replicate 15 65535 ++ [16975] ∧
    (partition rs).length = 16 := by
  have span : 15*65535 ≤ rs.length := by omega
  have sizes : (partition rs).map List.length = List.replicate 15 65535 ++ [16975] := by
    rw [partition, List.map_append, widths span, List.map_cons, List.map_nil,
        List.length_drop, size]
  refine ⟨?_,sizes,?_⟩
  · rw [partition, List.flatten_append, concat, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.take_append_drop]
  · rw [← List.length_map (f := List.length), sizes]
    rfl

theorem schedule (size : rs.length = 1000000) :
    (partition rs).map (fun xs => ((groups xs).length, (tail xs).length)) =
      List.replicate 15 (255,255) ++ [(66,79)] := by
  have eq : (fun xs => ((groups xs).length, (tail xs).length)) =
      (fun n => (n / 256, n % 256)) ∘ (List.length (α := Row)) := by
    funext xs
    rw [(geometry xs).1,(geometry xs).2.2]
    rfl
  rw [eq, ← List.map_map, (layout size).2.1]
  rfl

theorem run (s : Totals) (size : rs.length = 1000000) :
    Correct s (partition rs) (drive s (partition rs)) := by
  have ⟨flat,sizes,_⟩ := layout size
  refine chain _ _ ?_ (by rw [flat,size]; decide)
  intro block mem
  have h : block.length ∈ (partition rs).map List.length := List.mem_map_of_mem mem
  rw [sizes, List.mem_append, List.mem_replicate, List.mem_singleton] at h
  omega

/-- Determine the length of the refusing slice and the number of rows
in every preceding full slice using only the measured partition. -/
theorem position {before after : List (List Row)} {block : List Row}
    (size : rs.length = 1000000) (splitAt : partition rs = before ++ block :: after) :
    before.length ≤ 15 ∧ before.flatten.length = before.length * 65535 ∧
    block.length = (if before.length = 15 then 16975 else 65535) := by
  obtain ⟨_,sizes,len⟩ := layout size
  rw [splitAt, List.length_append, List.length_cons] at len
  have le : before.length ≤ 15 := by omega
  rw [splitAt, List.map_append, List.map_cons] at sizes
  have width : (before.map List.length).length = before.length := List.length_map List.length
  have rep : (List.replicate 15 65535).length = 15 := List.length_replicate
  have prefixSizes := congrArg (List.take before.length) sizes
  have head : (before.map List.length ++ block.length :: after.map List.length).take
      before.length = before.map List.length := by
    rw [← width, List.take_left]
  rw [head, List.take_append_of_le_length (by omega), List.take_replicate,
      Nat.min_eq_left le] at prefixSizes
  refine ⟨le,by rw [List.length_flatten, prefixSizes, List.sum_replicate_nat],?_⟩
  have atBlock := congrArg (fun xs => xs[before.length]?) sizes
  dsimp only at atBlock
  rw [List.getElem?_append_right (Nat.le_of_eq width), width, Nat.sub_self,
      List.getElem?_cons_zero] at atBlock
  split
  · rename_i last
    rw [List.getElem?_append_right (by omega), rep, last, Nat.sub_self,
        List.getElem?_cons_zero] at atBlock
    exact Option.some.inj atBlock
  · rename_i earlier
    rw [List.getElem?_append_left (by omega), List.getElem?_replicate,
        if_pos (by omega)] at atBlock
    exact Option.some.inj atBlock

structure Million (s : Totals) (rs : List Row) (r : Report) : Prop where
  exactCore : Exact checkedStep s rs r.outcome
  bounds : r.outcome.code ≤ 6 ∧ r.outcome.accepted.toNat ≤ 1000000
  complete : r.outcome.code = 0 ↔ r.outcome.accepted.toNat = 1000000
  success : r.outcome.code = 0 →
    r.calls = 16 ∧ r.assertion = none ∧ r.published = some (publish r.outcome.totals)
  failure : r.outcome.code ≠ 0 →
    let j := r.outcome.accepted.toNat
    j < 1000000 ∧ r.calls = j / 65535 + 1 ∧ r.calls ≤ 16 ∧
    r.assertion = some (BitVec.ofNat 64 (j % 65535), BitVec.ofNat 8 r.outcome.code,
                         BitVec.ofNat 64 (if j / 65535 = 15 then 16975 else 65535)) ∧
    r.published = none ∧
    ∃ row, rs[j]? = some row ∧ Failure r.outcome.totals row r.outcome.code
  valid : ∀ row ∈ rs.take r.outcome.accepted.toNat, row.valid
  sums : Sums s r.outcome.totals
    (fun weight => ((rs.take r.outcome.accepted.toNat).map weight).sum)
  conserves : wide r.outcome.totals.ch r.outcome.totals.cl +
    wide r.outcome.totals.wh r.outcome.totals.wl + wide s.sh s.sl =
    wide s.ch s.cl + wide s.wh s.wl + wide r.outcome.totals.sh r.outcome.totals.sl

/-- From any twelve opening words on arbitrary typed rows. No assumption
of validated rows, headroom, successful completion or chosen error. -/
theorem million (s : Totals) (size : rs.length = 1000000) :
    Million s rs (drive s (partition rs)) := by
  obtain ⟨flat,_,calls⟩ := layout size
  obtain ⟨prefixOK,success,failure⟩ := run s size
  rw [flat] at prefixOK
  rw [calls] at success
  have bound := prefixOK.bounds
  rw [size] at bound
  refine ⟨by rw [BlockedSource.checkedStepEq]; exact prefixOK, ⟨bound.1,bound.2.1⟩,bound.2.2,
          success,?_,prefixOK.validRows,prefixOK.totals,prefixOK.conserves⟩
  intro bad
  obtain ⟨before,block,after,used,splitAt,count,offset,less,miss,none⟩ := failure bad
  obtain ⟨le,front,width⟩ := position size splitAt
  rw [front] at offset
  rw [width] at less miss
  have localBound : used < 65535 := by split at less <;> omega
  have index : (drive s (partition rs)).outcome.accepted.toNat / 65535 = before.length := by omega
  have localCount : (drive s (partition rs)).outcome.accepted.toNat % 65535 = used := by omega
  refine ⟨by omega,by omega,by omega,?_,none,prefixOK.failure bad⟩
  rw [index,localCount]
  exact miss

#print axioms concat
#print axioms widths
#print axioms laneOrder
#print axioms groupOrder
#print axioms order
#print axioms geometry
#print axioms checked
#print axioms pair
#print axioms refused
#print axioms committed
#print axioms chain
#print axioms layout
#print axioms schedule
#print axioms run
#print axioms position
#print axioms million
end NiuePay.BlockedChain
