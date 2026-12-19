import RetailColumns

/-! Relate each of the sixteen reached pairs of ledger snapshots to the
checked source run on the corresponding prefix. The 17 sums are external
input facts, computed from the same immutable columns by vector_schedule.
They include no assumptions about the source or machine ledger states. -/
namespace NiuePay.RetailPrefixes
open Batch (Totals Row Exact wide)
open BlockedChain (drive call partition)
open BlockedColumns (readCall readCallExact)
open RetailColumns (packed readLedger start Joined)
open RetailResult (opening aggregate result)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def records : List BlockedTotals.Totals :=
  [⟨0, 0, 0, 0, 0, 0, 0⟩,
   ⟨13026, 5540300, 5256791, 283509, 52509, 105120, 701360⟩,
   ⟨26238, 11106200, 10537501, 568699, 104832, 209451, 1398220⟩,
   ⟨39376, 16561600, 15714400, 847200, 157229, 314105, 2096700⟩,
   ⟨52567, 22085000, 20970903, 1114097, 209573, 418793, 2795190⟩,
   ⟨65692, 27577700, 26199433, 1378267, 261983, 523462, 3496340⟩,
   ⟨78629, 33025100, 31383402, 1641698, 314581, 628413, 4196320⟩,
   ⟨91869, 38553800, 36632415, 1921385, 366876, 733268, 4900490⟩,
   ⟨104979, 43977500, 41799020, 2178480, 419301, 838325, 5603660⟩,
   ⟨117884, 49375300, 46922429, 2452871, 471931, 943442, 6305790⟩,
   ⟨130969, 54856800, 52148816, 2707984, 524381, 1048439, 7005870⟩,
   ⟨144143, 60473900, 57473573, 3000327, 576742, 1153183, 7705220⟩,
   ⟨157262, 65979700, 62713075, 3266625, 629158, 1258080, 8405820⟩,
   ⟨170163, 71354100, 67811588, 3542512, 681792, 1363203, 9108170⟩,
   ⟨183170, 76813200, 73004631, 3808569, 734320, 1468083, 9806620⟩,
   ⟨196325, 82354400, 78276980, 4077420, 786700, 1572814, 10507720⟩,
   ⟨199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050⟩]

def sumsAt (k : Nat) := records.getD k ⟨0,0,0,0,0,0,0⟩
def ledgerAt (k : Nat) : Totals := (BlockedSource.pack ⟨sumsAt k,0,0⟩).totals
def Sums (rs : List Row) := ∀ k, k ≤ 16 → aggregate (rs.take (k*65535)) = sumsAt k

theorem endpoints : records.length = 17 ∧ ledgerAt 0 = opening ∧
    sumsAt 16 = RetailResult.expected := ⟨rfl,rfl,rfl⟩

def image (i : Nat) :=
  (readLedger (SegmentRetail.point (fun _ => none) i).mem).map packed

theorem snapshots : ∀ k : Fin 16,
    image (start k) = some (packed (ledgerAt k)) ∧
    image (start k + 1) = some (packed (ledgerAt (k.val+1))) := by decide

private theorem injective {x y : Totals} (h : packed x = packed y) : x = y := by
  cases x
  cases y
  simp only [packed,List.cons.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := h
  rfl

private theorem decode {i : Nat} {t : Totals} (h : image i = some (packed t))
    (fixed : SegmentRetail.Bytes) :
    readLedger (SegmentRetail.point fixed i).mem = some t := by
  have eq : (readLedger (SegmentRetail.point fixed i).mem).map packed = some (packed t) := h
  obtain ⟨u,hu,same⟩ := Option.map_eq_some_iff.mp eq
  rw [hu,injective same]

variable {rs : List Row} {before after : List (List Row)} {block : List Row}

/-- Splitting a successful ordered run preserves the exact opening ledger
of the suffix. No earlier stop can occur on either side of the split. -/
theorem split {s : Totals} (ok : (drive s (before ++ after)).assertion = none) :
    (drive s before).assertion = none ∧
    (drive (drive s before).outcome.totals after).assertion = none ∧
    (drive s (before ++ after)).outcome.totals =
      (drive (drive s before).outcome.totals after).outcome.totals := by
  induction before generalizing s with
  | nil => exact ⟨rfl,ok,rfl⟩
  | cons xs more ih =>
    rw [List.cons_append,drive] at ok ⊢
    split at ok
    · rename_i good
      simp only [drive,if_pos good]
      exact ih ok
    · cases ok

private theorem rows (size : rs.length = 1000000) (parts : partition rs = before ++ after) :
    before.length ≤ 16 ∧
    before.flatten = rs.take (before.length*65535) := by
  obtain ⟨flat,_,len⟩ := BlockedChain.layout size
  rw [parts,List.length_append] at len
  refine ⟨by omega,?_⟩
  cases after with
  | nil =>
    rw [parts,List.append_nil] at flat
    rw [List.length_nil] at len
    rw [List.take_of_length_le (by omega),flat]
  | cons x xs =>
    have n := (BlockedChain.position size parts).2.1
    rw [parts,List.flatten_append] at flat
    rw [← flat,← n,List.take_left]

def prefixLedger (xs : List (List Row)) := (drive opening xs).outcome.totals

theorem exactPrefix (size : rs.length = 1000000) (sums : Sums rs)
    (ok : (result rs).assertion = none) (parts : partition rs = before ++ after) :
    (drive opening before).outcome.code = 0 ∧
    (drive opening before).outcome.accepted.toNat = before.flatten.length ∧
    prefixLedger before = ledgerAt before.length := by
  unfold result at ok
  rw [parts] at ok
  have passed := (split ok).1
  obtain ⟨count,front⟩ := rows size parts
  have size' : before.flatten.length < 2^64 := by rw [front,List.length_take,size]; omega
  have short (xs : List Row) (member : xs ∈ before) : xs.length ≤ 65535 := by
    have all := (BlockedChain.layout size).2.1
    have mem : xs ∈ partition rs := by rw [parts]; exact List.mem_append_left _ member
    have seen : xs.length ∈ (partition rs).map List.length := List.mem_map_of_mem mem
    rw [all,List.mem_append,List.mem_replicate,List.mem_singleton] at seen
    omega
  have correct := BlockedChain.chain opening before short size'
  have code : (drive opening before).outcome.code = 0 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,_,_,_,_,_,_,failure,_⟩ := correct.failure bad
    rw [passed] at failure
    cases failure
  have complete := correct.exactPrefix.bounds.2.2.mp code
  have equals := correct.exactPrefix.totals
  rw [complete,List.take_length,front] at equals
  have totals : BlockedSource.unpack (drive opening before).outcome.totals = sumsAt before.length := by
    rw [← sums _ count,BlockedSource.unpack,aggregate,equals.maintenanceReceipts,equals.scheduled,
        equals.collected,equals.waived,equals.paymentReceipts,equals.qualifying,equals.paymentCollected]
    simp [opening,wide]
  refine ⟨code,complete,?_⟩
  rw [prefixLedger,← BlockedSource.restore (drive opening before).outcome,
      BlockedSource.observe,totals]
  rfl

def out (xs : List (List Row)) (ys : List Row) := call (prefixLedger xs) ys

theorem committed (size : rs.length = 1000000) (ok : (result rs).assertion = none)
    (parts : partition rs = before ++ block :: after) :
    Exact BlockedSource.checkedStep (prefixLedger before) block (out before block) ∧
    (out before block).code = 0 ∧
    (out before block).accepted = BitVec.ofNat 64 block.length ∧
    (out before block).totals = prefixLedger (before ++ [block]) := by
  unfold result at ok
  rw [parts] at ok
  have pass := (split ok).2.1
  change (drive (prefixLedger before) (block :: after)).assertion = none at pass
  rw [drive] at pass
  split at pass
  · rename_i success
    have bound := (BlockedChain.position size parts).2.2
    have localRun := (BlockedChain.checked (prefixLedger before) block
      (by rw [bound]; split <;> decide)).2.2
    have next : (drive opening (before ++ [block])).assertion = none := by
      have eq : before ++ block :: after = (before ++ [block]) ++ after := by
        rw [List.append_assoc,List.singleton_append]
      rw [eq] at ok
      exact (split ok).1
    refine ⟨by rw [BlockedSource.checkedStepEq]; exact localRun,
      (BlockedChain.pair localRun).mp success,success.1,?_⟩
    change _ = (drive opening (before ++ [block])).outcome.totals
    rw [(split next).2.2]
    change _ = (drive (prefixLedger before) [block]).outcome.totals
    simp only [drive,if_pos success]
    rfl
  · cases pass

variable {S : Type} {m : SegmentReplay.Machine S} {s : S} {fixed : SegmentRetail.Bytes}

/-- For a reached batch the source input ledger, checked step outcome,
memory-backed call, machine return registers and both ledger images agree. -/
structure Agrees (m : SegmentReplay.Machine S) (s : S)
    (xs : List (List Row)) (ys : List Row) : Prop where
  initial : readLedger (RetailColumns.frames m s xs.length).mem = some (prefixLedger xs)
  decoded : readCall (RetailColumns.frames m s xs.length) (prefixLedger xs) =
    some (out xs ys,ys.length)
  source : Exact BlockedSource.checkedStep (prefixLedger xs) ys (out xs ys)
  accepted : (out xs ys).accepted = BitVec.ofNat 64 ys.length
  success : (out xs ys).code = 0
  count : (m.view (RetailColumns.atStep m s (RetailColumns.leave xs.length))).x 0 =
    (out xs ys).accepted
  status : (m.view (RetailColumns.atStep m s (RetailColumns.leave xs.length))).x 1 =
    BitVec.ofNat 64 (out xs ys).code
  final : readLedger (m.view (RetailColumns.atStep m s (RetailColumns.leave xs.length))).mem =
    some (out xs ys).totals
  continued : (out xs ys).totals = prefixLedger (xs ++ [ys])

theorem batch (size : rs.length = 1000000) (sums : Sums rs) (joined : Joined m s fixed rs)
    (parts : partition rs = before ++ block :: after) : Agrees m s before block := by
  obtain ⟨short,_,len⟩ := BlockedChain.position size parts
  have k : before.length < 16 := by omega
  have visit := joined.visits _ k
  have ok := joined.source.assertion
  have next : partition rs = (before ++ [block]) ++ after := by
    rw [parts,List.append_assoc,List.singleton_append]
  have pre := (exactPrefix size sums ok parts).2.2
  have post := (exactPrefix size sums ok next).2.2
  rw [List.length_append,List.length_singleton] at post
  obtain ⟨core,pass,accepted,totals⟩ := committed size ok parts
  obtain ⟨first,last⟩ := snapshots ⟨before.length,k⟩
  refine ⟨?_,readCallExact (joined.reads _ _ _ parts) _,core,accepted,pass,?_,?_,?_,totals⟩
  · rw [RetailColumns.frames,visit.before,pre]
    exact decode first fixed
  · rw [visit.count,accepted,len]
    rfl
  · rw [visit.code,pass]; rfl
  · rw [visit.after,totals,post]
    exact decode last fixed

theorem every (size : rs.length = 1000000) (sums : Sums rs) (joined : Joined m s fixed rs)
    (k : Nat) (hk : k < 16) :
    ∃ xs ys rest, partition rs = xs ++ ys :: rest ∧ xs.length = k ∧ Agrees m s xs ys := by
  have len := (BlockedChain.layout size).2.2
  have eq := (List.take_append_drop k (partition rs)).symm
  have more : 0 < ((partition rs).drop k).length := by rw [List.length_drop,len]; omega
  generalize (partition rs).drop k = rest at eq more
  cases rest with
  | nil => cases more
  | cons ys tail =>
    exact ⟨_,ys,tail,eq,by rw [List.length_take,len];omega,batch size sums joined eq⟩

/-- All seventeen input sums suffice. No separate final result, initial
stack ledger or intermediate source or machine outcome is assumed. -/
theorem retail (img : RetailColumns.Input (m.view s).mem rs)
    (good : ∀ r ∈ rs, r.valid) (sums : Sums rs)
    (allowed : m.allowed s) (entry : m.view s = SegmentRetail.point fixed 0)
    (evidence : SegmentRetail.Evidence m fixed) :
    Joined m s fixed rs ∧
    (∀ k, k < 16 → ∃ xs ys rest,
      partition rs = xs ++ ys :: rest ∧ xs.length = k ∧ Agrees m s xs ys) ∧
    (m.view s).pc = 0x100177628 ∧
    ∃ t, SegmentReplay.run m 20069979 s = some t ∧ m.allowed t ∧
      m.view t = SegmentRetail.point fixed 33 ∧ (m.view t).pc = 0x340000000 ∧
      (m.view t).sp = 0x30ffff5b0 ∧
      (∀ a, SegmentRetail.onResult a → (m.view t).mem a = some (RetailResult.byteAt
        (BlockedChain.publish (result rs).outcome.totals) (a.toNat-0x330000fa0))) ∧
      ∀ a, ¬SegmentRetail.onStack a → ¬SegmentRetail.onResult a →
        (m.view t).mem a = (m.view s).mem a := by
  have total := sums 16 (by decide)
  rw [List.take_of_length_le (by rw [img.size]; decide),endpoints.2.2] at total
  obtain ⟨joined,execution⟩ := RetailColumns.retail img good total allowed entry evidence
  exact ⟨joined,every img.size sums joined,execution⟩

#print axioms endpoints
#print axioms snapshots
#print axioms split
#print axioms exactPrefix
#print axioms committed
#print axioms batch
#print axioms every
#print axioms retail
end NiuePay.RetailPrefixes
