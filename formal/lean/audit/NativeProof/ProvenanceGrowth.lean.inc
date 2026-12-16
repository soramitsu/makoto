import PayloadCall
import ProvenanceOwners

/-!
The selected bucket changes allocation exactly when the reached growth
request succeeds. Recover its new owner, exact extent and displaced
owner from the same append receipt used for the byte write. A miss on
removal, an in-place update, a refusal and a failed request keep the
old allocation. No assumption on the result of an arena replay is used.
-/
namespace NativeProof.ProvenanceGrowth
open ByteReserve (Block)
open HistoryTable (TableState TableRun keyOK)
open TableReplay (Input Report capture)
open TableArena (Blocks install)
open TableABI (Stored Supplied)
open TableHistory (answer)
open PayloadCall (State Valid)
open ProvenanceOwners (Owner buffer buckets)
open SearchRead (bucket find)
open GrowHeap (Heap)

def grants (n : Nat) (r : Report) : List Owner :=
  if r.error then [] else r.requests.map (Owner.bucket n)

def retired (bs : Blocks) (x : Input) (r : Report) : List Owner :=
  if r.error || r.requests.isEmpty then [] else buffer (bs (bucket x.key))

private def Effect (n : Nat) (b last : Block) (failed : Bool) (requests : List Nat) : Prop :=
  if failed || requests.isEmpty then buffer last = buffer b
  else ∃ size, 0 < size ∧ size ≤ ByteReserve.limit ∧ requests = [size] ∧
    buffer last = [.bucket n size]

private theorem same_buffer {b last : Block} (ptr : last.ptr = b.ptr)
    (size : last.bytes.length = b.bytes.length) : buffer last = buffer b := by
  simp only [buffer, GrowHeap.live, ptr, size]

private theorem growth {len cap n : Nat} {b last : Block} {a : Option Nat}
    (room : len ≤ cap) (budget : cap ≤ WideReserve.slots 48)
    (extent : b.bytes.length = cap * 48) (issued : ∀ p, a = some p → p = n)
    (ptr : last.ptr = (GrowC.requested len cap 1 b.ptr a).ptr)
    (size : last.bytes.length = (GrowC.requested len cap 1 b.ptr a).cap * 48) :
    let recpt := GrowC.requested len cap 1 b.ptr a
    Effect n b last (!recpt.ok) recpt.space.calls := by
  have fit : cap < 2^64 := Nat.lt_of_le_of_lt budget (by decide)
  have le : BitVec.ofNat 64 len ≤ BitVec.ofNat 64 cap := by
    simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room fit)] using room
  dsimp only
  simp only [GrowC.requested, GrowC.receipt _ _ _ 48 _ _ le (by decide)] at ptr size ⊢
  cases step : WideReserve.nativePlan (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap)
      (BitVec.ofNat 64 1) 48 with
  | fits | refuse =>
    simp only [step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at ptr size
    exact same_buffer ptr (size.trans extent.symm)
  | request next =>
    obtain ⟨_, _, larger, limit⟩ := WideReserve.requestBytes le (by decide) step
    change next * 48 ≤ ByteReserve.limit at limit
    have pos : 0 < next * 48 := Nat.lt_of_le_of_lt (Nat.zero_le _) larger
    cases a with
    | none =>
      simp only [step, GrowC.purchase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at ptr size
      exact same_buffer ptr (size.trans extent.symm)
    | some q =>
      cases issued q rfl
      simp only [step, GrowC.purchase] at ptr size
      have used : last.bytes.length = next * 48 := size
      have stored : buffer last = [.bucket n (next * 48)] := by
        simp [buffer, GrowHeap.live, ptr, used, Nat.ne_of_gt pos]
      have calls : (GrowC.purchase (BitVec.ofNat 64 cap).toNat next 48 b.ptr (some n)).space.calls =
          [next * 48] := by
        unfold GrowC.purchase
        cases (if (BitVec.ofNat 64 cap).toNat = 0 then none else b.ptr) <;> rfl
      change Effect n b last false
        (GrowC.purchase (BitVec.ofNat 64 cap).toNat next 48 b.ptr (some n)).space.calls
      rw [calls]
      exact ⟨_, pos, limit, rfl, stored⟩

variable {bank h after : Heap} {t : TableState} {x : Input} {d : TableHeap.Data} {n : Nat}
  {r : TableRun} {b last : Block}

private theorem selected (sound : HistoryTable.Sound t) (valid : keyOK x.key)
    (before : BucketHeap.Holds (BucketLayout.pair (Stored bank)) h b
      (t.buckets (bucket x.key)) (t.capacity (bucket x.key)))
    (data : Supplied bank x d)
    (fresh : ∀ q, answer n x = some q → h q = none)
    (wrote : TableHeap.write h b (t.buckets (bucket x.key)) (t.capacity (bucket x.key))
      x.key x.value d (answer n x) = some (after, last))
    (invoked : TableC.invoke t x.key x.value (answer n x).isNone = some r) :
    Effect n b last (capture r).error (capture r).requests := by
  have slot := (bucket x.key).isLt
  have search := SearchC.located _ x.key (HistoryTable.searchable sound valid).depth (sound.keys _) valid
  rw [TableC.invoke, DispatchC.control] at invoked
  simp only [TableC.resolve, SearchC.hashed x.key valid, Option.bind_eq_bind, Option.bind_some,
    Nat.mod_eq_of_lt slot, DispatchC.afterHash, if_pos slot, dif_pos slot, Fin.eta, search] at invoked
  simp only [TableHeap.write, search, Option.bind_eq_bind, Option.bind_some] at wrote
  cases pos : find (t.buckets (bucket x.key)) x.key with
  | some i =>
    obtain ⟨hit, _⟩ := SearchRead.found _ _ _ pos
    cases v : x.value with
    | none =>
      obtain ⟨actual, mid, next, _, done, view, ptr, _⟩ := EraseBytes.erase before i hit
      simp only [pos, v, TableC.resolve, dif_pos slot, Fin.eta, actual, Option.bind_eq_bind,
        Option.bind_some, Option.some.injEq] at invoked
      simp only [pos, v, done, Option.bind_some, Option.pure_def, Option.some.injEq] at wrote
      subst r
      cases wrote
      exact same_buffer ptr (view.extent.trans before.extent.symm)
    | some value =>
      rw [Supplied, v] at data
      obtain ⟨actual, mid, next, _, done, view, _, _, ptr, _⟩ :=
        ReplaceBytes.replace _ _ _ _ _ _ _ _ data.2 (TableABI.decodes data.2).2 before hit
      simp only [pos, v, TableC.resolve, dif_pos slot, Fin.eta, actual, Option.bind_eq_bind,
        Option.bind_some, Option.some.injEq] at invoked
      simp only [pos, v, done, Option.bind_some, Option.pure_def, Option.some.injEq] at wrote
      subst r
      cases wrote
      exact same_buffer ptr (view.extent.trans before.extent.symm)
  | none =>
    cases v : x.value with
    | none =>
      simp only [pos, v, TableC.resolve, Option.some.injEq] at invoked
      simp only [pos, v, Option.pure_def, Option.some.injEq] at wrote
      subst r
      cases wrote
      rfl
    | some value =>
      rw [Supplied, v] at data
      have kw := (TableABI.decodes data.1).2
      have vw := (TableABI.decodes data.2).2
      have fit : BucketLayout.pair (Stored bank) (x.key, value) (d.key ++ d.value) :=
        ⟨d.key, d.value, rfl, kw, vw, data⟩
      obtain ⟨actual, mid, next, done, view, ptr, _⟩ :=
        BucketHeap.append _ _ _ _ _ _ _ fit (by simp [kw, vw]) before _ fresh
      have name : ∀ p, answer n x = some p → p = n := by
        intro p eq
        unfold answer at eq
        split at eq
        · contradiction
        · exact (Option.some.inj eq).symm
      have changed := growth (sound.room (bucket x.key)) (sound.budget _) before.extent name ptr view.extent
      simp only [pos, v, done, Option.some.injEq] at wrote
      cases wrote
      cases ok : (GrowC.requested (t.buckets (bucket x.key)).length
          (t.capacity (bucket x.key)) 1 b.ptr (answer n x)).ok <;>
        simp only [pos, v, TableC.resolve, dif_pos slot, Fin.eta, AppendC.run, actual,
          BucketHeap.finished, Option.pure_def, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          ok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at invoked <;>
        subst r <;> simpa only [capture, List.append_nil, ok, Bool.not_true, Bool.not_false] using changed

variable {s next : State} {later : List PayloadC.Raw} {l : PayloadFlow.Log}
  {old : Option GetAllocation.Bytes}

private theorem reached (before : Valid bank n s t (PayloadInput.args x d ++ later))
    (valid : keyOK x.key) (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (done : PayloadCall.call s x d n = some (next, l, old))
    (invoked : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r) :
    ∃ last, next.blocks = install s.blocks (bucket x.key) last ∧
      Effect n (s.blocks (bucket x.key)) last (capture r).error (capture r).requests := by
  have issued : ∀ q, answer n x = some q → s.buckets q = none := by
    intro q eq
    unfold answer at eq
    split at eq
    · contradiction
    · cases Option.some.inj eq
      exact before.bound _ (Nat.le_refl _)
  have denied : (answer n x).isNone = decide (x.failAt = 1) := by
    by_cases eq : x.failAt = 1 <;> simp [answer, eq]
  rw [← denied] at invoked
  simp only [PayloadCall.call, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at done
  obtain ⟨⟨h', bs', _⟩, ran, _, _, ⟨_, _⟩, _, eq⟩ := done
  cases eq
  simp only [PayloadStep.execute, PayloadStep.read before.owns key data, Option.bind_eq_bind,
    Option.bind_some, PayloadRead.same before.covers before.owns _ _ _ _ valid,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, ⟨_, _⟩, step, result⟩ := ran
  cases result
  simp only [TableHeap.step, SearchC.hashed _ valid, Option.bind_eq_bind, Option.bind_some,
    dif_pos (bucket x.key).isLt, Fin.eta, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at step
  obtain ⟨⟨_, last⟩, wrote, eq⟩ := step
  cases eq
  exact ⟨last, rfl, selected before.sound valid (before.covers.stored _) data issued wrote invoked⟩

-- Isolate the selected allocation from the same list of untouched
-- allocations before and after the write.
private theorem split_bucket (bs : Blocks) (i : Fin 4) (last : Block) :
    ∃ rest, (buckets bs).Perm (buffer (bs i) ++ rest) ∧
      (buckets (install bs i last)).Perm (buffer last ++ rest) := by
  have mem : ∀ j : Fin 4, j ∈ DropC.indices DropC.program := by decide
  have dup : (DropC.indices DropC.program).Nodup := by decide
  have first := List.perm_cons_erase (mem i)
  refine ⟨_, first.flatMap_right (fun j => buffer (bs j)), ?_⟩
  have tail : ((DropC.indices DropC.program).erase i).map
        (fun j => buffer (install bs i last j)) =
      ((DropC.indices DropC.program).erase i).map (fun j => buffer (bs j)) := by
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ i := fun eq => dup.not_mem_erase (eq ▸ hj)
    rw [install, if_neg ne]
  have now := first.flatMap_right (fun j => buffer (install bs i last j))
  rw [List.flatMap_cons, show install bs i last i = last by simp [install]] at now
  simpa only [buckets, List.flatMap_def, tail] using now

private theorem cases_of_call (before : Valid bank n s t (PayloadInput.args x d ++ later))
    (valid : keyOK x.key) (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (done : PayloadCall.call s x d n = some (next, l, old))
    (invoked : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r) :
    ∃ last, next.blocks = install s.blocks (bucket x.key) last ∧
      ((grants n (capture r) = [] ∧ retired s.blocks x (capture r) = [] ∧
        buffer last = buffer (s.blocks (bucket x.key))) ∨
      (∃ size, 0 < size ∧ size ≤ ByteReserve.limit ∧ grants n (capture r) = [.bucket n size] ∧
        retired s.blocks x (capture r) = buffer (s.blocks (bucket x.key)) ∧
        buffer last = [.bucket n size])) := by
  obtain ⟨last, installed, change⟩ := reached before valid key data done invoked
  refine ⟨last, installed, ?_⟩
  unfold Effect at change
  split at change
  · rename_i skip
    refine .inl ⟨?_, if_pos skip, change⟩
    rcases Bool.or_eq_true_iff.mp skip with failure | empty
    · exact if_pos failure
    · simp [grants, List.isEmpty_iff.mp empty]
  · rename_i grow
    obtain ⟨size, pos, limit, one, updated⟩ := change
    refine .inr ⟨size, pos, limit, ?_, if_neg grow, updated⟩
    have ok : (capture r).error = false := by
      cases err : (capture r).error with
      | false => rfl
      | true => simp [err] at grow
    simp [grants, ok, one]

theorem storage (before : Valid bank n s t (PayloadInput.args x d ++ later))
    (valid : keyOK x.key) (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (done : PayloadCall.call s x d n = some (next, l, old))
    (invoked : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r) :
    ∀ i, buffer (next.blocks i) =
      if i = bucket x.key ∧ grants n (capture r) ≠ [] then grants n (capture r)
      else buffer (s.blocks i) := by
  obtain ⟨last, installed, changed⟩ := cases_of_call before valid key data done invoked
  intro i
  rw [installed, install]
  by_cases hit : i = bucket x.key
  · subst i
    rcases changed with ⟨none, _, same⟩ | ⟨size, _, _, granted, _, updated⟩
    · simp [none, same]
    · simp [granted, updated]
  · simp [hit]

theorem extent (before : Valid bank n s t (PayloadInput.args x d ++ later))
    (valid : keyOK x.key) (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (done : PayloadCall.call s x d n = some (next, l, old))
    (invoked : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r) :
    ∀ a ∈ grants n (capture r), ∃ size, a = .bucket n size ∧ 0 < size ∧ size ≤ ByteReserve.limit := by
  obtain ⟨_, _, changed⟩ := cases_of_call before valid key data done invoked
  intro a mem
  rcases changed with ⟨none, _⟩ | ⟨size, pos, limit, granted, _⟩
  · simp [none] at mem
  · rw [granted, List.mem_singleton] at mem
    exact ⟨size, mem, pos, limit⟩

theorem transition (before : Valid bank n s t (PayloadInput.args x d ++ later))
    (valid : keyOK x.key) (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (done : PayloadCall.call s x d n = some (next, l, old))
    (invoked : TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r) :
    (buckets s.blocks ++ grants n (capture r)).Perm
      (retired s.blocks x (capture r) ++ buckets next.blocks) ∧
    (buckets s.blocks ++ grants n (capture r)).Nodup := by
  obtain ⟨last, installed, changed⟩ := cases_of_call before valid key data done invoked
  obtain ⟨rest, prior, now⟩ := split_bucket s.blocks (bucket x.key) last
  have distinct := ProvenanceOwners.buckets_nodup before.covers
  rw [installed]
  rcases changed with ⟨none, kept, same⟩ | ⟨size, _, _, granted, dropped, updated⟩
  · rw [none, kept, List.append_nil, List.nil_append]
    rw [same] at now
    exact ⟨prior.trans now.symm, distinct⟩
  · rw [granted, dropped]
    rw [updated] at now
    have fresh : Owner.bucket n size ∉ buckets s.blocks := by
      intro hit
      obtain ⟨_, owned, _⟩ := ProvenanceOwners.bucket_mem.mp hit
      have available := TableArena.in_heap before.covers owned
      rw [before.bound _ (Nat.le_refl _)] at available
      contradiction
    refine ⟨(prior.append_right _).trans ?_,
      List.perm_append_comm.nodup (List.nodup_cons.mpr ⟨fresh, distinct⟩)⟩
    rw [List.append_assoc]
    exact (List.perm_append_comm.trans now.symm).append_left _

run_cmd do
  checkNativeProofAxioms ``storage
  checkNativeProofAxioms ``extent
  checkNativeProofAxioms ``transition

end NativeProof.ProvenanceGrowth
