import PlainTrace

/-!
Connect the stored side of each probe and comparison to the preceding
post-call observation. Incoming arguments can add live blocks before
search, but cannot change the allocation behind a retained field.
-/
namespace NativeProof.PlainOrigin
open Arena (State Block Event Good empty run)
open PlainPlan (Use Row rows)
open PlainTrace (Cell Frame Checked Sample Key AtEntry test)
open ArenaFields (Target Matches expected Snapshot)

def source : Use → Option (Nat × Nat)
  | .probe i p | .read (some i) p _ _ => some (i,p)
  | .read none _ _ _ => none

def cell : Sample → Cell
  | .probe _ _ _ _ d | .read d _ _ => d

def raw (d : Cell) : ArenaFields.Sample :=
  (d.addr, d.ptr + 2^64 * (d.len + 2^64 * d.cap))

def linked (r : Row) (ts : List Target) (u : Use) : Bool :=
  match source u with
  | none => true
  | some (i,p) => ts.any fun t => t.bucket == r.buffer && t.offset == i*48 && t.owner == p

theorem coverage :
    rows.length ≤ ([] :: expected).length ∧
    (rows.zip ([] :: expected)).all (fun z => z.1.uses.all (linked z.1 z.2)) = true ∧
    ((rows.map Row.uses).flatten.filterMap source).length = 101 := by decide +kernel

variable {s t : State} {r : Row} {f : Frame} {i p j k : Nat}
  {d : Cell} {u : Use} {a : Sample} {es : List Event}

private theorem previous (active : rows[i+1]? = some r) (used : r.uses[k]? = some u)
    (stored : source u = some (j,p)) :
    ∃ ts, expected[i]? = some ts ∧
      ∃ target ∈ ts, target.bucket = r.buffer ∧ target.offset = j*48 ∧ target.owner = p := by
  obtain ⟨size, all, _⟩ := coverage
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp active
  have prior : i+1 < ([] :: expected).length := Nat.lt_of_lt_of_le h size
  have count : i+1 < (rows.zip ([] :: expected)).length := by simp only [List.length_zip]; omega
  have checked := List.all_eq_true.mp all _ (List.getElem_mem count)
  rw [List.getElem_zip, eq] at checked
  have good := List.all_eq_true.mp checked u (List.mem_of_getElem? used)
  simp only [linked, stored, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at good
  refine ⟨([] :: expected)[i+1], ?_, ?_⟩
  · exact List.getElem?_eq_getElem prior
  · obtain ⟨target, mem, ⟨b,o⟩, name⟩ := good
    exact ⟨target, mem, b, o, name⟩

private theorem keep (ran : run s es = some t)
    {xs : List (Nat × Nat)} (bought : es.map PlainTrace.charge = xs.map some) :
    s.live ⊆ t.live := by
  induction es generalizing s xs with
  | nil => cases Option.some.inj ran; exact fun _ mem => mem
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at bought
      rw [Arena.run, Option.bind_eq_some_iff] at ran
      obtain ⟨m, step, rest⟩ := ran
      have tail := ih rest bought.2
      cases e with
      | free => cases bought.1
      | grant b =>
        simp only [Arena.step] at step
        split at step
        · cases Option.some.inj step
          exact fun _ mem => tail (List.mem_cons_of_mem _ mem)
        · contradiction

private theorem fields {ts : List Target} {vs : List ArenaFields.Sample} {target : Target}
    (ok : Snapshot s ts vs) (active : target ∈ ts) :
    ∃ v ∈ vs, Matches s target v := by
  obtain ⟨n, ht, eq⟩ := List.mem_iff_getElem.mp active
  have hv : n < vs.length := ok.1 ▸ ht
  have hz : n < (ts.zip vs).length := by rw [List.length_zip]; omega
  have both := ok.2 _ (List.getElem_mem hz)
  rw [List.getElem_zip, eq] at both
  exact ⟨_, List.getElem_mem hv, both⟩

private theorem key (stored : source u = some (j,p)) (used : test t r f u a = true) :
    AtEntry r f j (cell a) ∧ Key t p (cell a) := by
  cases u with
  | probe i q =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj stored)
    cases a with
    | read => contradiction
    | probe =>
      simp only [test, decide_eq_true_eq] at used
      exact used.2.2.2.2
  | read pos q n byte =>
    cases pos with
    | none => contradiction
    | some i =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj stored)
      cases a with
      | probe => contradiction
      | read =>
        simp only [test, Bool.and_eq_true, decide_eq_true_eq] at used
        exact ⟨used.1, used.2.2.2.1⟩

private theorem unique {a b : Block} (ok : Good t) (left : a ∈ t.live) (right : b ∈ t.live)
    (id : a.serial = b.serial) : a = b :=
  Classical.byContradiction fun h => (ok.separate _ left _ right h).1 id

theorem unchanged {v : ArenaFields.Sample}
    (kept : s.live ⊆ t.live) (ok : Good t)
    (old : Matches s ⟨r.buffer, j*48, p⟩ v) (header : PlainTrace.Header t r f)
    (place : AtEntry r f j d) (valid : Key t p d) : raw d = v := by
  obtain ⟨⟨b, mem, id, _, addr⟩, ref⟩ := old
  obtain ⟨_, _, _, _, _, alloc⟩ := header
  have eq : d.addr = v.1 := by
    split at alloc
    · rename_i zero
      have positive := (ok.checked _ (kept mem)).2.1
      exact (Nat.ne_of_gt positive (id.trans zero)).elim
    obtain ⟨c, live, name, base, _⟩ := alloc
    have same := unique ok (kept mem) live (id.trans name.symm)
    subst c
    exact place.2.trans ((congrArg (· + j*48) base.symm).trans addr.symm)
  refine Prod.ext eq ?_
  change ArenaFields.Referent s p v.2 at ref
  by_cases zero : p = 0
  · rw [ArenaFields.Referent, if_pos zero] at ref
    rw [Key, if_pos zero] at valid
    simp [raw, valid.1, valid.2.1, valid.2.2, ref]
  · rw [ArenaFields.Referent, if_neg zero] at ref
    rw [Key, if_neg zero] at valid
    obtain ⟨a, ha, i, bits, _⟩ := ref
    obtain ⟨⟨c, hc, n, ptr, cap⟩, len, _⟩ := valid
    have same := unique ok (kept ha) hc (i.trans n.symm)
    subst c
    simp [raw, bits, ArenaFields.packed, ptr, cap, len]

theorem prior_cell {calls : ArenaTrace.Groups} {fs : List Frame}
    {vs : List (List ArenaFields.Sample)}
    (snapshots : ArenaFields.check empty calls expected vs = true)
    (searches : PlainTrace.check empty rows calls fs = true)
    (active : rows[i+1]? = some r) (used : r.uses[k]? = some u)
    (stored : source u = some (j,p)) :
    ∃ values f sample, vs[i]? = some values ∧ fs[i+1]? = some f ∧
      f.data[k]? = some sample ∧ raw (cell sample) ∈ values := by
  obtain ⟨ts, prior, target, mem, bucket, offset, owner⟩ := previous active used stored
  obtain ⟨s, values, before, _, atRow, seen⟩ := ArenaFields.reached Arena.initial snapshots prior
  obtain ⟨v, present, desc⟩ := fields seen mem
  obtain ⟨es, f, t, _, frame, bought, ran, good, checked⟩ :=
    PlainTrace.reached Arena.initial searches active
  rw [Arena.append, before, Option.bind_some] at ran
  obtain ⟨a, position, tested⟩ := PlainTrace.paired checked used
  obtain ⟨place, valid⟩ := key stored tested
  have same : target = ⟨r.buffer, j*48, p⟩ := by
    rw [← bucket, ← offset, ← owner]
  rw [same] at desc
  have eq := unchanged (keep ran bought) good desc checked.2.2.2.1 place valid
  exact ⟨values, f, a, atRow, frame, position, eq.symm ▸ present⟩

def Continuous (vs : List (List ArenaFields.Sample)) (fs : List Frame) : Prop :=
  ∀ (n k j p : Nat) (r : Row) (u : Use), rows[n]? = some r → r.uses[k]? = some u →
    source u = some (j,p) →
    ∃ i values f sample, n = i + 1 ∧ vs[i]? = some values ∧ fs[n]? = some f ∧
      f.data[k]? = some sample ∧ raw (cell sample) ∈ values

theorem verified {calls : ArenaTrace.Groups} {fs : List Frame}
    {vs : List (List ArenaFields.Sample)}
    (snapshots : ArenaFields.check empty calls expected vs = true)
    (searches : PlainTrace.check empty rows calls fs = true) : Continuous vs fs := by
  intro n k j p r u active used stored
  cases n with
  | zero =>
    have noneStored : rows[0]?.map (fun x => x.uses.filterMap source) = some [] := by
      decide +kernel
    rw [active, Option.map_some, Option.some.injEq] at noneStored
    have mem : (j,p) ∈ r.uses.filterMap source :=
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? used, stored⟩
    rw [noneStored] at mem
    contradiction
  | succ i =>
    obtain ⟨values, f, a, seen, same⟩ := prior_cell snapshots searches active used stored
    exact ⟨i, values, f, a, rfl, seen, same⟩

run_cmd do
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``prior_cell
  checkNativeProofAxioms ``verified

end NativeProof.PlainOrigin
