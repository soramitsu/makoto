import LocalSearchWire

/-!
Read a search backwards. An exit starts a call, a comparison supplies
the descriptor for the preceding probe, and a bucket separates the
initial key loads from the probes. Replaying the reconstructed frames
checks every repeated operand, call number, clock and byte offset.
-/
namespace NativeProof.LocalSearchRead
open LocalSearchWire (search infer aligned ready walk call emit)
open LocalWire (Row Rows fields)
open LocalWire.Atom (tag num)
open PlainTrace (Frame Sample Cell)

abbrev Output := List Frame × List (Option Nat)

private inductive State where
  | done (rest : Output)
  | body (answer : Option Nat) (bucket : Option Cell) (data : List Sample) (rest : Output)
  | key (d : Cell) (answer : Option Nat) (bucket : Option Cell) (data : List Sample) (rest : Output)
  | start (q b : Cell) (data : List Sample) (answer : Option Nat) (rest : Output)
  | bad

private def push : Row → State → State
  | [tag 69, _, _, num hit, num i], .done rest =>
    .body (if hit = 1 then some i else none) none [] rest
  | [tag 82, _, _, num a, num p, num l, num c, num j, _, num b], .body x k ds rest =>
    .body x k (.read ⟨a,p,l,c⟩ j b :: ds) rest
  | [tag 67, _, _, num a, num p, num l, num c, _, _, _, _], .body x k ds rest =>
    .key ⟨a,p,l,c⟩ x k ds rest
  | [tag 80, _, _, _, num p, num l, num c, num i], .key d x k ds rest =>
    .body x k (.probe p l c i d :: ds) rest
  | [tag 83, _, _, num a, num p, num l, num c, _], .body x none ds rest =>
    .body x (some ⟨a,p,l,c⟩) ds rest
  | [tag 81, _, _, num a, num p, num l, num c], .body x (some k) ds rest =>
    .start ⟨a,p,l,c⟩ k ds x rest
  | [tag 84, _, num t, num p, _], .start q k ds x rest =>
    .done (⟨p,q,k,List.replicate (1 + ds.length) t,ds⟩ :: rest.1, x :: rest.2)
  | _, _ => .bad

private def candidate (rs : Rows) : Option Output :=
  match rs.foldr push (.done ([], [])) with
  | .done out => some out
  | _ => none

private def Nonnegative (ds : List Sample) :=
  ∀ (d : Cell) (i : Nat) (b : Int), Sample.read d i b ∈ ds → 0 ≤ b

private theorem positive {ds : List Sample} {f : Frame} {active : Option (Nat × Cell)}
    {us : List PlainPlan.Use} (h : aligned f active us ds = true) : Nonnegative ds := by
  induction us generalizing ds active with
  | nil =>
    cases ds with
    | nil => simp [Nonnegative]
    | cons => contradiction
  | cons u us ih =>
    cases ds with
    | nil => cases u <;> contradiction
    | cons s ss =>
      cases u <;> cases s <;> try contradiction
      all_goals
        have tail := ih (Bool.and_eq_true_iff.mp h).2
        intro d i b mem
        rcases List.mem_cons.mp mem with eq | rest
        · first
          | contradiction
          | cases eq
            simp only [aligned, Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.1.2.2.2.2.1
        · exact tail d i b rest

private theorem samples (n t : Nat) (f : Frame) (ds : List Sample) (ok : Nonnegative ds)
    (x : Option Nat) (k : Option Cell) (acc : List Sample) (rest : Output) :
    (ds.flatMap (emit n t f)).foldr push (.body x k acc rest) =
      .body x k (ds ++ acc) rest := by
  induction ds with
  | nil => rfl
  | cons s ss ih =>
    have tail : Nonnegative ss := fun d i b h => ok d i b (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, List.foldr_append, ih tail]
    cases s with
    | probe => rfl
    | read d i b =>
      have eq := Int.toNat_of_nonneg (ok d i b List.mem_cons_self)
      change State.body x k (.read d i (Int.ofNat b.toNat) :: (ss ++ acc)) rest = _
      rw [show Int.ofNat b.toNat = b from eq]
      rfl

private theorem restore (n : Nat) (p : PlainPlan.Row) (f : Frame) (a : Option Nat)
    (ok : ready p f = true) (rest : Output) :
    (call n p.purchases.length f a).foldr push (.done rest) =
      .done (f :: rest.1, a :: rest.2) := by
  obtain ⟨checks, valid⟩ := Bool.and_eq_true_iff.mp ok
  have clock := (of_decide_eq_true checks).1
  have good := positive valid
  have first : Nonnegative (f.data.take f.query.len) :=
    fun d i b h => good d i b (List.mem_of_mem_take h)
  have last : Nonnegative (f.data.drop f.query.len) :=
    fun d i b h => good d i b (List.mem_of_mem_drop h)
  have exit :
      ([LocalWireTransfer.record 69 n p.purchases.length
        [num (if a.isSome then 1 else 0),num (a.getD 0)]] : Rows).foldr push (.done rest) =
        .body a none [] rest := by cases a <;> rfl
  simp only [call, List.foldr_append, exit, samples _ _ _ _ last, List.append_nil]
  have bucket : ∀ ds : List Sample,
      ([LocalWireTransfer.record 83 n p.purchases.length
        (LocalWireLookup.vector f.selected.addr f.selected ++ [num f.query.addr])] : Rows).foldr
        push (.body a none ds rest) = .body a (some f.selected) ds rest := fun _ => rfl
  rw [bucket, samples _ _ _ _ first, List.take_append_drop]
  change State.done (⟨f.table, f.query, f.selected, _, f.data⟩ :: rest.1, a :: rest.2) = _
  rw [← clock]

private theorem walking {fs : List Frame} {as : List (Option Nat)} {rs : Rows}
    {n : Nat} {ps : List PlainPlan.Row} (ok : walk n ps fs as = some rs) :
    rs.foldr push (.done ([], [])) = .done (fs, as) := by
  induction n, ps, fs, as using walk.induct generalizing rs with
  | case1 =>
    rw [walk] at ok
    cases ok
    rfl
  | case2 n p ps f fs a as valid ih =>
    rw [walk, if_pos valid] at ok
    obtain ⟨later, next, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [List.foldr_append, ih next, restore n p f a valid]
  | case3 =>
    rw [walk, if_neg (by assumption)] at ok
    contradiction
  | case4 =>
    rw [walk] at ok
    · contradiction
    · assumption
    · assumption

def rows (raw : List Nat) : Option Rows :=
  (LocalFrame.read raw).bind fun lines =>
    LocalWireReader.both (LocalWireReader.both LocalWire.parse) (lines.map infer) lines

def read (raw : List Nat) : Option Output := do
  let out ← candidate (← rows raw)
  let expected ← search out.1 out.2
  if LocalFrame.render (fields expected) = raw then some out else none

theorem recover {raw : List Nat} {fs : List Frame} {as : List (Option Nat)} {rs : Rows}
    (ok : search fs as = some rs) (typed : rows raw = some rs) :
    read raw = some (fs, as) := by
  have projected : candidate rs = some (fs, as) := by
    unfold search at ok
    split at ok
    · rw [candidate, walking ok]
    · contradiction
  obtain ⟨ls, got, parsed⟩ := Option.bind_eq_some_iff.mp typed
  have decoded : LocalWireReader.decode (ls.map infer) raw = some rs := by
    rwa [LocalWireReader.decode, got, Option.bind_some]
  have exactBytes := (LocalWireReader.decode_iff.mp decoded).2.1
  simp [read, typed, projected, ok, exactBytes.symm]

theorem unique {fs : List Frame} {as : List (Option Nat)} {rs : Rows}
    (ok : search fs as = some rs) {raw : List Nat} (h : read raw = some (fs, as)) :
    raw = LocalFrame.render (fields rs) := by
  simp only [read, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, out, _, expected, plan, back⟩ := h
  split at back
  · rename_i eq
    cases Option.some.inj back
    rw [ok] at plan
    cases plan
    exact eq.symm
  · contradiction

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``unique

end NativeProof.LocalSearchRead
