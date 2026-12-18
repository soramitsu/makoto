import PlainReplay
import ArenaFields

/-!
Compare every descriptor returned by the physical byte execution with
its original C object representation. The input grants precede search.
The rest of a call can create a bucket, but cannot supply any of the
small payloads found after the edit. Their bindings were already live.
-/
namespace NativeProof.PlainSnapshot
open Arena (Block Event State Good run empty)
open ArenaTrace (Groups Action action)
open ArenaFields (Target Sample)
open PayloadHistory (Steps replies)
open PayloadPredict (Chains)
open PayloadFixture (supply bank)
open PayloadC (Raw owner)
open TableReplay (inputs reports)
open TableABI (pack word little)
open PlainPlan (Row rows)
open PlainSchedule (slots)
open PlainLayout (base)
open PlainEdit (translate)

def vectors (cs : Chains) : List Raw :=
  (List.finRange 4).flatMap (fun i => PayloadFlow.fields (cs i))

def bytes (ss : Steps) := ss.map (fun s => vectors s.1)

-- Keep symbolic descriptors intact during elaboration. The kernel still
-- evaluates the fixture directly, including all length and owner checks.
@[irreducible] def measured (v : Sample) := pack (v.2 % 2^64) (v.2 / 2^64 % 2^64) (v.2 / 2^128)

private theorem append (xs ys : Raw) :
    little (xs ++ ys) = little xs + 256^xs.length * little ys := by
  induction xs with
  | nil => simp [little]
  | cons x xs ih =>
    rw [List.cons_append, little, ih, little, List.length_cons, Nat.pow_succ,
      Nat.mul_add, ← Nat.mul_assoc 256 (256^xs.length), Nat.add_assoc, Nat.mul_comm 256 (256^xs.length)]

theorem recover (d : Raw) : word d.length (little d) = d := by
  induction d with
  | nil => rfl
  | cons b bs ih =>
    have small : b.toNat < 256 := b.toNat_lt
    have quotient : (b.toNat + 256 * little bs) / 256 = little bs := by omega
    rw [List.length_cons, little, word, quotient, ih]
    apply congrArg (fun x => x :: bs)
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

private theorem width (n x : Nat) : (word n x).length = n := by
  induction n generalizing x <;> simp [word, *]

private theorem unpack (p n c : Nat) :
    little (pack p n c) =
      little (word 8 p) + 2^64 * (little (word 8 n) + 2^64 * little (word 8 c)) := by
  rw [pack, append, append, width, width]

-- A sample records all bytes of a 24-byte little-endian C descriptor.
-- Splitting at the word boundaries and packing again loses no data.
theorem measured_raw (cell : Nat) (d : Raw) (length : d.length = 24) :
    measured (cell, little d) = d := by
  have bound : ∀ xs : Raw, little xs < 256^xs.length := by
    intro xs
    induction xs with
    | nil => decide
    | cons x xs ih =>
      have small := x.toNat_lt
      rw [List.length_cons, Nat.pow_succ, little]
      omega
  have valid := bound d
  rw [length] at valid
  have hi : little d / 2^128 < 256^8 := by omega
  have lo : ∀ x : Nat, x % 2^64 < 256^8 := fun x => Nat.mod_lt _ (by decide)
  have data : little (measured (cell, little d)) = little d := by
    unfold measured
    dsimp only
    rw [unpack, TableABI.roundtrip _ _ (lo _), TableABI.roundtrip _ _ (lo _),
      TableABI.roundtrip _ _ hi]
    omega
  have same : (measured (cell, little d)).length = d.length := by
    simp only [measured, pack, List.length_append, width, length]
  have original := recover (measured (cell, little d))
  rw [same, data, recover] at original
  exact original.symm

def captured (samples : List (List Sample)) :=
  samples.map (List.map measured)

@[irreducible] def size (p : Nat) := ((bank p).map List.length).getD 0
@[irreducible] def descriptor (t : Target) := pack t.owner (size t.owner) (size t.owner)

private def large : Action → Bool
  | .grant _ n => decide (8 < n)
  | .free _ => true

abbrev Canonical (t : Target) :=
  size t.owner ≤ 8 ∧ owner (descriptor t) = (if t.owner = 0 then none else some t.owner)

private def describe : List Row → List (List Action) → List (List Target) → Steps → Bool
  | [], [], [], [] => true
  | r :: rs, actions :: groups, ts :: targets, (cs, _) :: tail =>
    decide (vectors cs = ts.map descriptor ∧ ∀ t ∈ ts, Canonical t) &&
      (actions.drop r.purchases.length).all large && describe rs groups targets tail
  | _, _, _, _ => false

def logical := (PayloadPredict.run supply 0 HistoryTable.initial
  (fun _ => []) inputs reports).getD []

private theorem metadata :
    describe rows ArenaTrace.plan ArenaFields.expected logical = true := by
  decide +kernel

private theorem translated (resolve : Nat → Nat) (cs : Chains) :
    vectors (PlainEdit.chains resolve cs) = (vectors cs).map (translate resolve) := by
  unfold vectors PlainEdit.chains
  induction List.finRange 4 with
  | nil => rfl
  | cons i ids ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, PlainEdit.fields, ih]

variable {s t : State} {es : List Event} {b : Block}

-- Any object live after these events was present before them, unless
-- the events grant this very object. In particular this also covers
-- allocator reuse of an address whose former serial was retired.
private theorem earlier (done : run s es = some t) (absent : Event.grant b ∉ es)
    (mem : b ∈ t.live) : b ∈ s.live := by
  induction es generalizing s with
  | nil => cases Option.some.inj done; exact mem
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at done
    obtain ⟨mid, first, rest⟩ := done
    have old := ih rest (fun hit => absent (List.mem_cons_of_mem _ hit))
    cases e with
    | grant a =>
      simp only [Arena.step] at first
      split at first
      · cases Option.some.inj first
        rcases List.mem_cons.mp old with rfl | hit
        · exact (absent (List.mem_cons_self ..)).elim
        · exact hit
      · contradiction
    | free a =>
      simp only [Arena.step] at first
      split at first
      · cases Option.some.inj first; exact List.mem_of_mem_erase old
      · contradiction

private theorem one {u : Target} {v : Sample}
    (ok : Good s) (ran : run s es = some t) (noneSmall : (es.map action).all large = true)
    (shape : Canonical u) (correct : ArenaFields.Matches t u v) :
    translate (base s) (descriptor u) = measured v := by
  rw [translate, shape.2]
  by_cases zero : u.owner = 0
  · have ref := correct.2
    rw [ArenaFields.Referent, if_pos zero] at ref
    rw [if_pos zero, measured, ref, descriptor, zero, size]
    rfl
  · obtain ⟨a, live, id, ptr, len, cap, extent, _⟩ :=
      ArenaFields.words (Arena.safe ok ran) correct zero
    have width : size u.owner = a.size := by rw [size, extent, Option.getD_some]
    have short := shape.1
    rw [width] at short
    have absent : Event.grant a ∉ es := by
      intro hit
      have tooBig := List.all_eq_true.mp noneSmall _ (List.mem_map_of_mem hit)
      change decide (8 < a.size) = true at tooBig
      exact (Nat.not_lt_of_ge short) (of_decide_eq_true tooBig)
    have active := earlier ran absent live
    rw [if_neg zero, measured, ptr, len, cap, descriptor, width, ← id]
    change word 8 (base s a.serial) ++ (pack a.serial a.size a.size).drop 8 =
      pack a.base a.size a.size
    rw [PlainLayout.address ok active, pack, pack,
      List.drop_left' (show (word 8 a.serial).length = 8 from rfl)]

private theorem maps {α β γ : Type} {xs : List α} {ys : List β}
    (d : α → γ) (f : γ → γ) (g : β → γ) (len : xs.length = ys.length)
    (agree : ∀ z ∈ xs.zip ys, f (d z.1) = g z.2) : (xs.map d).map f = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.zip_cons_cons] at agree
      have first : f (d x) = g y := agree (x, y) (List.mem_cons_self ..)
      rw [List.map_cons, List.map_cons, List.map_cons, first,
        ih (Nat.succ.inj len) (fun _ mem => agree _ (List.mem_cons_of_mem _ mem))]

private theorem row {cs : Chains} {ts : List Target} {vs : List Sample}
    (ok : Good s) (ran : run s es = some t) (noneSmall : (es.map action).all large = true)
    (shape : vectors cs = ts.map descriptor ∧ ∀ u ∈ ts, Canonical u)
    (correct : ArenaFields.Snapshot t ts vs) :
    vectors (PlainEdit.chains (base s) cs) = vs.map measured := by
  have agreeing : ∀ z ∈ ts.zip vs, translate (base s) (descriptor z.1) = measured z.2 := by
    rintro ⟨u, v⟩ hit
    have listed := List.of_mem_zip (l₁ := ts) (l₂ := vs) (a := u) (b := v) hit
    have valid := shape.2 u listed.1
    have observed := correct.2 (u, v) hit
    have agreed := one (u := u) (v := v) ok ran noneSmall valid observed
    exact agreed
  have result := maps (xs := ts) (ys := vs) descriptor (translate (base s)) measured correct.1 agreeing
  have same := congrArg (List.map (translate (base s))) shape.1
  exact (translated (base s) cs).trans (same.trans result)

variable {calls : Groups} {samples : List (List Sample)}

private theorem walk {cs : Groups} {ts : List (List Target)} {rs : List Row}
    {ss : Steps} {n : Nat}
    (pre : run empty (calls.take n).flatten = some s)
    (more : calls.drop n = cs) (plan : rows.drop n = rs)
    (profile : describe rs (cs.map (List.map action)) ts ss = true)
    (observed : ArenaFields.check s cs ts samples = true) :
    bytes (PlainHistory.moved (slots calls) n ss) = captured samples ∧
    samples.map List.length = ts.map List.length := by
  induction cs generalizing s n rs ss ts samples with
  | nil =>
    cases rs <;> cases ss <;> cases ts <;> cases samples <;>
      simp [describe, ArenaFields.check, bytes, captured, PlainHistory.moved] at *
  | cons es cs ih =>
    cases rs with
    | nil => simp [describe] at profile
    | cons r rs =>
      cases ts with
      | nil => simp [ArenaFields.check] at observed
      | cons targets ts =>
        cases samples with
        | nil => simp [ArenaFields.check] at observed
        | cons values samples =>
          cases ss with
          | nil => simp [describe] at profile
          | cons step ss =>
            obtain ⟨ch, l⟩ := step
            cases done : run s es with
            | none => simp [ArenaFields.check, done] at observed
            | some after =>
              simp only [ArenaFields.check, done, Bool.and_eq_true, decide_eq_true_eq] at observed
              simp only [List.map_cons, describe, Bool.and_eq_true, decide_eq_true_eq] at profile
              obtain ⟨⟨shape, largeOnly⟩, rest⟩ := profile
              have next : run empty (calls.take (n+1)).flatten = some after := by
                rw [List.take_add, more, show (es :: cs).take 1 = [es] from rfl,
                  List.flatten_append, List.flatten_singleton, Arena.append, pre, Option.bind_some, done]
              have tail : calls.drop (n+1) = cs := by rw [← List.drop_drop, more]; rfl
              have further : rows.drop (n+1) = rs := by rw [← List.drop_drop, plan]; rfl
              obtain ⟨matched, lengths⟩ := ih next tail further rest observed.2
              rw [← List.take_append_drop r.purchases.length es] at done
              obtain ⟨mid, top, ok, bottom⟩ := Arena.cut (Arena.safe Arena.initial pre) done
              have current : slots calls n = mid := by
                rw [slots, plan, more, PlainSchedule.head, Arena.append, pre, Option.bind_some, top]
                rfl
              rw [← List.map_drop] at largeOnly
              have here := row ok bottom largeOnly shape observed.1
              rw [PlainHistory.moved]
              constructor
              · simp only [bytes, captured, List.map_cons, current, here] at matched ⊢
                rw [matched]
              · rw [List.map_cons, List.map_cons, observed.1.1, lengths]

-- Connect the closed descriptor calculation to the same logical steps
-- which drive the byte execution, using determinism of both replays.
private theorem predicted {last : PayloadCall.State} {ss : Steps}
    (ran : PayloadHistory.run supply 0 (PayloadCleanup.start PayloadObserved.empty bank) inputs =
      some (last, ss, replies reports)) : ss = logical := by
  have keys : ∀ x ∈ inputs, HistoryTable.keyOK x.key := by
    unfold HistoryTable.keyOK
    decide +kernel
  obtain ⟨last', steps, rs, actual, replayed, prediction, _⟩ :=
    PayloadCleanup.from_empty bank supply inputs keys 0 PayloadObserved.empty
      (fun _ _ => rfl) PayloadFixture.ready PayloadFixture.unique
  have results : rs = reports := Option.some.inj (replayed.symm.trans TableReplay.confirmed)
  subst rs
  have same := Option.some.inj (ran.symm.trans actual)
  rw [Prod.mk.injEq, Prod.mk.injEq] at same
  rw [logical, prediction, Option.getD_some, same.2.1]

-- Preserve call boundaries, bucket order, and key-before-value order.
-- Each captured sample reconstructs exactly the measured 24 bytes by
-- measured_raw, even when the pointer word is all zero.
theorem exact_bytes {stop : List Event} (full : ArenaTrace.full calls stop)
    (timed : PlainSchedule.check calls = true)
    (observed : ArenaFields.check empty calls ArenaFields.expected samples = true) :
    ∃ actual steps,
      PlainHistory.run bank supply (slots calls) 0
        (PayloadCleanup.start PayloadObserved.empty PayloadObserved.empty) inputs =
          some (actual, steps, replies reports) ∧
      bytes steps = captured samples ∧ samples.length = 35 ∧ samples.flatten.length = 306 := by
  obtain ⟨_, _, actual, _, _, ran, _, executed, _⟩ := PlainReplay.execute timed
  rw [predicted ran] at executed
  have profile := metadata
  rw [← full.1] at profile
  obtain ⟨same, lengths⟩ :=
    walk (calls := calls) (n := 0) rfl (by simp) (by simp) profile observed
  refine ⟨actual, _, executed, same, ?_, ?_⟩
  · have h := congrArg List.length lengths
    simpa only [List.length_map, ArenaFields.counts.1] using h
  · rw [List.length_flatten, lengths, ← List.length_flatten, ArenaFields.counts.2]

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``measured_raw
  checkNativeProofAxioms ``exact_bytes

end NativeProof.PlainSnapshot
