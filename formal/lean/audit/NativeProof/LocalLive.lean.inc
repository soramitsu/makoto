import TransferRange
import PlainPreserve

/-!
An observation describes one vector or an adjacent key and value. Its
ordinal counts nonlocal records within the call, and its tick counts
completed grants and releases. Test the descriptor against that exact
allocation prefix before resolving any payload address.
-/
namespace NativeProof.LocalLive
open Arena (State Event Block Good run Contains)
open ArenaBytes (Heap Represents)
open ArenaFields (Referent packed)
open PlainTrace (Stack)

structure Sample where
  site : Nat
  tick : Nat
  ordinal : Nat
  addr : Nat
  words : List Nat
  deriving DecidableEq, Repr

abbrev Live (table : Nat) (s : State) (owners : List Nat) (a : Sample) :=
  Stack s a.addr (a.words.length*24) ∧
  (a.addr + a.words.length*24 ≤ table ∨ table+96 ≤ a.addr) ∧
  TransferRange.Fields s owners a.words

def test (table : Nat) (s : State) (es : List Event) (owners : List Nat) (a : Sample) : Bool :=
  decide (a.tick ≤ es.length ∧ (a.words.length = 1 ∨ a.words.length = 2)) &&
  match run s (es.take a.tick) with
  | none => false
  | some mid => decide (Live table mid owners a)

structure Payload (s : State) (owner bits : Nat) : Prop where
  fits : bits < 2^192
  data : Referent s owner bits
  zero : owner = 0 ↔ bits = 0
  allocation : owner ≠ 0 →
    ∃ b ∈ s.live, b.serial = owner ∧ bits % 2^64 = b.base ∧
      bits / 2^64 % 2^64 = b.size ∧ bits / 2^128 = b.size ∧
      (PayloadFixture.bank owner).map List.length = some b.size ∧
      ArenaLifetime.access s b 0 b.size = some b.base ∧
      ∀ h : Heap, Represents h s → ∀ j, j < b.size →
        h (b.base + j) = some b ∧ ∀ c ∈ s.live, Contains c (b.base + j) → c = b

structure Snapshot (table : Nat) (s : State) (owners : List Nat) (a : Sample) : Prop where
  checked : Live table s owners a
  vacant : ∀ h : Heap, Represents h s → ∀ j, j < a.words.length*24 → h (a.addr+j) = none
  fields : ∀ i owner, owners[i]? = some owner →
    ∃ bits, a.words[i]? = some bits ∧ Payload s owner bits ∧
      Stack s (a.addr+i*24) 24 ∧ (a.addr+i*24+24 ≤ table ∨ table+96 ≤ a.addr+i*24)

structure Verified (table : Nat) (s : State) (es : List Event) (owners : List Nat) (a : Sample) : Prop where
  tick : a.tick ≤ es.length
  width : a.words.length = 1 ∨ a.words.length = 2
  reached : ∃ mid, run s (es.take a.tick) = some mid ∧ Good mid ∧ Snapshot table mid owners a

variable {table owner bits : Nat} {s : State} {es : List Event}
  {owners : List Nat} {a : Sample}

theorem payload (ok : Good s) (fit : bits < 2^192) (valid : Referent s owner bits) :
    Payload s owner bits := by
  by_cases zero : owner = 0
  · rw [Referent, if_pos zero] at valid
    exact ⟨fit, by rwa [Referent, if_pos zero], iff_of_true zero valid, fun h => (h zero).elim⟩
  refine ⟨fit, valid, ?_, ?_⟩
  · rw [Referent, if_neg zero] at valid
    obtain ⟨b, mem, _, assignment, _⟩ := valid
    have pos := (ok.checked b mem).1.1
    unfold packed at assignment
    omega
  · intro _
    rw [Referent, if_neg zero] at valid
    obtain ⟨b, mem, serial, assignment, width⟩ := valid
    obtain ⟨pos, _, nonempty, limit⟩ := (ok.checked b mem).1
    have access : ArenaLifetime.access s b 0 b.size = some b.base := by
      simp [ArenaLifetime.access, mem, nonempty]
    refine ⟨b, mem, serial, ?_, ?_, ?_, width, access, fun _ rep =>
      (ArenaLifetime.bytes ok rep access).2.2.2⟩
    · rw [assignment, packed, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [assignment, packed, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega),
        Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · unfold packed at assignment
      omega

theorem snapshot (ok : Good s) (valid : Live table s owners a) :
    Snapshot table s owners a := by
  refine ⟨valid, ?_, ?_⟩
  · intro h rep j lt
    cases found : h (a.addr+j) with
    | none => rfl
    | some b =>
      obtain ⟨mem, inside⟩ := (rep _ _).mp found
      have away := valid.1.2.2.2 b mem
      unfold Contains at inside
      omega
  · intro i p hit
    obtain ⟨⟨pos, align, limit, apart⟩, gap, len, pairs⟩ := valid
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
    have enough : i < a.words.length := len ▸ lt
    have both : i < (owners.zip a.words).length := by rw [List.length_zip]; omega
    have safe := pairs _ (List.getElem_mem both)
    rw [List.getElem_zip, eq] at safe
    refine ⟨_, List.getElem?_eq_getElem enough, payload ok safe.1 safe.2,
      ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
    intro b live
    have away := apart b live
    omega

theorem verify (ok : Good s) (accepted : test table s es owners a = true) :
    Verified table s es owners a := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at accepted
  refine ⟨accepted.1.1, accepted.1.2, ?_⟩
  cases ran : run s (es.take a.tick) with
  | none => simp [ran] at accepted
  | some mid =>
    rw [ran] at accepted
    have good := Arena.safe ok ran
    exact ⟨mid, rfl, good, snapshot good (of_decide_eq_true accepted.2)⟩

-- At a single prefix, equal descriptors are equivalent to equal owners.
-- This lemma cannot be applied across an intervening grant or release.
theorem same (ok : Good s) {p q x y : Nat} (left : Payload s p x) (right : Payload s q y) :
    p = q ↔ x = y := by
  by_cases lp : p = 0
  · rw [lp, left.zero.mp lp]
    exact ⟨fun eq => (right.zero.mp eq.symm).symm, fun eq => (right.zero.mpr eq.symm).symm⟩
  by_cases rq : q = 0
  · rw [rq, right.zero.mp rq]
    exact left.zero
  obtain ⟨b, live, issued, ptr, _⟩ := left.allocation lp
  obtain ⟨c, active, id, base, _⟩ := right.allocation rq
  constructor
  · intro eq
    have l := left.data
    have r := right.data
    rw [Referent, if_neg lp] at l
    rw [Referent, if_neg rq] at r
    obtain ⟨d, seen, first, hx, _⟩ := l
    obtain ⟨e, found, second, hy, _⟩ := r
    have ident : d = e := by
      by_cases h : d = e
      · exact h
      · exact ((ok.separate d seen e found h).1 (first.trans (eq.trans second.symm))).elim
    rw [hx, hy, ident]
  · intro eq
    have onLeft : Contains b (x % 2^64) := by
      rw [ptr]
      have nonempty := (ok.checked b live).1.2.2.1
      unfold Contains
      omega
    have onRight : Contains c (x % 2^64) := by
      rw [eq, base]
      have nonempty := (ok.checked c active).1.2.2.1
      unfold Contains
      omega
    rw [← issued, ← id, Arena.unique ok live active onLeft onRight]

-- Across different prefixes, retaining the serial suffices for carrying
-- the same descriptor forward. Reading identical bits alone is weaker.
theorem carry {t : State} (ok : Good s) (ran : run s es = some t)
    (before : Payload s owner bits) (kept : PlainPreserve.Keeps es owner) :
    Payload t owner bits := by
  apply payload (Arena.safe ok ran) before.fits
  have initial := before.data
  by_cases zero : owner = 0
  · rw [Referent, if_pos zero] at initial ⊢
    exact initial
  rw [Referent, if_neg zero] at initial ⊢
  obtain ⟨b, live, id, layout, size⟩ := initial
  exact ⟨b, PlainPreserve.survives ran live (by rw [id]; exact kept), id, layout, size⟩

theorem through {t : State} {other : Nat} (ok : Good s) (ran : run s es = some t)
    (before : Payload s owner bits) (after : Payload t owner other) :
    bits = other ∧ ∀ j, ∃ mid, run s (es.take j) = some mid ∧ Payload mid owner bits := by
  have keep (j : Nat) (mid : State) (step : run s (es.take j) = some mid) :
      Payload mid owner bits := by
    by_cases zero : owner = 0
    · exact payload (Arena.safe ok step) before.fits
        (by rw [Referent, if_pos zero]; exact before.zero.mp zero)
    obtain ⟨b, live, id, _, _, _, size, _⟩ := after.allocation zero
    have active : PlainLayout.Resident t PayloadFixture.bank owner := ⟨b, live, id, size⟩
    have retained := PlainPreserve.retains ok ran active
    exact carry ok step before (fun q h => retained q (List.mem_of_mem_take h))
  constructor
  · have last := keep es.length t (by simpa using ran)
    exact (same (Arena.safe ok ran) last after).mp rfl
  · intro j
    have joined : run s (es.take j ++ es.drop j) = some t := by
      rw [List.take_append_drop, ran]
    obtain ⟨mid, reached, _, _⟩ := Arena.cut ok joined
    exact ⟨mid, reached, keep j mid reached⟩

theorem reuse {t : State} {next : Nat} (ok : Good s) (ran : run s es = some t)
    (before : Payload s owner bits) (after : Payload t next bits) (different : owner ≠ next) :
    ¬ PlainPreserve.Keeps es owner := by
  intro kept
  exact different ((same (Arena.safe ok ran) (carry ok ran before kept) after).mpr rfl)

-- One field can cross grants or drops between two observations. Use
-- the actual allocator ticks to recover its binding at *every* cut.
theorem between {b : Sample} {targets : List Nat} {i j : Nat}
    (source : Verified table s es owners a) (target : Verified table s es targets b)
    (ordered : a.tick ≤ b.tick) (left : owners[i]? = some owner) (right : targets[j]? = some owner) :
    ∃ x, a.words[i]? = some x ∧ b.words[j]? = some x ∧
      ∀ n, a.tick ≤ n → n ≤ b.tick →
        ∃ mid, run s (es.take n) = some mid ∧ Payload mid owner x := by
  obtain ⟨start, first, ok, pre⟩ := source.reached
  obtain ⟨finish, last, _, post⟩ := target.reached
  obtain ⟨x, arg, earlier, _⟩ := pre.fields i owner left
  obtain ⟨y, out, later, _⟩ := post.fields j owner right
  rw [show b.tick = a.tick + (b.tick - a.tick) by omega,
      List.take_add, Arena.append, first, Option.bind_some] at last
  obtain ⟨rfl, continuous⟩ := through ok last earlier later
  refine ⟨_, arg, out, ?_⟩
  intro n lo hi
  obtain ⟨mid, ran, live⟩ := continuous (n - a.tick)
  rw [List.take_take, Nat.min_eq_left (by omega)] at ran
  refine ⟨mid, ?_, live⟩
  rw [show n = a.tick + (n - a.tick) by omega, List.take_add, Arena.append, first,
    Option.bind_some, ran]

-- Serial 1 is the initial one-byte query. The local pair ends at
-- the table boundary. Its payload can be read only before release.
private def block : Block := ⟨1, 256, 1⟩
private def flow : List Event := [.grant block, .free block]
private def pair : Sample := ⟨0, 1, 0, 80, [packed block, 0]⟩
private def checkPair := test 128 Arena.empty flow [1,0]

theorem controls :
    checkPair pair = true ∧
    checkPair {pair with tick := 0} = false ∧
    checkPair {pair with tick := 2} = false ∧
    checkPair {pair with addr := 88} = false ∧
    checkPair {pair with addr := 224} = false ∧
    checkPair {pair with addr := 72} = true ∧
    checkPair {pair with addr := 71} = false ∧
    checkPair {pair with addr := 2^64-48} = true ∧
    checkPair {pair with addr := 2^64-40} = false ∧
    checkPair {pair with words := [0, packed block]} = false ∧
    checkPair {pair with words := [packed block+2^64, 0]} = false ∧
    checkPair {pair with words := [packed block]} = false ∧
    test 128 Arena.empty [] [] ⟨0, 0, 0, 256, []⟩ = false ∧
    test 128 Arena.empty [] [0,0,0] ⟨0, 0, 0, 256, [0,0,0]⟩ = false ∧
    test 128 Arena.empty [] [0] ⟨0, 0, 0, 256, [0]⟩ = true ∧
    test 128 Arena.empty [] [0] ⟨0, 1, 0, 256, [0]⟩ = false := by
  decide +kernel

-- Owners 1 and 7 both have size one in the bank. They can occupy the
-- same byte at different times, but the checker distinguishes them.
private def recycled := test 128 ⟨6, [block]⟩ [.free block, .grant ⟨7,256,1⟩]

theorem switched :
    recycled [1,0] {pair with tick := 0} = true ∧
    recycled [7,0] {pair with tick := 0} = false ∧
    recycled [1,0] {pair with tick := 2} = false ∧
    recycled [7,0] {pair with tick := 2} = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``payload
  checkNativeProofAxioms ``snapshot
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``same
  checkNativeProofAxioms ``carry
  checkNativeProofAxioms ``through
  checkNativeProofAxioms ``reuse
  checkNativeProofAxioms ``between
  checkNativeProofAxioms ``controls
  checkNativeProofAxioms ``switched

end NativeProof.LocalLive
