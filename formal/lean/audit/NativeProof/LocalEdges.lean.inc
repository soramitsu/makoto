import LocalRoute
import LocalLive

/-!
Check the actual sample on both ends of each local copy. A source
site is resolved by looking backward within this call. A repeated site
selects the last occurrence strictly before the current instruction.
-/
namespace NativeProof.LocalEdges
open LocalPlan (Row plan)
open LocalRoute (Step Wire Origin program owner check link root parent)
open LocalLive (Sample Payload)
open Arena (State Event run)

def Valid (table : Nat) (s : State) (es : List Event) (r : Row) (samples : List Sample) :=
  (program r).length = samples.length ∧
  ∀ z ∈ (program r).zip samples,
    z.1.site = z.2.site ∧ z.1.tick = z.2.tick ∧ z.1.ordinal = z.2.ordinal ∧
    LocalLive.Verified table s es (z.1.owners r) z.2

abbrev At (table : Nat) (s : State) (es : List Event) (r : Row) (a : Step) (v : Sample) :=
  a.site = v.site ∧ a.tick = v.tick ∧ a.ordinal = v.ordinal ∧
  LocalLive.Verified table s es (a.owners r) v

abbrev Latest (steps : List Step) (i k site : Nat) :=
  k < i ∧ ∀ m t, k < m → m < i → steps[m]? = some t → t.site ≠ site

abbrev Held (s : State) (es : List Event) (start finish id x : Nat) :=
  ∀ n, start ≤ n → n ≤ finish →
    ∃ mid, run s (es.take n) = some mid ∧ Payload mid id x

def Copied (table : Nat) (s : State) (es : List Event) (r : Row) (samples : List Sample)
    (i : Nat) (v : Sample) (w : Wire) (x : Nat) :=
  w.source ≠ 0 ∧
  ∃ k b u t, (program r)[k]? = some b ∧ Latest (program r) i k w.source ∧
    b.site = w.source ∧ b.wires[w.index]? = some u ∧ u.origin = w.origin ∧
    samples[k]? = some t ∧ At table s es r b t ∧ t.words[w.index]? = some x ∧
    t.tick ≤ v.tick ∧ t.ordinal ≤ v.ordinal ∧
    Held s es t.tick v.tick (owner r w.origin) x

def Verified (table : Nat) (s : State) (es : List Event) (r : Row) (samples : List Sample) :=
  ∀ (i j : Nat) (a : Step) (w : Wire), (program r)[i]? = some a → a.wires[j]? = some w →
    ∃ v x, samples[i]? = some v ∧ At table s es r a v ∧ v.words[j]? = some x ∧
      ((w.source = 0 ∧ root a.site j = some w.origin) ∨ Copied table s es r samples i v w x)

variable {table i j k site : Nat} {s : State} {es : List Event} {r : Row}
  {samples : List Sample} {steps seen : List Step} {a b : Step} {w : Wire}

theorem ordered : ∀ row ∈ plan, (program row).Pairwise
    (fun x y => x.tick ≤ y.tick ∧ x.ordinal ≤ y.ordinal) := by decide +kernel

theorem reached (valid : Valid table s es r samples) (pos : (program r)[i]? = some a) :
    ∃ v, samples[i]? = some v ∧ At table s es r a v := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have enough : i < samples.length := valid.1 ▸ lt
  have both : i < ((program r).zip samples).length := by rw [List.length_zip]; omega
  have atStep := valid.2 _ (List.getElem_mem both)
  rw [List.getElem_zip, eq] at atStep
  exact ⟨_, List.getElem?_eq_getElem enough, atStep⟩

theorem linked (accepted : check seen steps = true) (pos : steps[i]? = some a)
    (wire : a.wires[j]? = some w) :
    link ((steps.take i).reverse ++ seen) a j w = true := by
  induction i generalizing steps seen with
  | zero =>
    cases steps with
    | nil => contradiction
    | cons step rest =>
      cases Option.some.inj pos
      simp only [check, Bool.and_eq_true] at accepted
      exact List.all_eq_true.mp accepted.1.1 (w,j) (List.mk_mem_zipIdx_iff_getElem?.mpr wire)
  | succ i ih =>
    cases steps with
    | nil => contradiction
    | cons step rest =>
      simp only [check, Bool.and_eq_true] at accepted
      rw [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih accepted.2 pos

theorem latest (found : parent (steps.take i).reverse site = some b) :
    ∃ k, steps[k]? = some b ∧ Latest steps i k site ∧ b.site = site := by
  obtain ⟨hit, n, lt, eq, closest⟩ := List.find?_eq_some_iff_getElem.mp found
  have nlt : n < (steps.take i).length := by simpa using lt
  let k := (steps.take i).length - 1 - n
  have bound : (steps.take i).length ≤ i := by rw [List.length_take]; omega
  have earlier : k < i := by unfold k; omega
  have atK : (steps.take i).reverse[n]? = some b :=
    List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩
  rw [List.getElem?_reverse nlt, List.getElem?_take_of_lt earlier] at atK
  refine ⟨k, atK, ⟨earlier, ?_⟩, eq_of_beq hit⟩
  intro m t after before atM
  have small := (List.getElem?_eq_some_iff.mp atM).1
  have inside : m < (steps.take i).length := by rw [List.length_take]; omega
  let j := (steps.take i).length - 1 - m
  have near : j < n := by unfold j; unfold k at after; omega
  have back : (steps.take i).reverse[j]? = some t := by
    rw [List.getElem?_reverse' (j := m) (by unfold j; omega), List.getElem?_take_of_lt before, atM]
  have exactSite := (List.getElem?_eq_some_iff.mp back).2
  have no := closest j near
  rw [exactSite] at no
  simpa using no

theorem verify (member : r ∈ plan) (valid : Valid table s es r samples) :
    Verified table s es r samples := by
  intro i j a w pos wire
  obtain ⟨v, atV, matched⟩ := reached valid pos
  have target : (a.owners r)[j]? = some (owner r w.origin) := by
    rw [Step.owners, List.getElem?_map, wire]
    rfl
  have edge := linked (LocalRoute.connected r member) pos wire
  rw [List.append_nil, link] at edge
  by_cases top : w.source = 0
  · rw [if_pos top] at edge
    obtain ⟨_, _, _, snap⟩ := matched.2.2.2.reached
    obtain ⟨x, bits, _⟩ := snap.fields j _ target
    exact ⟨v, x, atV, matched, bits, .inl ⟨top, of_decide_eq_true edge⟩⟩
  rw [if_neg top] at edge
  cases found : parent ((program r).take i).reverse w.source with
  | none => rw [found] at edge; contradiction
  | some b =>
    rw [found] at edge
    have same : (b.wires[w.index]?).map Wire.origin = some w.origin := of_decide_eq_true edge
    obtain ⟨u, prior, origin⟩ := Option.map_eq_some_iff.mp same
    have source : (b.owners r)[w.index]? = some (owner r w.origin) := by
      simp only [Step.owners, List.getElem?_map, prior, Option.map_some, origin]
    obtain ⟨k, atB, last, site⟩ := latest found
    obtain ⟨t, atT, seen⟩ := reached valid atB
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pos
    obtain ⟨earlier, matchB⟩ := List.getElem?_eq_some_iff.mp atB
    have clocks := List.pairwise_iff_getElem.mp (ordered r member) k i earlier lt last.1
    rw [matchB, eq, seen.2.1, matched.2.1, seen.2.2.1, matched.2.2.1] at clocks
    obtain ⟨x, left, right, live⟩ :=
      LocalLive.between seen.2.2.2 matched.2.2.2 clocks.1 source target
    exact ⟨v, x, atV, matched, right, .inr
      ⟨top, k, b, u, t, atB, last, site, prior, origin, atT, seen, left, clocks.1, clocks.2, live⟩⟩

-- Following an arbitrary chain of earlier copies terminates at one of
-- the two inputs, the bucket saves or the initializer. The payload is
-- valid at every tick from that root to this observation.
def Rooted (table : Nat) (s : State) (es : List Event) (r : Row) (samples : List Sample) :=
  ∀ (i j : Nat) (a : Step) (w : Wire), (program r)[i]? = some a → a.wires[j]? = some w →
    ∃ v x, samples[i]? = some v ∧ v.words[j]? = some x ∧
      ∃ k l b u t, k ≤ i ∧ (program r)[k]? = some b ∧ b.wires[l]? = some u ∧
        u.source = 0 ∧ u.origin = w.origin ∧ root b.site l = some w.origin ∧
        samples[k]? = some t ∧ At table s es r b t ∧ t.words[l]? = some x ∧
        t.tick ≤ v.tick ∧ t.ordinal ≤ v.ordinal ∧ Held s es t.tick v.tick (owner r w.origin) x

theorem roots (proof : Verified table s es r samples) : Rooted table s es r samples := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j a w pos wire
    obtain ⟨v, x, sample, valid, observed, edge⟩ := proof i j a w pos wire
    refine ⟨v, x, sample, observed, ?_⟩
    rcases edge with ⟨top, origin⟩ | copied
    · refine ⟨i, j, a, w, v, Nat.le_refl _, pos, wire, top, rfl, origin, sample,
        valid, observed, Nat.le_refl _, Nat.le_refl _, ?_⟩
      intro n lo hi
      have id : (a.owners r)[j]? = some (owner r w.origin) := by
        rw [Step.owners, List.getElem?_map, wire]
        rfl
      obtain ⟨mid, reached, _, snap⟩ := valid.2.2.2.reached
      obtain ⟨bits, same, payload, _⟩ := snap.fields j _ id
      cases Option.some.inj (observed.symm.trans same)
      exact ⟨mid, by rw [Nat.le_antisymm hi lo]; exact reached, payload⟩
    · obtain ⟨_, k, b, u, t, step, earlier, _, src, origin, atT, _, saved,
        ticks, order, live⟩ := copied
      obtain ⟨t', y, atT', saved', h, l, c, z, initial, prior, atC, first, top, same, base,
        located, known, bits, before, previous, held⟩ := ih k earlier.1 w.index b u step src
      cases Option.some.inj (atT.symm.trans atT')
      cases Option.some.inj (saved.symm.trans saved')
      rw [origin] at same base held
      refine ⟨h, l, c, z, initial, Nat.le_trans prior (Nat.le_of_lt earlier.1), atC,
        first, top, same, base, located, known, bits, Nat.le_trans before ticks,
        Nat.le_trans previous order, ?_⟩
      intro n lo hi
      by_cases early : n ≤ t.tick
      · exact held n lo early
      · exact live n (by omega) hi

run_cmd do
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``linked
  checkNativeProofAxioms ``latest
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``roots

end NativeProof.LocalEdges
