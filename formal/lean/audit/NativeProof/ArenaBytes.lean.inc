import Arena

/-!
A second semantics labels every occupied byte with the lifetime that
owns it. A grant can write only vacant bytes and a release must find
the exact owner at every byte. The range checker uses no byte map.
-/
namespace NativeProof.ArenaBytes
open Arena (Block Event State Valid Good Contains Apart empty run step)

abbrev Heap := Nat → Option Block

def blank : Heap := fun _ => none

def Represents (h : Heap) (s : State) : Prop :=
  ∀ p b, h p = some b ↔ b ∈ s.live ∧ Contains b p

def paint (h : Heap) (b : Block) (v : Option Block) : Heap :=
  fun p => if Contains b p then v else h p

def applyEvent (h : Heap) : Event → Heap
  | .grant b => paint h b (some b)
  | .free b => paint h b none

def enabled (h : Heap) : Event → Prop
  | .grant b => Valid b ∧ ∀ p, Contains b p → h p = none
  | .free b => Valid b ∧ ∀ p, Contains b p → h p = some b

def allowed (h : Heap) : List Event → Prop
  | [] => True
  | e :: es => enabled h e ∧ allowed (applyEvent h e) es

variable {s t : State} {h : Heap} {es : List Event}

theorem frame (h : Heap) (b : Block) (v : Option Block) (p : Nat)
    (outside : ¬Contains b p) : paint h b v p = h p := if_neg outside

theorem change (ok : Good s) (rep : Represents h s) {e : Event} (done : step s e = some t) :
    enabled h e ∧ Represents (applyEvent h e) t := by
  cases e with
  | grant b =>
    simp only [step] at done
    split at done
    · rename_i test
      obtain ⟨_, valid, away⟩ := test
      cases Option.some.inj done
      have vacant (p : Nat) (hit : Contains b p) : h p = none := by
        cases row : h p with
        | none => rfl
        | some a =>
          obtain ⟨mem, inside⟩ := (rep p a).mp row
          have sep := away a mem
          unfold Apart at sep
          unfold Contains at inside hit
          omega
      refine ⟨⟨valid, vacant⟩, ?_⟩
      intro p a
      change paint h b (some b) p = some a ↔ a ∈ b :: s.live ∧ Contains a p
      by_cases hit : Contains b p
      · rw [paint, if_pos hit, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨List.mem_cons_self .., hit⟩
        · rintro ⟨mem, inside⟩
          rcases List.mem_cons.mp mem with eq | old
          · exact eq.symm
          · have prior := (rep p a).mpr ⟨old, inside⟩
            rw [vacant p hit] at prior
            contradiction
      · rw [frame h b _ p hit, rep]
        constructor
        · exact fun m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩
        · rintro ⟨mem, inside⟩
          rcases List.mem_cons.mp mem with rfl | old
          · contradiction
          · exact ⟨old, inside⟩
    · contradiction
  | free b =>
    simp only [step] at done
    split at done
    · rename_i mem
      cases Option.some.inj done
      refine ⟨⟨(ok.checked b mem).1, fun p hp => (rep p b).mpr ⟨mem, hp⟩⟩, ?_⟩
      intro p a
      change paint h b none p = some a ↔ a ∈ s.live.erase b ∧ Contains a p
      rw [ok.once.mem_erase_iff]
      by_cases hit : Contains b p
      · rw [paint, if_pos hit]
        constructor
        · intro impossible; contradiction
        · rintro ⟨⟨different, old⟩, inside⟩
          exact (different (Arena.unique ok old mem inside hit)).elim
      · rw [frame h b _ p hit, rep]
        exact ⟨fun m => ⟨⟨fun eq => hit (eq ▸ m.2), m.1⟩, m.2⟩, fun m => ⟨m.1.2, m.2⟩⟩
    · contradiction

theorem simulate (ok : Good s) (rep : Represents h s) (done : run s es = some t) :
    allowed h es ∧ Represents (es.foldl applyEvent h) t := by
  induction es generalizing h s with
  | nil => cases Option.some.inj done; exact ⟨trivial, rep⟩
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at done
    obtain ⟨mid, first, tail⟩ := done
    obtain ⟨legal, current⟩ := change ok rep first
    obtain ⟨later, final⟩ := ih (Arena.preserve ok first) current tail
    exact ⟨⟨legal, later⟩, final⟩

theorem closed {n : Nat} (done : run empty es = some ⟨n, []⟩) :
    allowed blank es ∧ es.foldl applyEvent blank = blank := by
  have start : Represents blank empty := by simp [Represents, blank, empty]
  obtain ⟨permitted, finished⟩ := simulate Arena.initial start done
  refine ⟨permitted, ?_⟩
  funext p
  cases row : es.foldl applyEvent blank p with
  | none => rfl
  | some a => exact (List.not_mem_nil ((finished p a).mp row).1).elim

run_cmd do
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``change
  checkNativeProofAxioms ``simulate
  checkNativeProofAxioms ``closed

end NativeProof.ArenaBytes
