import DynamicRows

/-! Validity in both directions for any widths, store and countdown
literals accepted by the decoder. An invariant is a new upper bound
at the cut. It may be weaker than the precondition. -/
namespace Makoto.S1.Dynamic
open Projection
set_option maxHeartbeats 2500000

variable {m : Mode} {n cap l v d : Nat}

theorem Mode.Covers.access {s : Site} {ρ : Env} (h : m.Covers n cap)
    (array : Array n (ρ.lists s.root)) (lo : 0 ≤ ρ.ints s.index) (hi : ρ.ints s.index < ↑cap) :
    Access s m ρ := by
  unfold Access
  rw [array.1]
  unfold Covers at h
  omega

theorem branch_ok (h : m.Covers n l) : Valid ((branch n l).bounds m) := by
  apply Site.sufficient
  intro e ok
  obtain ⟨⟨src,word⟩,_,lt⟩ := root_iff.mp ok
  exact h.access src word.1 lt

theorem loop_ok (start : l ≤ v) (h : m.Covers n v) : LoopChecks m n l v 1 := by
  refine ⟨?_,?_,?_,?_,Site.sufficient ?_⟩
  · intro ρ init
    unfold Init Entry at init
    omega
  · rintro ρ ⟨body,_⟩
    unfold Body Cut at body
    omega
  · rintro ρ ⟨body,_,_⟩
    unfold Body Cut at body
    omega
  · intro ρ cut
    unfold Cut Word at cut
    unfold Word
    omega
  · intro ρ ready
    have body := loop_iff.mp ready
    apply h.access body.1.2.1 body.2.2.2.2.1
    change ρ.ints 7 < ↑v
    unfold Body Cut at body
    omega

theorem recur_ok (h : m.Covers n l) : RecChecks m n l 1 := by
  refine ⟨?_,Site.sufficient ?_,?_,?_⟩
  · intro ρ ok
    unfold Test Entry Input Word at ok
    unfold Word
    omega
  · intro ρ ready
    have call := recur_iff.mp ready
    apply h.access call.1.1.1.1 call.2.2.1
    change ρ.ints 3 < ↑l
    unfold Call Test Entry at call
    omega
  · rintro ρ ⟨call,_⟩
    unfold Call Test Entry at call
    omega
  · rintro ρ ⟨call,_⟩
    unfold Call Test at call
    omega

private def stop : Mode → Int
  | .element => 0
  | .slice hi _ => ↑hi

private def sample (m : Mode) (n slot i : Nat) (xs : List Int) : Env :=
  { ints := fun j => xs[j]?.getD 0
    flags := fun _ => true
    lists := modelLists m n slot i }

private theorem small {i : Nat} (h : i < 2^64) : Word 64 (↑i) := by
  unfold Word
  omega

private theorem array_zero (n : Nat) : Array n (zeros n) :=
  ⟨List.length_replicate,zero_bytes n⟩

theorem branch_needed (size : n ≤ 65535) (legal : 0 < l ∧ l < 2^64)
    (ok : Valid ((branch n l).bounds m)) : m.Covers n l := by
  let i := l - 1
  let e := sample m n 3 i [0,↑i,0,↑i,stop m]
  have p : Probe (branch n l) m n i e := by
    cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have ready : Holds e (branch n l).facts := by
    apply root_iff.mpr
    have arr : Array n (e.lists 0) := by change Array n (e.lists (branch n l).root); rw [p.root]; exact array_zero _
    exact ⟨⟨arr,small (i := i) (by omega)⟩,rfl,Int.ofNat_lt.mpr (show i < l by omega)⟩
  have := (Site.necessary size ok p ready).1
  rwa [show i + 1 = l by omega] at this

private def atLoop (m : Mode) (n initial old i : Nat) :=
  sample m n 8 i [0,initial,initial,0,old,0,i,i,i,stop m]

private theorem init_model {old i : Nat} (m : Mode) (n : Nat) (limit : l < 2^64) :
    Init n l (atLoop m n l old i) := by
  have arr : Array n ((atLoop m n l old i).lists 0) := by cases m <;> exact array_zero n
  exact ⟨⟨⟨arr,small limit⟩,Int.le_refl _⟩,rfl,small limit⟩

private theorem cut_model {old i : Nat} (m : Mode) (n : Nat) (limit : l < 2^64)
    (cap : v < 2^64) (pos : 0 < old) (le : old ≤ v) :
    Cut n l v (atLoop m n l old i) := by
  have arr : Array n ((atLoop m n l old i).lists 3) := by cases m <;> exact array_zero n
  exact ⟨init_model _ _ limit,arr,small (i := old) (by omega),Int.ofNat_le.mpr le,rfl,
    Int.ofNat_lt.mpr pos⟩

theorem loop_needed (size : n ≤ 65535) (legal : (Form.loop l v d).Bounded)
    (ok : LoopChecks m n l v d) : l ≤ v ∧ d = 1 ∧ m.Covers n v := by
  obtain ⟨_,limit,pos,cap,_⟩ := legal
  obtain ⟨enter,keep,rank,sub,check⟩ := ok
  have first : (l : Int) ≤ v := enter _ (init_model (old := 0) (i := 0) m n limit)
  have one : (0 : Int) ≤ 1 - ↑d :=
    (sub _ (cut_model (old := 1) (i := 0) m n limit cap (by decide) pos)).1
  let i := v - d
  let e := atLoop m n l v i
  have p : Probe (loop n l v d) m n i e := by
    cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have b : Body n l v d e := by
    have word := small (i := i) (by omega)
    exact ⟨cut_model m n limit cap pos (Nat.le_refl _),show (i : Int) = ↑v - ↑d by omega,word,rfl,word⟩
  obtain ⟨cover,write⟩ := Site.necessary size check p (loop_iff.mpr b)
  have less : (i : Int) < v := (rank e ⟨b,write,keep e ⟨b,write⟩⟩).2
  rw [show i+1 = v by omega] at cover
  exact ⟨by omega,by omega,cover⟩

private def atCall (m : Mode) (n old i : Nat) :=
  sample m n 4 i [0,old,0,i,i,stop m]

private theorem call_model {old i : Nat} (m : Mode) (n : Nat) (cap : l < 2^64)
    (pos : 0 < old) (le : old ≤ l) : Test n l (atCall m n old i) := by
  have arr : Array n ((atCall m n old i).lists 0) := by cases m <;> exact array_zero n
  exact ⟨⟨⟨arr,small (i := old) (by omega)⟩,Int.ofNat_le.mpr le⟩,rfl,Int.ofNat_lt.mpr pos⟩

theorem recur_needed (size : n ≤ 65535) (legal : (Form.recur l d).Bounded)
    (ok : RecChecks m n l d) : d = 1 ∧ m.Covers n l := by
  obtain ⟨pos,cap,_⟩ := legal
  obtain ⟨sub,check,_,rank⟩ := ok
  have one : (0 : Int) ≤ 1 - ↑d :=
    (sub _ (call_model (old := 1) (i := 0) m n cap (by decide) pos)).1
  let i := l - d
  let e := atCall m n l i
  have p : Probe (recur n l d) m n i e := by
    cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have b : Call n l d e :=
    ⟨call_model m n cap pos (Nat.le_refl _),show (i : Int) = ↑l - ↑d by omega,
      small (i := i) (by omega)⟩
  obtain ⟨cover,write⟩ := Site.necessary size check p (recur_iff.mpr b)
  have less : (i : Int) < l := (rank e ⟨b,write⟩).2
  rw [show i+1 = l by omega] at cover
  exact ⟨by omega,cover⟩

theorem Shape.iff_safe {s : Shape} (h : s.Bounded) : Valid s.goals ↔ s.Safe := by
  rw [goals,valid_append,helper_iff,Safe]
  apply and_congr_right
  intro _
  obtain ⟨size,_,_,legal⟩ := h
  cases eq : s.form <;> rw [eq] at legal
  · exact ⟨branch_needed size legal,branch_ok⟩
  · rw [loop_checks]
    exact ⟨loop_needed size legal,by rintro ⟨start,rfl,cap⟩; exact loop_ok start cap⟩
  · rw [rec_checks]
    exact ⟨recur_needed size legal,by rintro ⟨rfl,cap⟩; exact recur_ok cap⟩

end Makoto.S1.Dynamic
