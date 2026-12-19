import DynamicGoals

/-! Exact conditions for a reached projection. For the converse, use a
complete valuation, including the independently bound returned loan and
the new version of its root. Otherwise termination could be vacuous. -/
namespace Makoto.S1.Dynamic
open Projection
set_option maxHeartbeats 2200000

def Mode.top (n : Nat) : Mode → Nat
  | .element => n
  | .slice hi _ => hi

def Mode.first : Mode → Prop
  | .element => True
  | .slice _ pos => pos = 0

def Mode.Covers (m : Mode) (n cap : Nat) := cap ≤ m.top n ∧ m.top n ≤ n

def Shape.Safe (s : Shape) := s.mode.first ∧ match s.form with
  | .branch l => s.mode.Covers s.n l
  | .loop l v d => l ≤ v ∧ d = 1 ∧ s.mode.Covers s.n v
  | .recur l d => d = 1 ∧ s.mode.Covers s.n l

instance (s : Shape) : Decidable s.Safe := by
  rcases s with ⟨_,_,(_|_),(_|_|_)⟩ <;>
    simp only [Shape.Safe,Mode.first,Mode.Covers] <;> infer_instance

theorem valid_append {a b : List Row} : Valid (a ++ b) ↔ Valid a ∧ Valid b := by
  simp [Valid,or_imp,forall_and]

theorem helper_iff (m : Mode) : Valid m.helper ↔ m.first := by
  cases m with
  | element => exact iff_of_true valid_nil trivial
  | slice hi pos =>
    simp only [Mode.helper,valid_cons,valid_nil,and_true,Row.valid,row,holds_cons,
      holds_nil,slice_iff,E.eval,Makoto.Seq.len,Mode.first]
    constructor
    · intro h
      let ρ : Env := { lists := fun _ => [0] }
      have small : (pos : Int) < 1 := h ρ ⟨⟨by simp [Word,ρ],zero_bytes 1⟩,by simp [ρ]⟩
      omega
    · rintro rfl _ ⟨_,h⟩
      exact h

variable {n i : Nat} {m : Mode} {s : Site} {ρ : Env}

def Access (s : Site) (m : Mode) (ρ : Env) :=
  0 ≤ ρ.ints s.index ∧ ρ.ints s.index < (m.top (ρ.lists s.root).length : Int) ∧
  m.top (ρ.lists s.root).length ≤ (ρ.lists s.root).length

def Slots (s : Site) (ρ : Env) (hi : Nat) :=
  (ρ.ints s.slot = ρ.ints s.index ∧ Word 64 (ρ.ints s.slot)) ∧
  ρ.ints (s.slot+1) = ↑hi ∧ Word 64 (ρ.ints (s.slot+1)) ∧
  ρ.ints s.slot ≤ ρ.ints (s.slot+1) ∧ ρ.ints (s.slot+1) ≤ (ρ.lists s.root).length

theorem Site.slots {hi : Nat} : Holds ρ (s.ends hi) ↔ Slots s ρ hi := by
  simp only [ends,start,holds_append,holds_cons,holds_nil,word_iff,E.eval,Makoto.Seq.len,and_true]
  rfl

theorem Site.part_length {hi : Nat} (h : Holds ρ (s.ends hi)) :
    (V2.list_slice (ρ.lists s.root) (ρ.ints s.slot) (ρ.ints (s.slot+1))).length =
      hi - (ρ.ints s.index).toNat := by
  rw [slots] at h
  unfold Slots Word at h
  simp [V2.list_slice]
  omega

theorem Site.sufficient (h : ∀ ρ, Holds ρ s.facts → Access s m ρ) : Valid (s.bounds m) := by
  cases m with
  | element =>
    simp only [bounds,valid_cons,valid_nil,and_true,row,Row.valid,E.eval,Makoto.Seq.len]
    exact fun e ready => (h e ready).2.1
  | slice hi pos =>
    simp only [bounds,valid_cons,valid_nil,and_true,row,Row.valid,holds_append,part,E.eval,Makoto.Seq.len]
    simp only [Access,Mode.top] at h
    refine ⟨fun e ok => Int.le_of_lt (h e ok).2.1,fun e ok => Int.ofNat_le.mpr (h e ok).2.2,?_⟩
    rintro e ⟨ready,slots⟩
    rw [part_length slots]
    change (↑(hi - (e.ints s.index).toNat) : Int) > (↑(0:Nat) : Int)
    have := h e ready
    omega

def zeros (n : Nat) := List.replicate n (0 : Int)

def modelLists (m : Mode) (n slot i : Nat) (j : Nat) : List Int :=
  let root := zeros n
  match m with
  | .element => if j = slot+2 then V2.list_set root i 0 else root
  | .slice hi _ =>
    let reply := zeros (hi-i)
    if j = slot+2 then reply else if j = slot+3 then V2.list_splice root i hi reply else root

structure Probe (s : Site) (m : Mode) (n i : Nat) (ρ : Env) : Prop where
  root : ρ.lists s.root = zeros n
  cursor : ρ.ints s.index = ↑i
  lo : ρ.ints s.slot = ↑i
  hi : ρ.ints (s.slot+1) = ↑(match m with | .element => 0 | .slice k _ => k)
  arrays : ρ.lists = modelLists m n s.slot i

theorem Site.necessary (bound : n ≤ 65535) (good : Valid (s.bounds m))
    (p : Probe s m n i ρ) (h : Holds ρ s.facts) :
    m.Covers n (i+1) ∧ Holds ρ (s.write m) := by
  have size : (ρ.lists s.root).length = n := by rw [p.root,zeros,List.length_replicate]
  cases m with
  | element =>
    have small := (valid_cons.mp good).1 ρ h
    simp only [row,E.eval,Makoto.Seq.len,size,p.cursor] at small
    change (i : Int) < n at small
    have hi : ρ.ints (s.slot+1) = 0 := p.hi
    refine ⟨by simp only [Mode.Covers,Mode.top]; omega,?_⟩
    simp only [write,start,holds_append,holds_cons,holds_nil,word_iff,E.eval,Makoto.Seq.len,
      size,hi,p.lo,p.cursor,Word,and_true,true_and]
    have eq : ρ.lists (s.slot+2) = V2.list_set (ρ.lists s.root) i 0 := by
      rw [p.root,p.arrays]
      simp [modelLists]
    exact ⟨by omega,small,by omega,eq⟩
  | slice hi pos =>
    simp only [bounds,valid_cons,valid_nil,and_true,Row.valid,row,holds_append,part,
      E.eval,Makoto.Seq.len] at good
    obtain ⟨a,b,c⟩ := good
    have lo : ρ.ints s.index ≤ (hi : Int) := a ρ h
    have up : (hi : Int) ≤ (ρ.lists s.root).length := b ρ h
    rw [p.cursor] at lo
    have rhs : ρ.ints (s.slot+1) = ↑hi := p.hi
    have endsOK : Holds ρ (s.ends hi) := by
      rw [slots]
      simp only [Slots,rhs,p.lo,p.cursor,Word,true_and]
      omega
    have len := part_length endsOK
    rw [p.cursor,Int.toNat_natCast] at len
    have nonempty := c ρ ⟨h,endsOK⟩
    rw [len] at nonempty
    change (↑(hi-i) : Int) > (↑(0:Nat) : Int) at nonempty
    rw [p.lo,rhs] at len
    have reply : ρ.lists (s.slot+2) = zeros (hi-i) := by rw [p.arrays]; simp [modelLists]
    have saved : ρ.lists (s.slot+3) = V2.list_splice (ρ.lists s.root) i hi (zeros (hi-i)) := by
      rw [p.root,p.arrays]
      simp [modelLists]
    refine ⟨by simp only [Mode.Covers,Mode.top]; omega,?_⟩
    rw [write,holds_append]
    refine ⟨endsOK,?_⟩
    simp only [holds_cons,holds_nil,slice_iff,part,E.eval,Makoto.Seq.len,reply,
      p.lo,rhs,saved,and_true]
    refine ⟨⟨?_,zero_bytes _⟩,?_,?_⟩
    · simp only [Word,zeros,List.length_replicate]
      omega
    · rw [len,zeros,List.length_replicate]
    · rw [zeros,List.length_replicate]
      change (↑(hi-i) : Int) = ↑hi - ↑i
      omega

end Makoto.S1.Dynamic
