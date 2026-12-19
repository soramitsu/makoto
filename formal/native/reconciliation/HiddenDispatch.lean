import HiddenDispatchData

/-!
Check the gated dispatch edges of the projected Sail model.

The projected masks are bit planes. Column i is the necessary literal
test for edge i of the gated graph, followed by the tests for 65 retained
edges from the ordinary graph. The three non-A64 calls have an encoding
test instead. Parallel evaluation of the 2,815 columns computes the
intersection of rejection sets over the 971 observed instruction sites.
No proof assumes that the first applicable clause wins.

The projection of the guards and call graph from C, the encoding input,
the fetched words, and the correspondence of the instruction semantics
to the model remain external obligations.
-/
namespace NiuePay.HiddenDispatch
open SegmentReplay HiddenState
open HiddenClosure (Edge Ref Origin slot)
open HiddenRegisters (sites)
open HiddenGraph (root gated ordinary)
open HiddenDispatchData (modeEdges retainedEdges planes)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096

abbrev Plane := Nat × Nat

/-- Extract the conventional mask and literal from their bit planes.
The first list element describes the low bit of the instruction. -/
def gather (i : Nat) (column : Plane → Nat) : List Plane → Nat
  | [] => 0
  | p :: ps =>
    (if (column p).testBit i then 1 else 0) ||| (gather i column ps <<< 1)

def conflicts : List Plane → Nat → Nat
  | [], _ => 0
  | (m,x) :: ps, w =>
    ((if w.testBit 0 then m else 0) ^^^ x) ||| conflicts ps (w >>> 1)

private theorem first (i : Nat) (f : Plane → Nat) (p : Plane) (ps : List Plane) :
    (gather i f (p::ps)).testBit 0 = (f p).testBit i := by
  rw [gather,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases (f p).testBit i <;> rfl

private theorem later (i k : Nat) (f : Plane → Nat) (p : Plane) (ps : List Plane) :
    (gather i f (p::ps)).testBit (k+1) = (gather i f ps).testBit k := by
  rw [gather,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases (f p).testBit i <;> simp [Nat.testBit_succ]

private theorem low (m x w i : Nat) :
    (((if w.testBit 0 then m else 0) ^^^ x).testBit i = false) ↔
      (w.testBit 0 && m.testBit i) = x.testBit i := by
  rw [Nat.testBit_xor]
  cases w.testBit 0 <;> cases hm : m.testBit i <;> cases hx : x.testBit i <;>
    simp [hm]

theorem matchBits (i w : Nat) (ps : List Plane) :
    (conflicts ps w).testBit i = false ↔
      w &&& gather i Prod.fst ps = gather i Prod.snd ps := by
  induction ps generalizing w with
  | nil => simp [conflicts,gather]
  | cons p ps ih =>
    obtain ⟨m,x⟩ := p
    rw [conflicts,Nat.testBit_or,Bool.or_eq_false_iff,low,ih]
    constructor
    · rintro ⟨head,tail⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases k with
      | zero => rw [first,first]; exact head
      | succ k =>
        rw [later,later]
        have eq := congrArg (fun n => Nat.testBit n k) tail
        dsimp only at eq
        rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm 1] at eq
        exact eq
    · intro eq
      constructor
      · have h := congrArg (fun n => Nat.testBit n 0) eq
        dsimp only at h
        rw [Nat.testBit_and,first,first] at h
        exact h
      · apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm 1]
        have h := congrArg (fun n => Nat.testBit n (k+1)) eq
        dsimp only at h
        rw [Nat.testBit_and,later,later] at h
        exact h

def modeMask := modeEdges.foldr (fun i accum => 2^i ||| accum) 0

def denied : List (Nat × Nat) → Nat
  | [] => 2^2815-1
  | (_,w)::xs => (modeMask ||| conflicts planes w) &&& denied xs

/-- On this finite input all and only the first 2,750 columns are
impossible at every listed site. The remaining columns need a match
somewhere, without requiring that the decoder chooses that match. -/
theorem bitmap : denied sites = 2^2750-1 := by decide +kernel

theorem modeBit (i : Nat) : modeMask.testBit i = true ↔ i ∈ modeEdges := by
  unfold modeMask
  generalize modeEdges = xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih]
    simp [eq_comm]

def Literal (i w : Nat) : Prop :=
  w &&& gather i Prod.fst planes = gather i Prod.snd planes

def Enabled (a64 : Bool) (w i : Nat) : Prop :=
  if i ∈ modeEdges then a64 = false else a64 = true ∧ Literal i w

theorem deniedBit (i : Nat) (hi : i < 2815) (xs : List (Nat × Nat)) :
    (denied xs).testBit i = true ↔ ∀ pair ∈ xs, ¬Enabled true pair.2 i := by
  induction xs with
  | nil => rw [denied,Nat.testBit_two_pow_sub_one]; simp [hi]
  | cons pair xs ih =>
    obtain ⟨pc,w⟩ := pair
    rw [denied,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true_iff,Bool.or_eq_true,
        modeBit,ih,List.forall_mem_cons]
    have mismatch : (conflicts planes w).testBit i = true ↔ ¬ Literal i w := by
      rw [Literal,← matchBits]
      simp
    rw [mismatch]
    by_cases h : i ∈ modeEdges <;> simp [Enabled,h]


theorem layout :
    planes.length = 32 ∧ modeEdges = [2747,2748,2749] ∧
    retainedEdges.length = 65 ∧ retainedEdges.Pairwise (· < ·) ∧
    retainedEdges.all (fun i => decide (i < 96909)) = true ∧
    gated[10] >>> (32*190) = 0 := by decide +kernel

theorem impossible {i pc w : Nat} (cut : i < 2750) (site : (pc,w) ∈ sites) :
    ¬Enabled true w i := by
  have proof : (denied sites).testBit i = true := by
    rw [bitmap,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true cut
  exact (deniedBit i (by omega) sites).mp proof (pc,w) site

theorem noClause {i pc w : Nat} (cut : i < 2747) (site : (pc,w) ∈ sites) :
    w &&& gather i Prod.fst planes ≠ gather i Prod.snd planes := by
  have ordinaryClause : i ∉ modeEdges := by
    rw [layout.2.1]
    simp
    omega
  intro matchWord
  apply impossible (Nat.lt_trans cut (show 2747 < 2750 by decide)) site
  rw [Enabled,if_neg ordinaryClause]
  exact ⟨rfl,matchWord⟩

theorem possible {i : Nat} (lo : 2750 ≤ i) (hi : i < 2815) :
    ∃ pair ∈ sites, Enabled true pair.2 i := by
  apply Classical.byContradiction
  intro none
  have proof := (deniedBit i hi sites).mpr (fun p h hit => none ⟨p,h,hit⟩)
  rw [bitmap,Nat.testBit_two_pow_sub_one] at proof
  exact Nat.not_lt.mpr lo (of_decide_eq_true proof)

/-- Linear index of a caller/callee pair in the packed 256-edge blocks. -/
def Indexed (blocks : List Nat) (u v idx : Nat) : Prop :=
  ∃ j, ∃ h : j < blocks.length, ∃ i, i < 256 ∧ idx = 256*j+i ∧
    slot blocks[j] (32*i) = u ∧ slot blocks[j] (32*i+16) = v

theorem edge {blocks : List Nat} {u v idx : Nat} (atIndex : Indexed blocks u v idx) :
    Edge blocks u v := by
  obtain ⟨j,h,i,hi,_,src,dst⟩ := atIndex
  exact ⟨blocks[j],List.getElem_mem h,i,hi,src,dst⟩

/-- Every gated edge with a nonzero caller has a guard column. The unused
lanes of the last block have zero caller and callee. -/
theorem represented {u v : Nat} (h : Edge gated u v) (real : u ≠ 0) :
    ∃ idx, idx < 2750 ∧ Indexed gated u v idx := by
  obtain ⟨w,mem,i,hi,src,dst⟩ := h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  refine ⟨256*j+i,?_,j,hj,i,hi,rfl,src,dst⟩
  have bound : j < 11 := Nat.lt_of_lt_of_eq hj HiddenClosure.rootBits.2.2.2.2
  by_cases limit : 256*j+i < 2750
  · exact limit
  have last : j = 10 := by omega
  subst j
  apply False.elim
  apply real
  rw [← src,slot,show 32*i = 32*190 + (32*i - 32*190) by omega,Nat.shiftRight_add,
      layout.2.2.2.2.2,Nat.zero_shiftRight]

def Gated (a64 : Bool) (word u v : Nat) : Prop :=
  ∃ i, i < 2750 ∧ Indexed gated u v i ∧ Enabled a64 word i

theorem inactive {pc w u v : Nat} (site : (pc,w) ∈ sites) : ¬Gated true w u v := by
  rintro ⟨i,hi,_,ok⟩
  exact impossible hi site ok


/-- A register reference and its call path. A guarded call needs the
necessary literal test of that exact edge, or a non-A64 encoding. The
other graph edges remain unconstrained even when they carry a guard. -/
inductive Source (a64 : Bool) (word r : Nat) : Nat → Prop
  | here {u} : Ref u r → Source a64 word r u
  | down {u v} : (Edge ordinary u v ∨ Gated a64 word u v) →
      Source a64 word r v → Source a64 word r u

theorem unrestricted {a64 : Bool} {w r u : Nat} (h : Source a64 w r u) :
    Origin true r u := by
  induction h with
  | here ref => exact .here ref
  | down call _ ih =>
    rcases call with ordinaryCall | ⟨_,_,atIndex,_⟩
    · exact .down (.inl ordinaryCall) ih
    · exact .down (.inr ⟨rfl,edge atIndex⟩) ih

theorem ungated {pc w r u : Nat} (site : (pc,w) ∈ sites) (h : Source true w r u) :
    Origin false r u := by
  induction h with
  | here ref => exact .here ref
  | down call _ ih =>
    cases call with
    | inl ordinaryCall => exact .down (.inl ordinaryCall) ih
    | inr cut => exact (inactive site cut).elim

def mentions (a64 : Bool) (w : Nat) : Mask
  | .reg r => Source a64 w r root
  | _ => True

theorem mention {pc w : Nat} {k : Cell} (site : (pc,w) ∈ sites) (h : mentions true w k) :
    HiddenClosure.mentioned false k := by
  cases k with
  | reg r => exact ungated (r := r) (u := root) site h
  | _ => trivial

theorem bounded {pc w : Nat} {p : Code} (site : (pc,w) ∈ sites)
    (h : Bounded (mentions true w) p) : Bounded (HiddenClosure.mentioned false) p := by
  induction p with
  | done | fault => trivial
  | ask k next ih => exact ⟨mention site h.1, fun v => ih v (h.2 v)⟩
  | put k args f next ih =>
    exact ⟨mention site h.1,fun _ mem => mention site (h.2.1 _ mem),ih h.2.2⟩

variable {S : Type} {m : Machine S} {d : Decoder S} {mode : S → Bool} {s a : S} {n : Nat}

/-- For a decoder specialized to A64, this stronger condition covers
all adaptive continuations, including branches absent from the trace. -/
def Static (d : Decoder S) : Prop :=
  ∀ v w, HiddenSupport.fetch v = some w → Bounded (mentions true w) (d.code v)

theorem effects (h : Static d) : HiddenClosure.Effects d false HiddenSupport.selected := by
  intro v selected
  obtain ⟨w,eq,site⟩ := selected
  exact bounded site (h v w eq)

theorem dispatch (h : Static d) :
    Dispatch d HiddenRegisters.count HiddenRegisters.mask HiddenSupport.selected :=
  HiddenClosure.dispatch (effects h)

/-- An execution-dependent attribution condition on the unary decoder.
All register reads, assignments and their dependencies must have a path
from the model step root, satisfying any necessary guards on the path.
The argument 'mode' is true for A64. It may depend on hidden cells. -/
def Direct (m : Machine S) (d : Decoder S) (mode : S → Bool) : Prop :=
  ∀ u w, HiddenSupport.fetch (m.view u) = some w →
    ∀ e ∈ actions m d u, within (mentions (mode u) w) e

/-- Trace-local attribution for only the steps actually started,
including a final fault when present. -/
def DirectOn (m : Machine S) (d : Decoder S) (mode : S → Bool) (s : S) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ u, run m i s = some u →
    ∀ w, HiddenSupport.fetch (m.view u) = some w →
      ∀ e ∈ actions m d u, within (mentions (mode u) w) e

def A64 (m : Machine S) (mode : S → Bool) (s : S) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ u, run m i s = some u → mode u = true

private theorem allowed {pc w : Nat} {k : Cell}
    (site : (pc,w) ∈ sites) (used : mentions true w k) :
    covers HiddenRegisters.support k := by
  cases k with
  | reg r => exact HiddenClosure.support (ungated (r := r) (u := root) site used) .first
  | _ => trivial

theorem scopeOn (direct : DirectOn m d mode s n) (isa : A64 m mode s n)
    (paths : Visits m s n HiddenSupport.selected) :
    InScope HiddenRegisters.count HiddenRegisters.mask (history m d n s) := by
  induction n generalizing s with
  | zero => intro e he; cases he
  | succ n ih =>
    intro e member
    rw [history] at member
    rcases List.mem_append.mp member with h | h
    · obtain ⟨w,eq,site⟩ := paths 0 (Nat.zero_lt_succ n) s rfl
      have uses := direct 0 (Nat.zero_lt_succ n) s rfl w eq e h
      rw [isa 0 (Nat.zero_lt_succ n) s rfl] at uses
      cases e with
      | demand k => exact allowed (k := k) site uses
      | assign k args => exact ⟨allowed site uses.1,fun _ mem => allowed site (uses.2 _ mem)⟩
    cases next : m.step s with
    | none => rw [next] at h; cases h
    | some t =>
      rw [next] at h
      have forward : ∀ j u, run m j t = some u → run m (j+1) s = some u := by
        intro j u reached
        rw [run,next]
        exact reached
      exact ih
        (fun j hj u reached => direct (j+1) (Nat.succ_lt_succ hj) u (forward j u reached))
        (fun j hj u reached => isa (j+1) (Nat.succ_lt_succ hj) u (forward j u reached))
        (fun j hj u reached => paths (j+1) (Nat.succ_lt_succ hj) u (forward j u reached)) e h

theorem scope (direct : Direct m d mode) (isa : A64 m mode s n)
    (paths : Visits m s n HiddenSupport.selected) :
    InScope HiddenRegisters.count HiddenRegisters.mask (history m d n s) :=
  scopeOn (fun _ _ u _ => direct u) isa paths

/-- Only the reference trajectory needs A64 mode or a fetch certificate.
The alternative is allowed to differ on all 861 excluded registers at once. -/
theorem restrictedOn (faithful : Faithful m d) (direct : DirectOn m d mode s n)
    (isa : A64 m mode s n) (paths : Visits m s n HiddenSupport.selected)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    HiddenSupport.Independent m d s a n HiddenRegisters.excluded ∧
      Visits m a n HiddenSupport.selected := by
  have closed := scopeOn direct isa paths
  obtain ⟨logs,runs⟩ := registers faithful same closed change
  have other : InScope HiddenRegisters.count HiddenRegisters.mask (history m d n a) := logs ▸ closed
  refine ⟨⟨logs,runs,fun _ hi _ => unmodified faithful closed hi,
    fun _ hi _ => unmodified faithful other hi⟩,?_⟩
  intro i hi u reached
  have eq := runs i (Nat.le_of_lt hi)
  rw [reached,Option.map_some] at eq
  cases hit : run m i s with
  | none => rw [hit] at eq; cases eq
  | some v =>
    rw [hit,Option.map_some] at eq
    rw [← Option.some.inj eq]
    exact paths i hi v hit

theorem restricted (faithful : Faithful m d) (direct : Direct m d mode)
    (isa : A64 m mode s n) (paths : Visits m s n HiddenSupport.selected)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    HiddenSupport.Independent m d s a n HiddenRegisters.excluded ∧
      Visits m a n HiddenSupport.selected :=
  restrictedOn faithful (fun _ _ u _ => direct u) isa paths same change

theorem publication {fixed : SegmentRetail.Bytes} {t : S}
    (faithful : Faithful m d) (direct : Direct m d mode)
    (isa : A64 m mode s 20069979) (paths : Visits m s 20069979 HiddenSupport.selected)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a))
    (reference : run m 20069979 s = some t) (final : m.view t = SegmentRetail.point fixed 33) :
    ∃ b, run m 20069979 a = some b ∧ m.view b = m.view t ∧
      ∀ p, SegmentRetail.onResult p → (m.view b).mem p =
        some (SegmentRetail.octet SegmentRetail.output (p.toNat-0x330000fa0)) := by
  have result := restricted faithful direct isa paths same change
  have eq := result.1.steps _ (Nat.le_refl _)
  rw [reference,Option.map_some] at eq
  cases hit : run m 20069979 a with
  | none => rw [hit] at eq; cases eq
  | some b =>
    rw [hit,Option.map_some] at eq
    have done := (Option.some.inj eq).symm
    refine ⟨b,rfl,done,?_⟩
    rw [done,final]
    exact SegmentRetail.published fixed

/-- A non-A64 mode reopens an encoding gate. A different word reopens
the first cut decoder clause. Flipping bit zero there prevents a match
while flipping bit five is harmless because the mask ignores it. -/
theorem controls :
    Enabled false 0 2747 ∧ ¬Enabled true 0 2747 ∧
    Enabled true 0xd503219f 0 ∧ ¬Enabled true 0xd503219e 0 ∧
    Enabled true 0xd50321bf 0 := by
  unfold Enabled Literal
  decide +kernel

#print axioms matchBits
#print axioms bitmap
#print axioms modeBit
#print axioms deniedBit
#print axioms layout
#print axioms impossible
#print axioms noClause
#print axioms possible
#print axioms edge
#print axioms represented
#print axioms inactive
#print axioms unrestricted
#print axioms ungated
#print axioms mention
#print axioms bounded
#print axioms effects
#print axioms dispatch
#print axioms scopeOn
#print axioms scope
#print axioms restrictedOn
#print axioms restricted
#print axioms publication
#print axioms controls
end NiuePay.HiddenDispatch
