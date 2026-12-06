import SpanHeap
import Lean
namespace Norito.Release.TextAssignResult
open SpanHeap Makoto.Seq MakotoPkg.m_text MakotoPkg.m_simdutf8

SIGNED_POST

/-- The two descriptor words and the stored Text length have little-endian ARM64 layout. -/
def word (h : Heap) (p : Nat) : W :=
  h (p+7) ++ h (p+6) ++ h (p+5) ++ h (p+4) ++ h (p+3) ++ h (p+2) ++ h (p+1) ++ h p
def octet (n : W) (i : Nat) : Byte := n.extractLsb' (8*i) 8
def loadText (h : Heap) (dst : W) : T_Text :=
  ⟨view h dst 65535, (word h (dst.toNat+65536)).toNat⟩

def store (h : Heap) (p : Nat) (n : W) := put h p 8 (octet n)

theorem readStore (h : Heap) (p : Nat) (n : W) : word (store h p n) p = n := by
  simp [word,store,put,octet]
  bv_decide

/-- The returning memcpy reads the validated slice, then STR X20 writes used. -/
def written (h : Heap) (src dst n : W) :=
  store (put h dst.toNat n.toNat (fun i => h (src.toNat+i))) (dst.toNat+MACHINE_OFFSET) n

theorem copiedPrefix (h : Heap) (src dst n : W) (small : n.toNat≤65535) :
    subrange (view (written h src dst n) dst 65535) 0 n.toNat = view h src n := by
  have count := len_subrange (view (written h src dst n) dst 65535) (a:=0) (b:=n.toNat)
    (by decide) (by omega) (by rw [size];change (n.toNat:Int)≤65535;omega)
  apply Makoto.Seq.ext (by rw [count,size];omega)
  intro i lo hi
  rw [count] at hi
  rw [get_subrange _ (by decide) lo (by omega),Int.zero_add,← Int.toNat_of_nonneg lo,
      observed _ _ _ _ (by change i.toNat<65535;omega),observed _ _ _ _ (by omega)]
  simp [written,store,put,show ¬dst.toNat+65536≤dst.toNat+i.toNat by omega,show i.toNat<n.toNat by omega]

theorem preserved (h : Heap) (src dst n : W) (p : Nat)
    (outside : ¬(dst.toNat≤p ∧ p<dst.toNat+n.toNat) ∧ ¬(dst.toNat+65536≤p ∧ p<dst.toNat+65544)) :
    written h src dst n p=h p := by simp [written,store,put,outside.1,outside.2]

theorem language (xs : List Byte) :
    sf_accepts (Utf8Pack.source xs) 0 (len (Utf8Pack.source xs)) ↔
      Makoto.Utf8.scalar 0 128 192 ((Utf8Pack.span xs 0 xs.length).map Fin.val) := by
  have walk := Utf8Complete.sourceLanguage xs 0 xs.length (by omega) (by omega)
  simp only [Nat.sub_zero] at walk
  simpa [sf_accepts,Utf8Pack.len] using walk

theorem ascii (xs : List Byte)
    (clear : ∀ i : Int, 0≤i ∧ i<len (Utf8Pack.source xs) → get (Utf8Pack.source xs) i<128) :
    sf_accepts (Utf8Pack.source xs) 0 (len (Utf8Pack.source xs)) := by
  apply (language xs).mpr
  let bs := (Utf8Pack.span xs 0 xs.length).map Fin.val
  have low : ∀ b ∈ bs, b<128 := by
    intro b mem
    simp [bs,Utf8Pack.span] at mem
    obtain ⟨j,bound,rfl⟩ := mem
    have bit := clear (j : Int) (by rw [Utf8Pack.len];omega)
    rw [Utf8Pack.atSource] at bit
    exact_mod_cast bit
  simpa using (Makoto.Utf8.ascii_prefix bs [] low).mpr rfl

theorem pairLanguage (x y : Nat) :
    Makoto.Utf8.scalar 0 128 192 [x,y] ↔
      (x<128 ∧ y<128) ∨ ((194≤x ∧ x≤223) ∧ 128≤y ∧ y≤191) := by
  simp only [Makoto.Utf8.scalar,Makoto.Utf8.tailCount,Makoto.Utf8.lower,Makoto.Utf8.upper]
  repeat' first | contradiction | split | omega

theorem pair (xs : List Byte) (two : len (Utf8Pack.source xs)=2) :
    sf_accepts (Utf8Pack.source xs) 0 (len (Utf8Pack.source xs)) ↔
        (get (Utf8Pack.source xs) 0<128 ∧ get (Utf8Pack.source xs) 1<128) ∨
        ((194≤get (Utf8Pack.source xs) 0 ∧ get (Utf8Pack.source xs) 0≤223) ∧
        128≤get (Utf8Pack.source xs) 1 ∧ get (Utf8Pack.source xs) 1≤191) := by
  rw [Utf8Pack.len] at two
  have length : xs.length=2 := by omega
  rw [language,length]
  change Makoto.Utf8.scalar 0 128 192 [(Utf8Pack.read xs 0).toNat,(Utf8Pack.read xs 1).toNat] ↔ _
  have b0 := Utf8Pack.atSource xs 0
  have b1 := Utf8Pack.atSource xs 1
  change get (Utf8Pack.source xs) 0 = _ at b0
  change get (Utf8Pack.source xs) 1 = _ at b1
  rw [pairLanguage,b0,b1]
  omega

/-- The empty and disjoint memcpy branches in the native caller. -/
def copyRoute (src dst n : W) : Prop :=
  n=0 ∨ (dst≠src ∧ n.toNat ≤
    if src.toNat<dst.toNat then (dst.toNat+2^64-src.toNat)%2^64 else (src.toNat+2^64-dst.toNat)%2^64)

theorem disjointCopy (src dst n : W) (size : n.toNat≤65535)
    (apart : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+65544≤src.toNat) : copyRoute src dst n := by
  by_cases empty : n=0
  · exact Or.inl empty
  have positive : 0<n.toNat := by
    have nz : n.toNat≠0 := fun zero => empty (BitVec.eq_of_toNat_eq zero)
    omega
  have s := src.isLt
  have d := dst.isLt
  refine Or.inr ⟨?_,?_⟩
  · intro eq;subst dst;omega
  · split <;> omega

/-- Paths that reach W0. A length above capacity skips the callee. -/
def Execution (h : Heap) (src dst n : W) (ok : Bool) (after : Heap) : Prop :=
  if n.toNat / 2^MACHINE_SHIFT ≠ 0 then ok=false ∧ after=h else
    Utf8Dispatch.Run (Utf8Complete.memory h src n) 0 n.toNat ok ∧
    (ok=true → copyRoute src dst n) ∧ after=(if ok then written h src dst n else h)

theorem existsExecution (h : Heap) (src dst n : W)
    (apart : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+65544≤src.toNat) :
    ∃ ok after, Execution h src dst n ok after := by
  unfold Execution
  split
  · exact ⟨false,h,rfl,rfl⟩
  · rename_i limit
    obtain ⟨v,run⟩ := Utf8Dispatch.total (Utf8Complete.memory h src n) 0 n.toNat
    exact ⟨v,_,run,fun _ => disjointCopy _ _ _ (by omega) apart,rfl⟩

theorem effects (h : Heap) (src dst n : W) (ok : Bool) (after : Heap)
    (run : Execution h src dst n ok after) :
    (ok=true ↔ n.toNat≤65535 ∧ sf_accepts (view h src n) 0 (len (view h src n))) ∧
    after=(if ok then written h src dst n else h) := by
  unfold Execution at run
  split at run
  · rename_i over
    obtain ⟨rfl,rfl⟩ := run
    simp [show ¬n.toNat≤65535 by omega]
  · rename_i limit
    obtain ⟨trace,_,heap⟩ := run
    have result := Utf8Dispatch.returned trace (Utf8Complete.sourceLanguage _)
    refine ⟨?_,heap⟩
    rw [size]
    simp [show n.toNat≤65535 by omega,view]
    exact result

/-- Project the physical slice descriptor in X1 and mutable Text in X0. All four
    postconditions refer to these same bytes, including the full pre-call heap on rejection. -/
theorem verified (h : Heap) (desc dst : W)
    (letSrc : let src := word h desc.toNat; let n := word h (desc.toNat+8)
      desc.toNat+16≤2^64 ∧ src.toNat+n.toNat≤2^64 ∧ dst.toNat+65544≤2^64 ∧
      (src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+65544≤src.toNat) ∧
      (desc.toNat+16≤dst.toNat ∨ dst.toNat+65544≤desc.toNat)) :
    let src := word h desc.toNat
    let n := word h (desc.toNat+8)
    (∃ ok after, Execution h src dst n ok after) ∧
    ∀ ok after, Execution h src dst n ok after →
      signedPost (loadText h dst) (loadText after dst) (view h src n) ok ∧
      (ok=false → after=h) ∧
      (∀ p, ¬(dst.toNat≤p ∧ p<dst.toNat+n.toNat) ∧ ¬(dst.toNat+65536≤p ∧ p<dst.toNat+65544) → after p=h p) := by
  dsimp only
  let src := word h desc.toNat
  let n := word h (desc.toNat+8)
  refine ⟨existsExecution h src dst n letSrc.2.2.2.1,?_⟩
  intro ok after run
  obtain ⟨decision,old⟩ := effects h src dst n ok after run
  have limit : len (view h src n) ≤ 65535 ↔ n.toNat ≤ 65535 := by rw [size];omega
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [limit]; exact decision
  · intro ⟨small,low⟩
    exact decision.mpr ⟨limit.mp small,ascii _ low⟩
  · intro two
    change len (view h src n)=2 at two
    rw [decision]
    have bound := limit.mp (show len (view h src n)≤65535 by omega)
    exact (and_iff_right bound).trans (pair _ two)
  · cases ok
    · simp_all
    · simp only [if_true] at old ⊢
      subst after
      have small := (decision.mp rfl).1
      change (((word (written h src dst n) (dst.toNat+65536)).toNat : Int) = len (view h src n) ∧ _) ∧ _
      have used : word (written h src dst n) (dst.toNat+65536) = n := readStore ..
      simp only [loadText,used,size]
      exact ⟨⟨trivial,by change (n.toNat:Int)≤65535;omega⟩,copiedPrefix _ _ _ _ small⟩
  · intro no; simp [no] at old; exact old
  · intro p outside
    rw [old]; cases ok
    · rfl
    · exact preserved _ _ _ _ _ outside

#print axioms verified
open Lean in
run_cmd do
  let allowed ← collectAxioms ``Utf8Complete.validator
  for ax in ← collectAxioms ``verified do
    unless allowed.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected assignment axiom {ax}"
end Norito.Release.TextAssignResult
