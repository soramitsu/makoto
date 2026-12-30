import HostHeapAcyclicFrame

/-! Every running transition decreases the checked bound, including an
    empty-block pop. This holds for either Core cursor and any data engine. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S V E : Type} {p : Schema.Program} {cur : Cursor C}
    {m : Engine S V E} {f : Func} {n i : Nat} {b : Budget} {a : Advice}
    {c z : Raw.Config C} {s t : S}

theorem decreases (ok : Covered p cur c n)
    (go : (Raw.step cur p b a c).status = .running) :
    ∃ k < n, Covered p cur (Raw.step cur p b a c).state k := by
  obtain ⟨i,j,live,stack,rfl⟩ := ok
  unfold Raw.step at go ⊢
  generalize top : c.live.stack = ks at live go ⊢
  cases live with
  | nil => contradiction
  | @block x tail k d paid rest =>
    simp only [Raw.dispatch] at go ⊢
    have view := cur.current x
    cases found : cur.fetch x with
    | none =>
      rw [found] at view
      cases eq : cur.rest x with
      | cons => rw [eq] at view; contradiction
      | nil =>
        rw [eq] at paid
        cases paid with
        | stop pos =>
          exact ⟨d+j,by omega,_,_,rest,stack,rfl⟩
    | some pair =>
      rcases pair with ⟨stmt,y⟩
      rw [found] at view
      have eq : cur.rest x = stmt :: cur.rest y := by
        cases at' : cur.rest x <;> rw [at'] at view <;> cases view
        rfl
      rw [eq] at paid
      cases paid with
      | @cons _ _ _ kept sub advance suffix nested cap =>
        simp only [found,Raw.fetch] at go ⊢
        split at go
        · contradiction
        rename_i unlocked
        rw [if_neg unlocked]
        split at go
        · contradiction
        rename_i enough
        rw [if_neg enough]
        let mid : Raw.Config C :=
          {c with live := {c.live with stack := .block y::tail,waited := false},ticks := c.ticks+1}
        have current : Pending p cur mid.live.stack (kept+d) := .block suffix rest
        have saved : Suspended p cur mid.saved j := stack
        obtain ⟨r,fits,small⟩ := action current saved (planned advance nested a) (b := b) go
        exact ⟨r,by omega,fits⟩

theorem shorter (run : Full.Live cur m p f b i c s z t) (ok : Covered p cur c n) :
    i ≤ n := by
  induction run generalizing n with
  | here => exact Nat.zero_le _
  | more go _ ih =>
    obtain ⟨k,lt,cost⟩ := decreases ok go.2.2.1
    have := ih cost
    omega

theorem bounded {fid : Nat} {code : Block} {d : Nat} (check : cost p d code = some n)
    (run : Full.Live cur m p f b i ⟨Raw.start cur fid code,[],0⟩ s z t) : i ≤ n :=
  shorter run ⟨n,0,initial (rated check),.nil,rfl⟩

#print axioms decreases
#print axioms shorter
#print axioms bounded
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
