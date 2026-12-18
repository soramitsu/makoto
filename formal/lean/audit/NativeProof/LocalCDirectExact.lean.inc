import LocalCDirectBlock

/-!
For a fixed schedule, stdio policy and initial state, an evaluation tree
is deterministic. This lets us quantify over every completed evaluation
in both directions, including equality of the full final byte maps.
The original lookup tree needs neither the input byte map nor a clock
or comparator supplied by the observer.
-/
namespace NativeProof.LocalCLookup
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Files Policy Eval Event Tree Inserts Ready matchesFiles chain)
open LocalCGuardLog (Lookup Difference)
open LocalCTransferLog (Clock)
open LocalCLookupIO (seq)

theorem unique {α : Type} {p : Policy} {code : Tree α} {m t u : Memory} {f g h : Files}
    {x y : α} {es ns : List Event} (left : Eval p code m f x t g es)
    (right : Eval p code m f y u h ns) : x = y ∧ t = u ∧ g = h ∧ es = ns := by
  induction left generalizing y u h ns with
  | done => cases right; exact ⟨rfl,rfl,rfl,rfl⟩
  | access got _ ih =>
    cases right with
    | access got' next =>
      cases Option.some.inj (got.symm.trans got')
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl,rfl⟩
  | probe got _ ih =>
    cases right with
    | probe got' next =>
      cases Option.some.inj (got.symm.trans got')
      exact ih next
  | send got _ ih =>
    cases right with
    | send got' next =>
      have eq := Option.some.inj (got.symm.trans got')
      cases eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl,rfl⟩
  | forward got _ ih =>
    cases right with
    | forward got' next =>
      cases got.symm.trans got'
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl,rfl⟩
  | log got _ ih =>
    cases right with
    | log got' next =>
      cases got.symm.trans got'
      exact ih next

def walk (v : Visible) (s : LocalCSearch.Slots) (order : Nat → LocalCSearch.Order) :
    Nat → LocalCSearch.Code
  | 0 => LocalCSearch.test v s (order 0) .stop
  | n+1 =>
    LocalCSearch.test v s (order (n+1))
      (chain (LocalCSearch.step s (walk v s order n)) (LocalCSearch.plain v (order (n+1)) s))

theorem walk_eq (v : Visible) (s : LocalCSearch.Slots) (r : LocalCSearch.Config) (n : Nat) :
    LocalCSearch.loop v r s false n = walk v s r.schedule n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LocalCSearch.loop, walk, ih]; rfl

def program (v : Visible) (x : Locals) (o : Schedule) :=
  seq (LocalCHash.retained v x.hash x.storage (LocalCHash.project o.initial))
    (seq (.access (LocalCHash.write x.index 0) (fun _ => walk v x.scan o.scan 8))
      (LocalCBucketEnd.segment v o.final ⟨x.loc,x.insert,0⟩ (.done ())))

-- No result assignment reads the stored owner address as a
-- constant. The C field expressions first load the current pointer.
theorem segment_eq (v : Visible) (o : LocalCBucketEnd.Order) (x : Locals) (ptr : Nat)
    (k : LocalCSearch.Code) :
    LocalCBucketEnd.segment v o ⟨x.loc,x.insert,ptr⟩ k =
    LocalCBucketEnd.segment v o ⟨x.loc,x.insert,0⟩ k := by
  simp only [LocalCBucketEnd.segment,LocalCBucketEnd.hitTest,LocalCBucketEnd.growth,
    LocalCBucketEnd.growTest,LocalCBucketEnd.capacity,LocalCBucketEnd.check,LocalCBucketEnd.region]

theorem projection (v : Visible) (m : Memory) (x : Locals) (o : Schedule)
    (c : Clock) (delta : Difference) : original v m x o c delta = program v x o := by
  unfold original LocalCSearch.search Locals.exit
  rw [walk_eq, segment_eq]
  rfl

variable {v : Visible} {m : Memory} {x : Locals} {insert : Nat}
  {c : Clock} {delta : Difference} {f g : Files}

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

theorem everyEvaluation (p : Policy) (o : Schedule) (io : matchesFiles f g) (ok : Lookup c true)
    (fresh : c.row = 1 → g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (env : Entry v m x) (post : Tail v m x insert) (room : Room m x insert) :
    let raw := program v x o
    let measured := observed v m x o c delta
    LocalCSearchText.Source ∧ Inserts v raw measured ∧ Ready p measured m g ∧
    (∀ t h es, Eval p raw m f () t h es → h = f ∧
      ∃ out, matchesFiles f out ∧ Eval p measured m g () t out es) ∧
    (∀ t out es, Eval p measured m g () t out es → matchesFiles f out ∧
      Eval p raw m f () t f es) := by
  obtain ⟨text,added,ready,_,u,files,ns,_,same,_,raw,observed⟩ :=
    checked p o io ok fresh different env post room
  rw [projection] at added raw
  refine ⟨text,added,ready,?_,?_⟩
  · intro t h es ran
    obtain ⟨_,rfl,rfl,rfl⟩ := unique raw ran
    exact ⟨rfl,_,same,observed⟩
  · intro t out es ran
    obtain ⟨_,rfl,rfl,rfl⟩ := unique observed ran
    exact ⟨same,raw⟩

run_cmd do
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``walk_eq
  checkNativeProofAxioms ``segment_eq
  checkNativeProofAxioms ``projection
  checkNativeProofAxioms ``everyEvaluation

end NativeProof.LocalCLookup
