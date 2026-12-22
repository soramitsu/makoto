import ForestPostModels

/-! Validate every declared result length in order. Recursive returns
obtain their widths from the types of the returned arrays, independently
of recursive contract assumptions. At a cut, only the written roots have
fresh binders. Remaining roots still refer to their entry values. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts)

variable {q : Shape} {ns js : List Nat} {l v u site : Nat} {vs : Vars} {hs : Facts}
  {rs : Nat → Nat} {ρ : Env} {p : Piece}

theorem posts_iff (roots : ∀ item ∈ q.posts, item.1 < q.sizes.length)
    (model : ∃ τ, Holds τ hs) (lengths : ∀ τ, Holds τ hs → Lengths τ q.sizes rs) :
    Valid (posts q.posts site rs vs hs) ↔ q.PostsOK := by
  constructor
  · rintro valid item mem
    have found : item ∈ q.posts.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact mem
    obtain ⟨⟨post,j⟩,atJ,eq⟩ := List.mem_map.mp found
    change post = item at eq
    subst post
    obtain ⟨τ,h⟩ := model
    have proof := valid _ (List.mem_map_of_mem atJ) τ h
    exact (lengths τ h item.1 (roots item mem)).symm.trans (Cross.length_iff.mp proof)
  · intro ok r m τ h
    obtain ⟨⟨item,j⟩,atJ,rfl⟩ := List.mem_map.mp m
    have found : item ∈ q.posts := by
      rw [← List.zipIdx_map_fst 0 q.posts]
      exact List.mem_map_of_mem (f := Prod.fst) atJ
    exact Cross.length_iff.mpr ((lengths τ h _ (roots item found)).trans (ok _ found))

theorem loop_exit_lengths (h : Holds ρ (loopExit ns l v js)) :
    Lengths ρ ns (loop ns.length js).root := by
  obtain ⟨init,cut⟩ := holds_append.mp (holds_append.mp h).1
  intro j hj
  simp only [loop]
  split
  · exact (cut_arrays_iff.mp cut j (by assumption)).1
  exact (init_iff.mp init).1.lengths j hj

theorem reply_lengths (h : Holds ρ (replyFacts q rs u)) :
    Lengths ρ q.sizes (fun j => u+q.sizes.length+j) := by
  obtain ⟨hyp,back⟩ := holds_append.mp h
  have returned := (holds_append.mp hyp).1
  intro j lt
  have mem := List.mem_range.mpr lt
  have typed := Cross.array_ok.mp
    (returned (Cross.array (u+j) (size q.sizes j))
      (List.mem_flatMap.mpr ⟨j,mem,List.mem_cons_self⟩))
  have same : ρ.lists (u+q.sizes.length+j) = ρ.lists (u+j) :=
    back _ (List.mem_map_of_mem mem)
  rw [same]
  exact typed.1

theorem rec_exit_lengths (h : Holds ρ (recExit q l p)) :
    Lengths ρ q.sizes (fun j => p.next.base+q.sizes.length+q.sizes.length+j) := by
  obtain ⟨start,join⟩ := holds_append.mp h
  have init := entry_iff.mp (holds_append.mp start).1
  obtain ⟨taken,arms⟩ := rec_join_iff.mp join
  intro j hj
  cases flag : ρ.flags (q.sizes.length+2) with
  | false =>
    rw [(arms j hj).2 flag]
    exact init.lengths j hj
  | true =>
    rw [(arms j hj).1 flag]
    exact reply_lengths (holds_append.mp (taken flag)).2 j hj

theorem Shape.exit_iff (b : q.Bounded) (roots : ∀ item ∈ q.posts, item.1 < q.sizes.length) :
    Valid q.exit ↔ q.PostsOK := by
  have limit := b.2.1
  unfold exit
  cases form : q.form <;> rw [form] at limit
  case straight l =>
    apply posts_iff roots (straight_exit b.2.2.2.2 limit)
    intro τ h
    obtain ⟨pre,run⟩ := holds_append.mp h
    exact Code.lengths (s := start q.sizes.length) (entry_iff.mp pre).lengths run
  case loop l v =>
    exact posts_iff roots (loop_exit v _ limit) (fun _ h => loop_exit_lengths h)
  case recur l =>
    exact posts_iff roots (rec_exit q l _) (fun _ h => rec_exit_lengths h)

end Makoto.S1.Forest
