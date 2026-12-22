import BlendNestedLimits

/-! Necessity for a whole signed call tree. Every active branch and cut
receives a model assembled from the entry declarations onwards. No
bounds on intermediate arithmetic, nor any prefix witnesses, are inputs. -/
namespace Makoto.S1.Blend
open Projection Windows
open Forest (Cursor Piece)
open Cross (Vars Facts)
open Nested

variable {q : Shape} {s : Cursor} {i d : Nat} {c : Code}
  {frozen : List Pin} {hist : List Test} {hs : Facts} {vs : Vars} {u : Band}

set_option maxHeartbeats 1800000 in
theorem Code.necessary (bound : q.Bounded) (ord : c.Bounded q.sizes.length q.factors.length)
    (good : Valid ((c.gen q.sizes i d s).emit vs hs))
    (free : c.apart q u frozen hist = true) (le : u.lo ≤ u.hi)
    (pre : Both q frozen hist s i u hs) : c.Accept q u hist := by
  induction c generalizing i u d s vs hs frozen hist with
  | done => trivial
  | call g more ih =>
    obtain ⟨check,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨_,access⟩ := (pre true).one
    obtain ⟨τ,lay,inputs,idx,roots,ready⟩ := access (g.probe u.hi)
    exact ⟨Forest.rows_necessary ord.1 check (ready _ (Nat.le_refl _)) idx inputs.x roots.lengths lay,
      ih (frozen := lock u frozen hist (fun r => g.a.root == r || g.c.root == r)) ord.2 rest free le
        (fun high => (pre high).after _ fun _ _ => single_skip ord.1)⟩
  | loop flag v f body more left right =>
    let a : Cut := ⟨⟨q.sizes,cuts q.sizes.length body,s,flag,v,d⟩,i,f⟩
    let part := body.gen q.sizes (a.r+8) (d+1) a.inside
    obtain ⟨block,rest⟩ := ArrayCall.valid_append.mp good
    change Valid ((a.block part).emit vs hs) at block
    have full := block
    simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at block
    obtain ⟨⟨enter,_⟩,inside⟩ := block
    rw [apart,Bool.and_eq_true] at free
    refine ⟨entry_bound (a := a) rfl bound (pre true) enter,?_,?_⟩
    · intro pos
      have fit := pre.fits (a := a) bound rfl ord.1 ord.2.1 pos full
      exact ⟨fit,left ord.2.2.1 inside free.1 (ordered le)
        (pre.descend (a := a) bound rfl rfl ord.1 ord.2.1 pos le fit)⟩
    exact right ord.2.2.2 rest free.2 le (fun high =>
      (pre high).exit (p := part) (a := a) bound rfl ord.1 rfl)
  | branch r o t y z more left right next =>
    obtain ⟨root,_,lo,hi,byes,bno,bmore⟩ := ord
    simp only [apart,Bool.and_eq_true] at free
    obtain ⟨⟨⟨fresh,fy⟩,fz⟩,fm⟩ := free
    rw [gen] at good
    obtain ⟨checks,fork⟩ := ArrayCall.valid_append.mp good
    obtain ⟨arms,rest⟩ := ArrayCall.valid_append.mp fork
    obtain ⟨yes,no⟩ := ArrayCall.valid_append.mp arms
    have fit : u.hi+o < Forest.size q.sizes r := guard_bound (pre true) root checks
    have safe (high : Bool) : point u high + o < Forest.size q.sizes r := by
      have := (point_mem le high).2
      omega
    have yesOk (ok : allows hist r o t true = true) :=
      left byes yes fy le (fun high => (pre high).arm bound fresh root lo hi (safe high) ok rfl rfl)
    have noOk (ok : allows hist r o t false = true) :=
      right bno no fz le (fun high => (pre high).arm bound fresh root lo hi (safe high) ok rfl rfl)
    refine ⟨fit,yesOk,noOk,next bmore rest fm le ?_⟩
    let read := load s i r o
    let p := y.gen q.sizes i d read.next.enter
    let h := z.gen q.sizes i (d+y.loops) {p.next with root := s.root, base := read.next.base+1}
    let w := z.gen q.sizes i (d+y.loops) {p.next with root := s.root}
    let fork := read.next.join (s.base+2) t (Forest.modified q.sizes.length p.next w.next) p h w
    intro high
    have arrive : Flexible q high (lock u frozen hist (fun j => y.writes j || z.writes j))
        (retain hist (fun j => y.writes j || z.writes j)) fork.next i (point u high)
        (hs ++ (read.seq fork).facts) := by
      apply (pre high).after (p := read.seq fork)
      intro f ag
      refine fork_skip bound root (safe high) (grows (s := read.next.enter))
        (grows (s := {p.next with root := s.root})) ?_ ?_
      · intro eq
        obtain ⟨can,now⟩ := ag.observe (r := r) (o := o) (t := t) eq
        exact skip bound byes (point_mem le high).2 now (yesOk can)
      intro eq
      obtain ⟨can,now⟩ := ag.observe (r := r) (o := o) (t := t) eq
      exact skip bound bno (point_mem le high).2 now (noOk can)
    rw [Piece.seq,← List.append_assoc] at arrive
    exact arrive

theorem Shape.exit_iff (bound : q.Bounded) (safe : q.Safe) : Valid q.exit ↔ q.PostsOK := by
  let f : Forest.Shape := ⟨q.sizes,.straight q.l,.done,q.posts⟩
  apply Forest.posts_iff (q := f) (site := q.piece.next.site) (hs := q.entry ++ q.piece.facts)
    (rs := q.piece.next.root) (vs := inputs q.sizes.length q.factors.length ++ q.piece.vars)
    (Shape.post_roots bound)
  · obtain ⟨_,access⟩ := (first bound true).one
    have hit := access.after (p := q.piece)
      (skip bound bound.2.2.2.2.2.1 (u := ⟨q.low,q.l⟩) (Nat.le_refl _) (hist := [])
        (by simp [Agree]) safe)
    obtain ⟨τ,_,_,_,_,ready⟩ := hit []
    exact ⟨_,ready _ (Nat.le_refl _)⟩
  · intro τ h
    obtain ⟨entry,after⟩ := holds_append.mp h
    exact Code.lengths (s := startCursor q.sizes.length q.factors.length) (entry_info entry).1 after

theorem Shape.iff_apart (bound : q.Bounded) (free : q.Apart = true) :
    Valid q.goals ↔ q.Safe ∧ q.PostsOK := by
  constructor
  · intro valid
    rw [goals,ArrayCall.valid_append,ArrayCall.valid_append] at valid
    obtain ⟨⟨_,good⟩,posts⟩ := valid
    have safe := Code.necessary bound bound.2.2.2.2.2.1 good
      (frozen := []) (hist := []) free bound.2.2.2.1 (first bound)
    exact ⟨safe,(Shape.exit_iff bound safe).mp posts⟩
  exact fun ⟨safe,posts⟩ => Shape.sufficient bound safe posts

theorem Shape.guarded_iff_apart (bound : q.Bounded) (free : q.Apart = true) :
    Valid q.goals ↔ q.Guarded ∧ q.PostsOK := by
  constructor
  · intro valid
    obtain ⟨safe,posts⟩ := (Shape.iff_apart bound free).mp valid
    exact ⟨safe.guarded,posts⟩
  exact fun ⟨safe,posts⟩ => safe.sufficient bound posts

theorem Shape.iff_safe (bound : q.Bounded) (free : q.code.Separated = true) :
    Valid q.goals ↔ q.Safe ∧ q.PostsOK :=
  Shape.iff_apart bound (Code.apart_of_separate (frozen := []) free)

theorem execution_of_apart {bytes : CoreBytes.Bytes} {v : Inventory}
    (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (free : q.Apart = true) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨_,_,read,_⟩ := projected source
  rw [← seen.raw] at valid
  obtain ⟨safe,posts⟩ := (Shape.iff_apart (bounded read) free).mp valid
  exact decoded_execution source seen safe posts

theorem execution_of_valid {bytes : CoreBytes.Bytes} {v : Inventory}
    (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (free : q.code.Separated = true) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p :=
  execution_of_apart source seen (Code.apart_of_separate (frozen := []) free) valid

theorem released_of_valid {bytes : CoreBytes.Bytes} {v : Inventory}
    (source : CoreBytes.Projected bytes decode q) (seen : Matches q v)
    (free : q.code.Separated = true) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,run⟩ := execution_of_valid source seen free valid
  exact run.correct

namespace Controls

-- Endpoints through these four cuts are [7,9], [4,9], [3,10] and
-- [3,13]. The third level must reuse the first parameter. The negative
-- second and positive fourth parameters need zero opposite counters.
private def put : Forest.Call := ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩
private def share : Forest.Call := ⟨⟨1,0,1⟩,⟨0,0,1⟩,⟨2,0,1⟩⟩

private def four (lo hi : Int) (threshold : Nat) : Shape :=
  let last := Code.loop true 2 2 (.call put .done) .done
  let third := Code.loop true 2 0 last .done
  let second := Code.loop true 2 1 (.branch 0 0 7 third .done .done) .done
  let dead := Code.loop true 1 1 .done .done
  let check := Code.branch 0 0 threshold second dead .done
  let first := Code.branch 0 0 20 (.call share check) .done .done
  ⟨[14,14,14],8,2,8,[⟨-1,1⟩,⟨-3,-1⟩,⟨lo,hi⟩],.loop true 2 0 first .done,[(0,14)]⟩

-- At the fresh cut of the second loop the new guard on root zero
-- may take either outcome. The dead arm at the earlier threshold has
-- a false invariant on entry but its path is inconsistent.
theorem nested_valid : Valid (four 2 3 21).goals := by
  apply (Shape.iff_safe (by decide +kernel) (by decide +kernel)).mpr
  decide +kernel

-- The last loop alone can underflow its index, overflow the signed
-- sum or place the successful range past the end. Lowering the second
-- threshold separately exposes the false invariant.
theorem nested_rejected :
    ¬ Valid (four (-4) 3 21).goals ∧
    ¬ Valid (four 2 9223372036854775807 21).goals ∧
    ¬ Valid (four 2 4 21).goals ∧
    ¬ Valid (four 2 3 19).goals := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro valid <;>
    have safe := ((Shape.iff_safe (by decide +kernel) (by decide +kernel)).mp valid).1 <;>
    exact (by decide +kernel : ¬ _) safe

-- The theorem is intentionally silent when a probe could be trying
-- to recolor a previously observed byte preserved by its prefix.
private def outer (rest : Code) : Code := .branch 0 0 10 rest .done .done
private def inner (body : Code) : Code := .loop true 2 0 (.branch 0 0 11 body .done .done) .done

theorem separation :
    (outer (inner (.call put .done))).Separated = true ∧
    (outer (inner (.call share .done))).Separated = false ∧
    (outer (.call share (outer .done))).Separated = true ∧
    (outer (.call put (outer .done))).Separated = false := by
  decide +kernel

-- Both low and high models may resample a *different* cell even
-- after an intervening write to the same root. On loop entry the
-- endpoints move from [2,3] to [1,4]. Relative offset zero is free.
-- Its high address 4 coincides only with the other model's low address.
private def path (throughLoop : Bool) (o : Nat) : Shape :=
  let read := Code.branch 0 o 11 (.call share .done) .done .done
  let body := if throughLoop then Code.loop true 2 0 read .done else Code.call put read
  ⟨[8,8,8],3,2,2,[⟨-1,1⟩],.branch 0 2 10 body .done .done,[(0,8)]⟩

theorem separate_addresses :
    (path false 0).code.Separated = false ∧ (path true 0).code.Separated = false ∧
    (path false 0).Apart = true ∧ (path true 0).Apart = true ∧
    (path false 2).Apart = false ∧
    (path true 1).Apart = false ∧ (path true 3).Apart = false := by
  decide +kernel

theorem address_converse :
    (Valid (path false 0).goals ↔ (path false 0).Safe ∧ (path false 0).PostsOK) ∧
    (Valid (path true 0).goals ↔ (path true 0).Safe ∧ (path true 0).PostsOK) :=
  ⟨Shape.iff_apart (by decide +kernel) (by decide +kernel),
   Shape.iff_apart (by decide +kernel) (by decide +kernel)⟩

theorem address_paths :
    Valid (path false 0).goals ∧ Valid (path true 0).goals :=
  ⟨address_converse.1.mpr (by decide +kernel),address_converse.2.mpr (by decide +kernel)⟩

end Controls

end Makoto.S1.Blend
