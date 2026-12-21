import DispatchRunCountdown
import DispatchRunGuard

/-! Each subprogram keeps its enclosing index and caller inputs.
A selected arm restores its own vacant slots and leaves the other
arm's slots unchanged before the continuation begins. -/
namespace Makoto.S1.Dispatch
open Forest (Roots State Delta effect Action)
open Grid (tour)

structure Params (n : Nat) (s : Frame) (i : Nat) (x : Int) (j : Nat) : Prop where
  first : s n = some (.num .usize i)
  arg : s (n+1) = some (.num .u8 x)
  second : s (n+2) = some (.num .usize j)

variable {q : Shape} {i j n src dst k limit : Nat} {x : Int}
  {a : Roots} {s t : Frame} {c : Code}

theorem Params.keep {lo hi : Nat} (ps : Params n s i x j)
    (d : Delta n lo hi s t) (pos : n+2 < lo) : Params n t i x j :=
  ⟨(d.off _ (by omega) (by omega)).trans ps.first,
    (d.off _ (by omega) (by omega)).trans ps.arg,
    (d.off _ (by omega) (by omega)).trans ps.second⟩

set_option maxHeartbeats 1800000 in
theorem Code.run_ok (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (bounded : q.Bounded) (pre : i ≤ q.l) (pre' : j ≤ q.m)
    (small : Ty.u8.Fits x) (ord : c.Bounded q.sizes.length) (ok : c.Accept q limit)
    (base : State q.sizes s a) (ps : Params q.sizes.length s i x j)
    (idx : s src = some (.num .usize k)) (le : k ≤ limit)
    (far : q.sizes.length ≤ src) (early : src < dst) (pos : q.sizes.length+2 < dst)
    (free : Free s dst c) :
    Complete q.sizes oracle x c dst dst (max i j)
      (fun fuel => c.run oracle q.sizes.length fuel src dst site)
      (c.attempts oracle x i j k cursor a) s cursor a := by
  let n := q.sizes.length
  induction c generalizing src dst site cursor limit k s a with
  | done => exact ⟨s,fun _ _ => rfl,base,free,Delta.refl⟩
  | call g more ih =>
    rw [Bounded] at ord
    rw [Accept] at ok
    rw [Free] at free
    obtain ⟨u,one,store,d⟩ := g.step_ok site oracle cursor base idx ps.arg small early far
      bounded.1 ord.1 (fits_mono ok.1 le) free.1
    have reserved := free.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨t,tail,final,clear,frame⟩ := ih (dst := dst+14) (site+12) (cursor+1) ord.2 ok.2
      store (ps.keep d (by omega)) ((d.off _ far (by omega)).trans idx)
      le far (by omega) (by omega) reserved
    have all : Delta n (dst+2) (dst+(14+more.slots)) s t :=
      (d.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))
    rw [attempts]
    refine ⟨t,?_,final,⟨⟨(all.off _ (by omega) (by omega)).trans free.1.1,
      (all.off _ (by omega) (by omega)).trans free.1.2⟩,clear⟩,all.widen (by omega) (by rw [slots]; omega)⟩
    intro fuel enough
    simp [run,one,tail fuel enough]
    omega
  | loop b cap body more inner next =>
    rw [Bounded] at ord
    rw [Accept] at ok
    rw [Free] at free
    let act := fun fuel => body.run oracle n fuel dst (dst+3) (site+5)
    let visit := body.attempts oracle x i j
    have high := Nat.le_trans (seed_mono b pre pre') ok.1
    have start : s (if b then n+2 else n) = some (.num .usize (seed b i j)) := by
      unfold seed
      split
      · exact ps.second
      exact ps.first
    have each : BodyOK q.sizes oracle x body dst (seed b i j) (max i j) act visit s := by
      intro u lt t w arr stored vacant frame value
      exact inner (dst := dst+3) (site+5) w ord.2.1 (ok.2.1 (by omega))
        stored (ps.keep frame pos) value (by omega) (by omega) (by omega) (by omega) vacant
    obtain ⟨u,first,current,reserved,d⟩ := start_ok site cursor base free.1 start
      (by omega) (Nat.lt_of_le_of_lt high ord.1) each
    have fresh := free.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨t,tail,final,empty,frame⟩ := next (dst := dst+3+body.slots)
      (site+5+body.sites) (cursor+(tour oracle x visit (seed b i j) cursor a).length) ord.2.2
      ok.2.2 current (ps.keep d pos) ((d.off _ far (by omega)).trans idx) le far
      (by omega) (by omega) fresh
    rw [attempts]
    simp only [Complete,Free,slots,Forest.effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨t,?_,final,⟨reserved.keep (fun j _ _ => frame.off j (by omega) (by omega)),empty⟩,
      (d.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))⟩
    intro fuel enough
    have room : max (seed b i j) (max i j) < fuel := by unfold seed; split <;> omega
    have okRun := first fuel room
    dsimp only [act,n] at okRun
    simp only [run,okRun,Bind.bind,Option.bind]
    exact tail fuel enough
  | branch r o threshold y z more yes no next =>
    rw [Bounded] at ord
    rw [Accept] at ok
    rw [Free] at free
    obtain ⟨root,_,_,tiny,byes,bno,bnext⟩ := ord
    obtain ⟨fit,ayes,ano,anext⟩ := ok
    obtain ⟨v,tested,stored,d⟩ :=
      test_ok (dst := dst) (o := o) site bounded.1 root tiny (by omega) base idx (by omega)
    let take := takeYes r o threshold k a
    let xs := if take then y.attempts oracle x i j k cursor a else z.attempts oracle x i j k cursor a
    let chosen := fun fuel => if take then y.run oracle n fuel src (dst+4) (site+5) v cursor
      else z.run oracle n fuel src (dst+4+y.slots) (site+5+y.sites) v cursor
    have ps' := ps.keep d pos
    have idx' := (d.off _ far (by omega)).trans idx
    have fy := free.1.keep (t := v) fun j lo _ => d.off j (by omega) (by omega)
    have fz := free.2.1.keep (t := v) fun j lo _ => d.off j (by omega) (by omega)
    have arm : ∃ w, (∀ fuel, max i j < fuel → chosen fuel = some (w,cursor+xs.length)) ∧
        State q.sizes w (effect oracle x xs cursor a) ∧
        Free w (dst+4) y ∧ Free w (dst+4+y.slots) z ∧
        Delta n (dst+4) (dst+4+y.slots+z.slots) v w := by
      by_cases h : take = true
      · obtain ⟨w,first,arr,vac,frame⟩ := yes (site+5) cursor byes ayes stored ps' idx'
          le far (by omega) (by omega) fy
        simp only [chosen,xs,h,if_true]
        exact ⟨w,first,arr,vac,fz.keep (fun j _ _ => frame.off j (by omega) (by omega)),
          frame.widen (by omega) (by omega)⟩
      · obtain ⟨w,first,arr,vac,frame⟩ := no (site+5+y.sites) cursor bno ano stored ps' idx'
          le far (by omega) (by omega) fz
        simp only [chosen,xs,h]
        exact ⟨w,first,arr,fy.keep (fun j _ _ => frame.off j (by omega) (by omega)),vac,
          frame.widen (by omega) (by omega)⟩
    obtain ⟨w,first,arr,vacy,vacz,advance⟩ := arm
    have step := (d.widen (p := dst) (q := dst+4+y.slots+z.slots) (by omega) (by omega)).trans
      (advance.widen (by omega) (by omega))
    have fresh := free.2.2.keep (t := w) fun j lo _ => step.off j (by omega) (by omega)
    obtain ⟨t,tail,final,empty,frame⟩ := next (dst := dst+4+y.slots+z.slots)
      (site+5+y.sites+z.sites) (cursor+xs.length) bnext anext arr
      (ps.keep step pos) ((step.off _ far (by omega)).trans idx) le far
      (by omega) (by omega) fresh
    rw [attempts]
    simp only [Complete,Free,slots,Forest.effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨t,?_,final,⟨vacy.keep (fun j _ _ => frame.off j (by omega) (by omega)),
      vacz.keep (fun j _ _ => frame.off j (by omega) (by omega)),empty⟩,
      (step.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))⟩
    intro fuel enough
    have armRun := first fuel enough
    cases h : takeYes r o threshold k a <;>
      simp [chosen,take,n,h] at armRun <;>
      simp only [run,Dispatch.branch,tested,h,armRun,Bind.bind,Option.bind,Bool.false_eq_true,
        if_false,if_true] <;>
      simpa [xs,take,h] using tail fuel enough

end Makoto.S1.Dispatch
