import BlendLive
import BlendRunCountdown
import BlendRunIndex

/-! Each subprogram keeps its enclosing index and caller inputs.
A selected arm restores its own vacant slots and leaves the other
arm's slots unchanged before the continuation begins. -/
namespace Makoto.S1.Blend
open Forest (Roots State Delta effect Action)
open Grid (tour)
open Dispatch (takeYes test_ok)

structure Params (n nf : Nat) (s : Frame) (i : Nat) (x : Int) (j : Nat) (cs : Nat → Int) : Prop where
  first : s n = some (.num .usize i)
  arg : s (n+1) = some (.num .u8 x)
  second : s (n+2) = some (.num .usize j)
  factor : ∀ f, f < nf → s (n+3+f) = some (.num .i64 (cs f))

variable {q : Shape} {i j n nf src dst k : Nat} {x : Int}
  {a : Roots} {s t : Frame} {c : Code} {cs : Nat → Int} {hist : List Test}

theorem Params.keep {lo hi : Nat} (ps : Params n nf s i x j cs)
    (d : Delta n lo hi s t) (pos : n+3+nf ≤ lo) : Params n nf t i x j cs :=
  ⟨(d.off _ (by omega) (by omega)).trans ps.first,
    (d.off _ (by omega) (by omega)).trans ps.arg,
    (d.off _ (by omega) (by omega)).trans ps.second,
    fun f lt => (d.off _ (by omega) (by omega)).trans (ps.factor f lt)⟩

set_option maxHeartbeats 3800000 in
theorem Code.run_live (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (bounded : q.Bounded)
    (coeff : q.Input cs) (small : Ty.u8.Fits x) (ord : c.Bounded q.sizes.length q.factors.length)
    (ok : c.Live q oracle x i j cs k cursor a)
    (base : State q.sizes s a) (ps : Params q.sizes.length q.factors.length s i x j cs)
    (idx : s src = some (.num .usize k))
    (far : q.sizes.length ≤ src) (early : src < dst) (pos : q.sizes.length+3+q.factors.length ≤ dst)
    (free : Free s dst c) :
    Complete q.sizes oracle x c dst dst (max i j)
      (fun fuel => c.run oracle q.sizes.length fuel src dst site)
      (c.attempts oracle x i j cs k cursor a) s cursor a := by
  let n := q.sizes.length
  induction c generalizing src dst site cursor k s a with
  | done => exact ⟨s,fun _ _ => rfl,base,free,Delta.refl⟩
  | call g more ih =>
    rw [Bounded] at ord
    rw [Live] at ok
    rw [Free] at free
    obtain ⟨u,one,store,d⟩ := g.step_ok site oracle cursor base idx ps.arg small early far
      bounded.1 ord.1 ok.1 free.1
    have reserved := free.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨t,tail,final,clear,frame⟩ := ih (dst := dst+14) (site+12) (cursor+1) ord.2 ok.2
      store (ps.keep d (by omega))
      ((d.off _ far (by omega)).trans idx) far (by omega) (by omega) reserved
    have all : Delta n (dst+2) (dst+(14+more.slots)) s t :=
      (d.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))
    rw [attempts]
    refine ⟨t,?_,final,⟨⟨(all.off _ (by omega) (by omega)).trans free.1.1,
      (all.off _ (by omega) (by omega)).trans free.1.2⟩,clear⟩,
      all.widen (by omega) (by rw [slots]; omega)⟩
    intro fuel enough
    simp [run,one,tail fuel enough]
    omega
  | loop b cap f body more inner next =>
    rw [Bounded] at ord
    rw [Live] at ok
    rw [Free] at free
    let act := fun fuel =>
      scaled n f src dst site (body.run oracle n fuel (dst+7) (dst+8) (site+10))
    let visit := fun u => body.attempts oracle x i j cs (index k u (cs f))
    have high := ok.1
    have start : s (if b then n+2 else n) = some (.num .usize (seed b i j)) := by
      unfold seed
      split
      · exact ps.second
      exact ps.first
    have each : BodyOK q.sizes oracle x body dst (seed b i j) (max i j) act visit s
        (Stable body a) := by
      intro u lt t w arr kept stored vacant frame value
      have args := ps.keep frame pos
      have arg := args.factor f ord.2.1
      have ident := (frame.off _ far (by omega)).trans idx
      have fit := ok.2.1 (by omega)
      have low : n+3+f < dst := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ord.2.1 _) pos
      obtain ⟨v,done,current,_,typed,step⟩ := prepare_ok site fit ⟨Nat.le_refl _,Nat.le_refl _⟩
        (show u < cap by omega) (single_has coeff ord.2.1) stored ident value arg low
      have reserved := vacant.keep (t := v) fun j _ _ => step.off j (by omega) (by omega)
      obtain ⟨out,run,final,free',change⟩ := inner (site+10) w ord.2.2.1
        (ok.2.2.1 u lt w arr kept ⟨t,stored⟩)
        typed (args.keep step (by omega)) current (by omega) (by omega) (by omega)
        reserved
      refine ⟨out,?_,final,free',(step.widen (by omega) (by omega)).trans
        (change.widen (by omega) (by omega))⟩
      intro fuel enough
      simp only [act,scaled,n,done,Except.toOption,Bind.bind,Option.bind]
      exact run fuel enough
    obtain ⟨u,first,current,reserved,d⟩ := start_ok site cursor base free.1 start
      (by omega) (Nat.lt_of_le_of_lt high ord.1)
      (Stable body a) (fun _ _ => rfl)
      (fun _ _ _ _ kept => kept.visit) each
    have fresh := free.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨t,tail,final,empty,frame⟩ := next (dst := dst+8+body.slots)
      (site+10+body.sites) (cursor+(tour oracle x visit (seed b i j) cursor a).length)
      ord.2.2.2 ok.2.2.2 current (ps.keep d pos)
      ((d.off _ far (by omega)).trans idx) far (by omega) (by omega) fresh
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
    rw [Live] at ok
    rw [Free] at free
    obtain ⟨root,_,_,tiny,byes,bno,bnext⟩ := ord
    obtain ⟨fit,ayes,ano,anext⟩ := ok
    have fits : k+o < Forest.size q.sizes r := fit
    obtain ⟨v,tested,stored,d⟩ :=
      test_ok (dst := dst) (o := o) site bounded.1 root tiny fits base idx (by omega)
    let take := takeYes r o threshold k a
    let xs := if take then y.attempts oracle x i j cs k cursor a
      else z.attempts oracle x i j cs k cursor a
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
      · obtain ⟨w,first,arr,vac,frame⟩ := yes (site+5) cursor byes
          (ayes h) stored ps' idx'
          far (by omega) (by omega) fy
        simp only [chosen,xs,h,if_true]
        exact ⟨w,first,arr,vac,fz.keep (fun j _ _ => frame.off j (by omega) (by omega)),
          frame.widen (by omega) (by omega)⟩
      · have h' : takeYes r o threshold k a = false := Bool.eq_false_iff.mpr h
        obtain ⟨w,first,arr,vac,frame⟩ := no (site+5+y.sites) cursor bno
          (ano h') stored ps' idx'
          far (by omega) (by omega) fz
        simp only [chosen,xs,h]
        exact ⟨w,first,arr,fy.keep (fun j _ _ => frame.off j (by omega) (by omega)),vac,
          frame.widen (by omega) (by omega)⟩
    obtain ⟨w,first,arr,vacy,vacz,advance⟩ := arm
    have step := (d.widen (p := dst) (q := dst+4+y.slots+z.slots) (by omega) (by omega)).trans
      (advance.widen (by omega) (by omega))
    have fresh := free.2.2.keep (t := w) fun j lo _ => step.off j (by omega) (by omega)
    obtain ⟨t,tail,final,empty,frame⟩ := next (dst := dst+4+y.slots+z.slots)
      (site+5+y.sites+z.sites) (cursor+xs.length) bnext anext
      arr
      (ps.keep step pos) ((step.off _ far (by omega)).trans idx) far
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

theorem Code.run_ok (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (bounded : q.Bounded) (pre : i ≤ q.l) (pre' : j ≤ q.m)
    (coeff : q.Input cs) (small : Ty.u8.Fits x) (ord : c.Bounded q.sizes.length q.factors.length)
    (ok : c.Path q k hist) (seen : Seen hist 0 a)
    (base : State q.sizes s a) (ps : Params q.sizes.length q.factors.length s i x j cs)
    (idx : s src = some (.num .usize k))
    (far : q.sizes.length ≤ src) (early : src < dst) (pos : q.sizes.length+3+q.factors.length ≤ dst)
    (free : Free s dst c) :
    Complete q.sizes oracle x c dst dst (max i j)
      (fun fuel => c.run oracle q.sizes.length fuel src dst site)
      (c.attempts oracle x i j cs k cursor a) s cursor a :=
  Code.run_live site oracle cursor bounded coeff small ord
    (ok.live seen bounded pre pre' coeff ord) base ps idx far early pos free

end Makoto.S1.Blend
