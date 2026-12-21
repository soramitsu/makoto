import InterleaveRunCountdown

/-! The next activation can read the original i, j, payload and scale
from the frame. Its own scaled index lives below every destination of
the nested body, preserving the enclosing index for the continuation. -/
namespace Makoto.S1.Interleave
open Forest (Roots State Delta effect Action)

structure Params (n : Nat) (s : Frame) (i : Nat) (x : Int) (j scale : Nat) : Prop where
  first : s n = some (.num .usize i)
  arg : s (n+1) = some (.num .u8 x)
  second : s (n+2) = some (.num .usize j)
  factor : s (n+3) = some (.num .usize scale)

variable {q : Shape} {i j scale n src dst k limit : Nat} {x : Int}
  {a : Roots} {s t : Frame} {c : Code}

theorem Params.keep {lo hi : Nat} (ps : Params n s i x j scale)
    (d : Delta n lo hi s t) (pos : n+3 < lo) : Params n t i x j scale :=
  ⟨(d.off _ (by omega) (by omega)).trans ps.first,
    (d.off _ (by omega) (by omega)).trans ps.arg,
    (d.off _ (by omega) (by omega)).trans ps.second,
    (d.off _ (by omega) (by omega)).trans ps.factor⟩

theorem scale_ok (site cursor : Nat) (act : Action) (idx : s dst = some (.num .usize k))
    (factor : s (n+3) = some (.num .usize scale)) (safe : k*scale < 2^64) :
    scaleIndex n dst site act s cursor =
      act (setSlot s (dst+3) (some (.num .usize (k*scale : Nat)))) cursor := by
  let loc : Site := ⟨6,site+5⟩
  have mul : execute loc s (.bind (dst+3) (.binary .mul (.copy dst) (.copy (n+3)))) =
      .ok (setSlot s (dst+3) (some (.num .usize (k*scale : Nat)))) := by
    simp only [execute,eval,Forest.copied idx,Forest.copied factor,need,Bind.bind,Except.bind]
    change (do
      let (v,u) ← (do
        let y ← checked loc .usize ((k : Int) * scale)
        pure (Value.scalar y,s))
      pure (setSlot u (dst+3) (some v))) = _
    rw [← Int.natCast_mul,checked,if_pos (Forest.fits safe)]
    rfl
  unfold loc at mul
  simp only [scaleIndex,mul,Except.toOption,Bind.bind,Option.bind]

set_option maxHeartbeats 1400000 in
theorem Code.run_ok (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (bounded : q.Bounded) (pre : i ≤ q.l) (pre' : j ≤ q.m) (mult : scale ≤ q.maxScale)
    (small : Ty.u8.Fits x) (ord : c.Bounded q.sizes.length) (ok : c.Accept q limit)
    (base : State q.sizes s a) (ps : Params q.sizes.length s i x j scale)
    (idx : s src = some (.num .usize k)) (le : k ≤ limit)
    (far : q.sizes.length ≤ src) (early : src < dst) (pos : q.sizes.length+3 < dst)
    (free : Free s dst c) :
    Complete q.sizes oracle x c dst dst (max i j)
      (fun fuel => c.run oracle q.sizes.length fuel src dst site)
      (c.attempts i j scale k) s cursor a := by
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
    let act := fun fuel => scaleIndex n dst site
      (body.run oracle n fuel (dst+3) (dst+4) (site+6))
    let visit := fun u => body.attempts i j scale (u*scale)
    have high := Nat.le_trans (seed_mono b pre pre') ok.1
    have start : s (if b then n+2 else n) = some (.num .usize (seed b i j)) := by
      unfold seed
      split
      · exact ps.second
      exact ps.first
    have each : BodyOK q.sizes oracle x body dst (seed b i j) (max i j) act visit s := by
      intro u lt t w arr stored vacant frame value
      have bound : u * scale ≤ (cap-1)*q.maxScale := Nat.mul_le_mul (by omega) mult
      obtain ⟨fits,enter⟩ := ok.2.1 (by omega)
      have checked := Nat.lt_of_le_of_lt bound fits
      let v := setSlot t (dst+3) (some (.num .usize (u*scale : Nat)))
      have d : Delta n (dst+3) (dst+4) t v := Delta.slot t _ (by omega) (by omega)
      have cur := ps.keep frame pos
      have ready := vacant.keep (t := v) fun j lo _ => d.off j (by omega) (by omega)
      obtain ⟨out,run,final,clean,change⟩ := inner (src := dst+3) (dst := dst+4) (site+6)
        w ord.2.1 enter (stored.slot _ (by omega)) (cur.keep d (by omega)) (if_pos rfl)
        bound (by omega) (by omega) (by omega) ready
      refine ⟨out,?_,final,clean,(d.widen (by omega) (by omega)).trans
        (change.widen (by omega) (by omega))⟩
      intro fuel enough
      unfold act
      rw [scale_ok _ _ _ value cur.factor checked]
      exact run fuel enough
    obtain ⟨u,first,current,reserved,d⟩ := start_ok site cursor base free.1 start
      (by omega) (Nat.lt_of_le_of_lt high ord.1) each
    have fresh := free.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨t,tail,final,empty,frame⟩ := next (dst := dst+4+body.slots)
      (site+6+body.sites) (cursor+(rounds visit (seed b i j)).length) ord.2.2 ok.2.2 current
      (ps.keep d pos) ((d.off _ far (by omega)).trans idx) le far (by omega) (by omega) fresh
    rw [attempts]
    simp only [Complete,Free,slots,Forest.effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨t,?_,final,⟨reserved.keep (fun j _ _ => frame.off j (by omega) (by omega)),empty⟩,
      (d.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))⟩
    intro fuel enough
    have room : max (seed b i j) (max i j) < fuel := by unfold seed; split <;> omega
    have okRun := first fuel room
    dsimp only [act,n,visit] at okRun
    simp only [run,okRun,Bind.bind,Option.bind]
    exact tail fuel enough

end Makoto.S1.Interleave
