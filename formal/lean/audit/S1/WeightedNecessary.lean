import WeightedProbe
import WeightedSufficient

/-! Recover load checks only on reached paths. The merge valuation is
constructed after proving safety of the right subtree in the local
binder layout. Only the actually selected call needs a probe. -/
namespace Makoto.S1.Weighted
open Projection
open Multi (Cell Fills envOf full fills_append)
open Forest (Cursor Roots)

variable {q : Shape} {s : Scope} {u k : Nat} {ds : List Layer} {b : Bool}
  {c : Cursor} {g : Grid.Call} {a : Roots} {p : Guard}
  {r site t : Nat} {vs : Cross.Vars} {hs : Cross.Facts}

theorem Guard.necessary (tiny : ∀ n ∈ q.sizes, n ≤ 65535)
    (bound : p.Bounded q.sizes.length) (ok : Arrays q.sizes a)
    (valid : Valid (p.rows s r site t vs hs))
    (xs : List Cell) (width : xs.length = r)
    (pre : ∀ ρ, Fills ρ 0 xs → Fixed q s k u a ρ ∧ Holds ρ hs) :
    p.Safe q.sizes k u a := by
  induction p generalizing r site t vs hs xs with
  | cmp l x gt =>
    obtain ⟨first,second⟩ := ArrayCall.valid_append.mp valid
    have h := full (xs ++ (sample l k u a ++ sample x k u a))
    rw [fills_append,Nat.zero_add,width,fills_append] at h
    obtain ⟨val,ctx⟩ := pre _ h.1
    have fit := sample_fit bound.1 ok val first ctx h.2.1
    have read := sample_facts tiny bound.1 ok val fit h.2.1
    exact ⟨fit,sample_fit bound.2 ok val second (holds_append.mpr ⟨ctx,read⟩) h.2.2⟩
  | neg p ih => exact ih bound valid xs width pre
  | join e p b ih jt =>
    obtain ⟨left,right⟩ := ArrayCall.valid_append.mp valid
    have safe := ih bound.1 left xs width pre
    refine ⟨safe,fun take => jt bound.2 right (xs ++ p.cells k u a)
      (by rw [List.length_append,width,Guard.width]) ?_⟩
    intro ρ h
    rw [fills_append,Nat.zero_add,width] at h
    obtain ⟨val,ctx⟩ := pre _ h.1
    obtain ⟨body,flag⟩ := Guard.realize tiny bound.1 ok val safe h.2
    refine ⟨val,holds_append.mpr ⟨holds_append.mpr ⟨ctx,body⟩,Cross.holds_one.mpr ?_⟩⟩
    change ρ.flags (p.out r) = !e
    rw [flag]
    cases e <;> simp_all

theorem probe_arm (bound : q.Bounded) (reach : Reach q s k u)
    (ok : Arrays q.sizes a) (safe : q.guard.Safe q.sizes k u a) (selected : q.takeYes k u a = b)
    (ord : g.Bounded q.sizes.length) (roots : c.root = s.root) (base : c.base = s.base+q.guard.binders)
    (good : Valid (g.rows c q.sizes.length s.last s.sum (s.armVars q) (s.arm q b))) :
    g.Fits q.sizes k u := by
  obtain ⟨xs,width,real⟩ := reach a ok
  let prefix₀ := xs ++ q.guard.cells k u a
  let ρ := envOf (prefix₀ ++ g.probe k u)
  obtain ⟨first,calls⟩ := fills_append.mp (full (prefix₀ ++ g.probe k u))
  rw [Nat.zero_add,show prefix₀.length = c.base by
    rw [List.length_append,width,Guard.width,base]] at calls
  rw [fills_append,Nat.zero_add,width] at first
  have fixed := real (Chain.pick ρ c.base) first.1
  obtain ⟨facts,flag⟩ := Guard.realize bound.1 bound.2.2.2.2.2.1 ok fixed safe first.2
  have arm : Holds (Chain.pick ρ c.base) (s.arm q b) := holds_append.mpr
    ⟨holds_append.mpr ⟨fixed.holds,facts⟩,Cross.holds_one.mpr (flag.trans selected)⟩
  exact Grid.Call.rows_necessary ord good arm fixed.pt fixed.x
    (by rw [roots]; exact fixed.current.lengths ok) calls

theorem Reach.leaf (bound : q.Bounded) (reach : Reach q s k u) (valid : Valid (s.leaf q)) :
    q.Fits k u := by
  intro a len typed
  have ok : Arrays q.sizes a := ⟨len,typed⟩
  obtain ⟨xs,width,real⟩ := reach a ok
  obtain ⟨rows,calls⟩ := ArrayCall.valid_append.mp valid
  obtain ⟨yes,no⟩ := ArrayCall.valid_append.mp calls
  have ⟨tiny,_,_,_,_,tree,y,z,_⟩ := bound
  have safe := Guard.necessary tiny tree ok rows xs width
    (fun ρ h => ⟨real ρ h,(real ρ h).holds⟩)
  refine ⟨safe,?_⟩
  unfold Shape.pick
  cases choice : q.takeYes k u a
  · exact probe_arm bound reach ok safe choice z rfl rfl no
  exact probe_arm bound reach ok safe choice y rfl rfl yes

theorem Reach.steps (bound : q.Bounded) (caps : ∀ d ∈ ds, d.Bounded)
    (reach : Reach q s k u) (valid : Valid (Scope.steps q s ds)) : q.Accept u k ds := by
  induction ds generalizing s k u with
  | nil =>
    rw [Shape.Accept]
    exact Reach.leaf bound reach valid
  | cons d ds ih =>
    rw [Scope.steps,ArrayCall.valid_append] at valid
    have ok := control_ok valid.1
    rw [Shape.Accept]
    refine ⟨reach.entry bound ok,?_⟩
    intro n lt
    obtain ⟨small,next⟩ := reach.advance bound ok (caps d List.mem_cons_self).1 lt
    exact ⟨small,ih (fun _ m => caps _ (List.mem_cons_of_mem d m)) next valid.2⟩

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.core) : q.Safe :=
  Reach.steps bound bound.2.2.2.2.1 (first_reach bound) (ArrayCall.valid_append.mp valid).2

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.core ↔ q.Safe :=
  ⟨necessary bound,sufficient bound⟩

end Makoto.S1.Weighted
