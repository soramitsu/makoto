import BlendActualRelease
import SignedTreeRun

/-! An absolute cell outside every writable argument has the same
value at every prefix, including all intervening loop boundaries.
This is a property of execution. The row generator may assume it
at an arbitrary cut only with a justified invariant. -/
namespace Makoto.S1
open Forest (Roots Attempts Within Call effect trace)
open Blend (Test outside outside_iff)
open Dispatch (takeYes)

namespace LoopCells

def Clear (p : Test) (k : Nat) (g : Call) :=
  outside k p g.a && outside k p g.c

def Framed (p : Test) (xs : Attempts) :=
  ∀ pair ∈ xs, Clear p pair.1 pair.2 = true

variable {p : Test} {xs : Attempts} {ns : List Nat}
  {oracle : Heap.Oracle} {cursor l i j k : Nat} {x : Int} {a : Roots}

theorem unwritten (fit : Within ns xs) (off : Framed p xs) :
    ¬ Forest.written oracle p.r p.o xs cursor := by
  induction xs generalizing cursor with
  | nil => exact id
  | cons u us ih =>
    obtain ⟨n,g⟩ := u
    have fits : g.Fits ns n := (fit _ List.mem_cons_self).2
    have first : Clear p n g = true := off _ List.mem_cons_self
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp first
    rw [Forest.written]
    rintro (⟨_,(⟨root,hit⟩|⟨root,hit⟩)⟩|tail)
    · have := outside_iff.mp left root
      have := fits.1.1
      omega
    · have := outside_iff.mp right root
      have := fits.2.2.1
      omega
    exact ih (fun t m => fit _ (List.mem_cons_of_mem _ m))
      (fun t m => off _ (List.mem_cons_of_mem _ m)) tail

def Stable (p : Test) (xs : Attempts) (oracle : Heap.Oracle) (cursor : Nat) (x : Int) (a : Roots) :=
  ∀ n, let b := effect oracle x (xs.take n) cursor a
       (b p.r)[p.o]? = (a p.r)[p.o]? ∧
         ∀ i j t, i+j = p.o → takeYes p.r j t i b = takeYes p.r 0 t p.o a

theorem stable (fit : Within ns xs) (off : Framed p xs)
    (len : ∀ r, r < ns.length → (a r).length = Forest.size ns r) :
    Stable p xs oracle cursor x a := by
  intro n
  have fits : Within ns (xs.take n) := fun u mem => fit u (List.mem_of_mem_take mem)
  have keep : Framed p (xs.take n) := fun u mem => off u (List.mem_of_mem_take mem)
  have eq : (effect oracle x (xs.take n) cursor a p.r)[p.o]? = (a p.r)[p.o]? := by
    have read := Forest.trace_get (oracle := oracle) (x := x) (cursor := cursor)
      fits len (.cell p.r p.o)
    rw [Forest.trace_off (unwritten fits keep)] at read
    exact read
  refine ⟨eq,?_⟩
  intro i j t addr
  simp only [takeYes,addr,Nat.add_zero,eq]

end LoopCells

namespace Blend
open LoopCells

-- Follow both arms and all possible visits with these actual runtime
-- weights. Offsets are relative to the current level, while p is absolute.
def Code.protects (p : Test) (i j : Nat) (cs : Nat → Int) : Code → Nat → Bool
  | .done,_ => true
  | .call g more,k => Clear p k g && more.protects p i j cs k
  | .loop b _ f body more,k =>
    (List.range (seed b i j)).all (fun n => body.protects p i j cs (index k n (cs f))) &&
      more.protects p i j cs k
  | .branch _ _ _ y z more,k =>
    y.protects p i j cs k && z.protects p i j cs k && more.protects p i j cs k

variable {p : Test} {oracle : Heap.Oracle} {a : Roots} {cursor k i j : Nat}
    {cs : Nat → Int} {c : Code} {x : Int}

theorem Code.framed (off : c.protects p i j cs k = true) :
    Framed p (c.attempts oracle x i j cs k cursor a) := by
  induction c generalizing k cursor a with
  | done => simp [Framed,attempts]
  | call g more ih =>
    rw [protects,Bool.and_eq_true] at off
    intro u mem
    rw [attempts] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact off.1
    exact ih off.2 u later
  | loop b cap f body more ih tail =>
    rw [protects,Bool.and_eq_true,List.all_eq_true] at off
    intro u mem
    rw [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · exact Grid.tour_all (fun n lt _ _ => ih (off.1 n (List.mem_range.mpr lt))) u hit
    exact tail off.2 u later
  | branch _ _ _ _ _ _ left right tail =>
    simp only [protects,Bool.and_eq_true] at off
    intro u mem
    rw [attempts,List.mem_append] at mem
    rcases mem with hit | later
    · split at hit
      · exact left off.1.1 u hit
      exact right off.1.2 u hit
    exact tail off.2 u later

theorem stable_of_valid {q : Shape} (b : q.Bounded) (valid : Projection.Valid q.goals)
    (d : Actual.Input q) (legal : Legal q.sizes a)
    (off : q.code.protects p d.first d.second d.factors d.first = true) :
    LoopCells.Stable p (q.schedule oracle d.arg d.first d.second d.factors cursor a)
      oracle cursor d.arg a := by
  have ok := Actual.full (oracle := oracle) (cursor := cursor) b valid d legal
  obtain ⟨_,state⟩ := legal
  exact LoopCells.stable ok.within (Code.framed off) state.len

end Blend

namespace SignedTree
open LoopCells

-- Each loan chooses its own two endpoints. Protection needs to hold
-- only on inputs admitted by the enclosing counters and parameters.
theorem stable_cells {q : Shape} {p : Test} {a : Roots} {x : Int} {oracle : Heap.Oracle}
    {cursor i j : Nat} {c : Nat → Int} (safe : q.Safe) (lo : i ≤ q.u) (hi : j ≤ q.v)
    (inp : q.Input c) (len : ∀ r, r < 3 → (a r).length = Forest.size q.sizes r)
    (keep : ∀ ns, q.Counts ns → Clear p 0 (q.values ns c).call = true) :
    Stable p (q.schedule oracle x i j c cursor a) oracle cursor x a := by
  apply stable (within safe lo hi inp) _ len
  intro u mem
  obtain ⟨ns,cnt,rfl⟩ := visits_source (Context.begin q) lo hi u mem
  exact keep ns cnt

end SignedTree

namespace LoopCells.Controls

private def put : Call := ⟨⟨0,1,3⟩,⟨1,0,2⟩,⟨2,1,2⟩⟩
private def nested : Blend.Code :=
  .loop false 2 0 (.loop true 3 1 (.branch 1 0 12 (.call put .done) .done .done) .done) .done
private def test (j : Nat) : Test := ⟨0,j,20,true⟩

-- At base 2 the visits use offsets from 1 through 4. Each call
-- can affect [base+1,base+3). The last possible upper endpoint is 7.
theorem nested_frames :
    let check := fun j => nested.protects (test j) 2 3 (fun f => if f = 0 then -1 else 1) 2
    check 1 = true ∧ check 2 = false ∧ check 6 = false ∧ check 7 = true ∧
    nested.protects (test 2) 2 0 (fun _ => -1) 2 = true ∧ nested.writes 0 = true := by
  decide +kernel

end LoopCells.Controls
end Makoto.S1
