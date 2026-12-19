import CrossAccess
import CrossStep
import MixedPaths

/-! Project the actual mixed argument list into the disjointness row.
The two slices use Core slots relative to the first addition. The
corresponding arithmetic binders start after the optional allocation,
option temporary and successful payload binder. -/
namespace Makoto.S1.Cross
open Projection

variable {b : Block} {q : Shape} {s : Frame} {ρ : Env} {k dst : Nat}

def Block.slot (b : Block) (q : Shape) (i : Nat) := b.offset q.boxed + (i - q.dst)

private theorem relative (b : Block) (q : Shape) (i : Nat) :
    b.slot q (q.dst+i) = b.offset q.boxed + i := by simp [Block.slot]

private theorem plan (q : Shape) :
    (q.arg q.dst).plan.loans =
      [Loans.Window.slice 0 0 (q.left q.dst 0) true,
       Loans.Window.slice 0 1 (q.right q.dst 0) false] := by
  cases h : q.boxed <;> simp only [Shape.arg,h] <;> rfl

theorem Block.terms (b : Block) (q : Shape) :
    Mixed.Paths.terms (b.slot q) (q.arg q.dst).plan.loans = some [apart (b.offset q.boxed)] := by
  have pair : Mixed.Paths.pair (b.slot q) (Loans.Window.slice 0 0 (q.left q.dst 0) true)
      (Loans.Window.slice 0 1 (q.right q.dst 0) false) = some [apart (b.offset q.boxed)] := by
    simp [Mixed.Paths.pair,Mixed.Paths.first,Loans.Window.slice,Shape.left,Shape.right,
      relative,apart]
  rw [plan,Mixed.Paths.terms,if_pos (by rfl),Mixed.Paths.collect,Mixed.Paths.against,pair]
  rfl

theorem Block.aligned (ok : Checked q s q.dst k)
    (slots : Slots ρ q (b.offset q.boxed) k) :
    Mixed.Paths.Aligned (b.slot q) ρ s (q.arg q.dst).plan.loans := by
  obtain ⟨_,a,c,_,d,e⟩ := slots
  rw [plan]
  intro g mem p path i used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · simp [Loans.Window.slice,Shape.left] at path
    subst p
    change i = q.dst+1 ∨ i = q.dst+2 at used
    rcases used with rfl | rfl
    · exact ⟨_,ok.a,by rw [relative,a]⟩
    · exact ⟨_,ok.b,by rw [relative,c,Int.natCast_add]⟩
  · simp [Loans.Window.slice,Shape.right] at path
    subst p
    change i = q.dst+4 ∨ i = q.dst+5 at used
    rcases used with rfl | rfl
    · exact ⟨_,ok.c,by rw [relative,d,Int.natCast_add]⟩
    · exact ⟨_,ok.d,by rw [relative,e]⟩

def Block.ctx (b : Block) (q : Shape) : ArrayCall.Context :=
  let t := b.temp + if q.boxed then 1 else 0
  let vs₁ := b.startVars q.boxed ++ [ArrayCall.temp t]
  let vs₂ := vs₁ ++ [ArrayCall.temp (t+1),ArrayCall.temp (t+2)]
  let vs₃ := vs₂ ++ [ArrayCall.temp (t+3)]
  ⟨vs₃ ++ [ArrayCall.temp (t+4),ArrayCall.temp (t+5)],b.start q.boxed ++ b.locals q⟩

theorem Block.disjointRows (b : Block) (q : Shape) :
    ((b.rows q).drop 6).take 1 =
      ArrayCall.numbered (b.ctx q) (b.beginSite q.boxed+4) "disjoint" [apart (b.offset q.boxed)] :=
  rfl

private theorem check_plan (q : Shape) (s : Frame) :
    (q.arg q.dst).plan.check s = true := by
  cases h : q.boxed <;> cases f : q.form <;> simp only [Shape.arg,Shape.dst,h,f] <;> rfl

theorem Block.pairs (small : q.hi < 2^64) (valid : Valid (b.rows q))
    (start : Holds ρ (b.start q.boxed)) (len : (ρ.lists b.root).length = q.n)
    (idx : ρ.ints b.index = k) (ok : Checked q s q.dst k)
    (slots : Slots ρ q (b.offset q.boxed) k) :
    Loans.pairs (Mixed.caller s (q.arg q.dst).plan) (q.arg q.dst).plan.loans = true := by
  have locals := (Block.necessary small valid start len (by omega) (idx.symm ▸ slots)).1
  apply Mixed.Paths.numbered_pairs (c := b.ctx q) (j := b.beginSite q.boxed+4)
    (check_plan q s) (Block.aligned ok slots) (b.terms q) _ (holds_append.mpr ⟨start,locals⟩)
  rw [← Block.disjointRows]
  exact fun _ m => valid _ (List.mem_of_mem_drop (List.mem_of_mem_take m))

-- The result and the option temporary have the same mathematical
-- payload. Only the successful arm creates a new byte binding.
def Block.allocEnv (b : Block) (ρ : Env) (grant : Bool) : Env :=
  { ρ with
    options := fun i => if i = b.base ∨ i = b.base+1 then
      (if grant then some (ρ.ints 2) else none) else ρ.options i
    ints := fun i => if grant ∧ i = b.base+2 then ρ.ints 2 else ρ.ints i }

theorem Block.alloc_facts (byte : Word 8 (ρ.ints 2)) (grant : Bool) :
    let τ := b.allocEnv ρ grant
    Holds τ (alloc b.base) ∧
    (∀ arm, (someTest (b.base+1) arm).eval τ 0 ↔ grant = arm) ∧
    (grant = true → Holds τ (unpack b.base) ∧ τ.ints (b.base+2) = ρ.ints 2) := by
  cases grant <;>
    simp [alloc,allocEnv,someTest,unpack,holds_cons,holds_nil,E.eval,word,Word] at *
  all_goals grind

theorem Block.heap_ok (byte : Word 8 (ρ.ints 2))
    (input : s 2 = some (.num .u8 (ρ.ints 2))) (empty : s dst = none ∧ s (dst+1) = none)
    (oracle : Heap.Oracle) (next : Nat) :
    let grant := oracle next
    let τ := b.allocEnv ρ grant
    Heap.run oracle next (.boxTryNew (Value.num .u8 (ρ.ints 2))) =
      some (.allocated ((τ.options b.base).map (Value.num .u8)),next+1) ∧
    Holds τ (alloc b.base) ∧
    (∀ arm, (someTest (b.base+1) arm).eval τ 0 ↔ grant = arm) ∧
    (if grant then
      Holds τ (unpack b.base) ∧
      allocate dst s grant = some (true,setSlot s (dst+1) (some (.box (.num .u8 (τ.ints (b.base+2))))))
     else allocate dst s grant = some (false,s)) := by
  obtain ⟨yes,no⟩ := allocate_ok input empty
  obtain ⟨facts,arms,unpacked⟩ := Block.alloc_facts (b := b) byte (oracle next)
  refine ⟨?_,facts,arms,?_⟩
  · cases h : oracle next <;> simp [Heap.run,h,allocEnv]
  · dsimp only
    split
    · rename_i h
      obtain ⟨done,val⟩ := unpacked h
      exact ⟨done,by rw [val,h]; exact yes⟩
    · rename_i h
      simpa [h] using no

-- A granted attempt supplies precisely the additional facts needed to
-- reach the first overflow row. All earlier control facts are preserved.
theorem Block.start_success {n l v d : Nat}
    (path : b = branch n l ∨ b = loop n l v d ∨ b = recur n l d)
    (facts : Holds ρ b.facts) :
    Holds (b.allocEnv ρ true) (b.start true) := by
  have byte : Word 8 (ρ.ints 2) := by
    rcases path with rfl | rfl | rfl
    · exact (branch_iff.mp facts).1.1.2.2
    · exact (loop_iff.mp facts).1.1.1.1.1.2.2
    · exact (recur_iff.mp facts).1.1.1.1.2.2
  obtain ⟨ok,arms,unpacked⟩ := Block.alloc_facts (b := b) byte true
  rw [start,if_pos rfl,holds_append,holds_append,holds_append,holds_one]
  refine ⟨?_,⟨ok,(arms true).mpr rfl⟩,(unpacked rfl).1⟩
  rcases path with rfl | rfl | rfl
  · exact branch_iff.mpr ((branch_iff (ρ := ρ)).mp facts)
  · exact loop_iff.mpr ((loop_iff (ρ := ρ)).mp facts)
  · exact recur_iff.mpr ((recur_iff (ρ := ρ)).mp facts)

-- Derive agreement from the actual four successful local instructions,
-- and then discharge the pair test from its numbered disjointness row.
theorem Block.bound_pairs {src : Nat} {xs : List Value} (small : q.Bounded)
    (valid : Valid (b.rows q)) (start : Holds ρ (b.start q.boxed))
    (len : (ρ.lists b.root).length = q.n) (idx : ρ.ints b.index = k)
    (slots : Slots ρ q (b.offset q.boxed) k)
    (cursor : s src = some (.num .usize k)) (early : src < q.dst)
    (root : s 0 = some (.array xs)) (size : xs.length = q.n)
    (live : ∀ a ∈ xs, a.allowed .read = true) :
    ∃ u, q.bounds (b.beginSite q.boxed) src q.dst s = some u ∧
      Mixed.Paths.Aligned (b.slot q) ρ u (q.arg q.dst).plan.loans ∧
      Loans.pairs (Mixed.caller u (q.arg q.dst).plan) (q.arg q.dst).plan.loans = true := by
  have max := small.1
  have hi := small.2.2.2.2.1
  obtain ⟨_,_,gap,stop,endBound⟩ := Block.necessary hi valid start len (by omega) (idx.symm ▸ slots)
  obtain ⟨u,run,checked,_⟩ := bounds_ok (b.beginSite q.boxed) cursor root early live
    (by omega) gap (by omega) (by omega)
  exact ⟨_,run,Block.aligned checked slots,Block.pairs hi valid start len idx checked slots⟩

end Makoto.S1.Cross
