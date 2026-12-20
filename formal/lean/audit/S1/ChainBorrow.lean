import ChainRanges

/-! A moved box is not among the three ranges or their endpoints.
Snapshot all three slices from the same post-move caller frame, retaining
their distinct source roots and both checked endpoints of each loan. -/
namespace Makoto.S1.Chain
open Loans

variable {s t : Frame} {g : Call} {a : Roots} {sizes : Nat → Nat} {x : Int}
  {dst i k h limit slot : Nat} {xs : List Value}

def spanOf (dst k h : Nat) : Range := ⟨dst,dst+1,k,h⟩

def part (xs : List Value) (k h : Nat) := (xs.drop k).take (h-k)

theorem part_size (lo : k < h) (hi : h ≤ xs.length) : 0 < (part xs k h).length := by
  simp [part]
  omega

theorem part_live (live : ∀ v ∈ xs, v.allowed .read = true) :
    allowedAll .read (part xs k h) = true :=
  allowed_all_iff.mpr fun _ m => live _ (List.mem_of_mem_drop (List.mem_of_mem_take m))

theorem part_first (lo : k < h) (hi : h ≤ xs.length) :
    (part xs k h)[0]? = some (xs[k]'(by omega)) := by
  simp [part,List.getElem?_drop,show 0 < h-k by omega,
    List.getElem?_eq_getElem (show k < xs.length by omega)]

private theorem read_part (i : Nat) (ex : Bool) (root : s slot = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) (ok : Ends s dst k h)
    (lo : k < h) (hi : h ≤ xs.length) :
    read s (Window.slice slot i (spanOf dst k h) ex) = some (.array (part xs k h)) := by
  rw [Window.read_slice root ok.1 ok.2 (Nat.le_of_lt lo) hi]
  exact if_pos (part_live live)

theorem saved (g : Call) (s : Frame) (dst i : Nat) :
    Mixed.caller s (g.plan dst) i = if dst+1 = i then none else s i := by
  simp [Mixed.caller,Mixed.Plan.moved,Call.plan,Mixed.moving]

theorem saved_state (base : State sizes s a) (far : 4 < dst) (g : Call) :
    State sizes (Mixed.caller s (g.plan dst)) a :=
  base.agree fun j lt => by rw [saved,if_neg (by omega)]

theorem saved_ranges (ok : Checked g s dst k) :
    Checked g (Mixed.caller s (g.plan dst)) dst k := by
  have fixed (i : Nat) (lt : dst+1 < i) : Mixed.caller s (g.plan dst) i = s i := by
    rw [saved,if_neg (by omega)]
  exact ⟨ok.left.agree (fixed _ (by omega)) (fixed _ (by omega)),
    ok.shared.agree (fixed _ (by omega)) (fixed _ (by omega)),
    ok.right.agree (fixed _ (by omega)) (fixed _ (by omega))⟩

private theorem check_plan (s : Frame) (ord : g.Ordered) (far : 4 < dst) :
    (g.plan dst).check s = true ∧ stable (g.plan dst).loans = true ∧
    pairs (Mixed.caller s (g.plan dst)) (g.plan dst).loans = true := by
  obtain ⟨la,lb,lc,ab,ac,bc⟩ := ord
  simp [Call.plan,Mixed.Plan.check,Mixed.Plan.formals,Mixed.independent,Mixed.isolated,
    Mixed.away,stable,pairs,apart,ab,ac,bc]
  omega

private theorem move_box (box : s (dst+1) = some (.box (.num .u8 x))) :
    operand s (.move (dst+1)) = some (.box (.num .u8 x),setSlot s (dst+1) none) := by
  simp [operand,readSlot,box,Value.num,Value.allowed,Value.mustCopy,guard]
  rfl

theorem prepare_ok (base : State sizes s a) (checked : Checked g s dst k)
    (box : s (dst+1) = some (.box (.num .u8 x))) (far : 4 < dst)
    (ord : g.Ordered) (fit : g.Fits sizes limit) (inside : k < limit) :
    ∃ e, Mixed.prepare s (g.plan dst) = some (Mixed.caller s (g.plan dst),e) ∧
      e 0 = some (.array (part (a g.a) k g.hiA)) ∧
      e 1 = some (.array (part (a g.b) k g.hiB)) ∧
      e 2 = some (.array (part (a g.c) k g.hiC)) ∧
      e 3 = some (.box (.num .u8 x)) := by
  obtain ⟨valid,fixed,separate⟩ := check_plan s ord far
  obtain ⟨ha,hb,hc,_⟩ := ord
  obtain ⟨⟨al,ah⟩,⟨bl,bh⟩,⟨cl,ch⟩⟩ := fit
  have savedBase := saved_state base far g
  have ok := saved_ranges checked
  have p := read_part 0 true (savedBase.root _ ha) (base.live _ ha) ok.left
    (by omega) (by rwa [base.size _ ha])
  have q := read_part 1 false (savedBase.root _ hb) (base.live _ hb) ok.shared
    (by omega) (by rwa [base.size _ hb])
  have r := read_part 2 true (savedBase.root _ hc) (base.live _ hc) ok.right
    (by omega) (by rwa [base.size _ hc])
  have ready : Mixed.Ready s (g.plan dst) := by
    refine ⟨valid,?_,separate,fixed,?_⟩
    · intro b mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,_,move_box box⟩
    · intro l mem
      simp only [Call.plan,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_,p⟩
      · exact ⟨_,q⟩
      · exact ⟨_,r⟩
  obtain ⟨e,prep,bindings⟩ := ready.prepare
  have lookup {l : Loan} {v : Value} (mem : l ∈ (g.plan dst).loans)
      (hit : read (Mixed.caller s (g.plan dst)) l = some v) :
      e l.formal = some v := by
    obtain ⟨y,found,slot⟩ := bindings.loans _ mem
    rwa [← hit,found]
  obtain ⟨v,t,run,seen⟩ := bindings.values (3,.move (dst+1)) List.mem_cons_self
  change operand s (.move (dst+1)) = _ at run
  rw [move_box box] at run
  cases run
  exact ⟨e,prep,lookup List.mem_cons_self p,
    lookup (List.mem_cons_of_mem _ List.mem_cons_self) q,
    lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) r,seen⟩

end Makoto.S1.Chain
