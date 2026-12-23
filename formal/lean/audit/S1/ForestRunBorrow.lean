import ForestRunRanges
import ForestDecodePlans

/-! Move exactly one box and borrow three slices from distinct roots.
The moved slot cannot alias an endpoint or an array. All slice reads
refer to the same post-move frame. -/
namespace Makoto.S1.Forest

open Chain (Ends part spanOf)
open Loans

variable {s t : Frame} {ns : List Nat} {a : Roots} {g : Call} {b : Arg}
  {dst slot k : Nat} {layout : Layout} {x : Int}

def Call.arranged (g : Call) (dst : Nat) (o : Layout) : Mixed.Plan :=
  ⟨5,none,[(3,.move (dst+1))],
    [⟨0,⟨g.a.root,[.range (dst+2+o.a) (dst+2+o.a+1)]⟩,true,true⟩,
     ⟨1,⟨g.b.root,[.range (dst+2+o.b) (dst+2+o.b+1)]⟩,false,true⟩,
     ⟨2,⟨g.c.root,[.range (dst+2+o.c) (dst+2+o.c+1)]⟩,true,true⟩],[]⟩

theorem saved (g : Call) (s : Frame) (dst i : Nat) :
    Mixed.caller s (g.arranged dst layout) i = if dst+1 = i then none else s i := by
  simp [Mixed.caller,Mixed.Plan.moved,Call.arranged,Mixed.moving]

theorem State.saved (base : State ns s a) (far : ns.length ≤ dst) (g : Call) :
    State ns (Mixed.caller s (g.arranged dst layout)) a :=
  base.agree fun _ _ => by rw [Forest.saved,if_neg (by omega)]

theorem Checked.saved (ok : Checked g s dst k layout) :
    Checked g (Mixed.caller s (g.arranged dst layout)) dst k layout := by
  have fixed (i : Nat) (lt : dst+1 < i) : Mixed.caller s (g.arranged dst layout) i = s i := by
    rw [Forest.saved,if_neg (by omega)]
  exact ⟨ok.first.agree (fixed _ (by omega)) (fixed _ (by omega)),
    ok.shared.agree (fixed _ (by omega)) (fixed _ (by omega)),
    ok.third.agree (fixed _ (by omega)) (fixed _ (by omega))⟩

def Arg.view (b : Arg) (a : Roots) (k : Nat) := part (a b.root) (k+b.lo) (k+b.hi)

theorem Arg.view_live (ord : b.Bounded ns.length) (base : State ns s a) (k : Nat) :
    allowedAll .read (b.view a k) = true :=
  Chain.part_live ((base.typed _ ord.1).live .read)

theorem Arg.view_size (ord : b.Bounded ns.length) (base : State ns s a) (fit : b.Fits ns k) :
    0 < (b.view a k).length :=
  Chain.part_size (Nat.add_lt_add_left fit.1 _) (by rw [base.len _ ord.1]; exact fit.2)

private theorem read_view (i : Nat) (ex : Bool) (base : State ns s a)
    (ends : Ends s slot (k+b.lo) (k+b.hi)) (ord : b.Bounded ns.length) (fit : b.Fits ns k) :
    read s (Window.slice b.root i (spanOf slot (k+b.lo) (k+b.hi)) ex) =
      some (.array (b.view a k)) := by
  rw [Window.read_slice (base.root _ ord.1) ends.1 ends.2
    (Nat.le_of_lt (Nat.add_lt_add_left fit.1 k)) (by rw [base.len _ ord.1]; exact fit.2)]
  exact if_pos (Arg.view_live ord base k)

private theorem valid (s : Frame) {n : Nat} (ord : g.Bounded n) (far : n ≤ dst) :
    (g.arranged dst layout).check s = true ∧ stable (g.arranged dst layout).loans = true ∧
    pairs (Mixed.caller s (g.arranged dst layout)) (g.arranged dst layout).loans = true := by
  obtain ⟨⟨la,_⟩,⟨lb,_⟩,⟨lc,_⟩,ab,ac,bc⟩ := ord
  simp [Call.arranged,Mixed.Plan.check,Mixed.Plan.formals,Mixed.independent,Mixed.isolated,
    Mixed.away,stable,pairs,apart,ab,ac,bc]
  omega

theorem prepare_ok (base : State ns s a) (checked : Checked g s dst k layout)
    (box : s (dst+1) = some (.box (.num .u8 x))) (far : ns.length ≤ dst)
    (ord : g.Bounded ns.length) (fit : g.Fits ns k) :
    ∃ e, Mixed.prepare s (g.arranged dst layout) = some (Mixed.caller s (g.arranged dst layout),e) ∧
      e 0 = some (.array (g.a.view a k)) ∧ e 1 = some (.array (g.b.view a k)) ∧
      e 2 = some (.array (g.c.view a k)) ∧ e 3 = some (.box (.num .u8 x)) := by
  obtain ⟨check,fixed,separate⟩ := valid (layout := layout) s ord far
  have state := base.saved (layout := layout) far g
  have p := read_view 0 true state checked.saved.first ord.1 fit.1
  have q := read_view 1 false state checked.saved.shared ord.2.1 fit.2.1
  have r := read_view 2 true state checked.saved.third ord.2.2.1 fit.2.2
  have ready : Mixed.Ready s (g.arranged dst layout) := by
    refine ⟨check,?_,separate,fixed,?_⟩
    · intro v mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨.box (.num .u8 x),setSlot s (dst+1) none,?_⟩
      simp [operand,readSlot,box,Value.num,Value.allowed,Value.mustCopy,guard]
      rfl
    · intro l mem
      simp only [Call.arranged,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_,p⟩
      · exact ⟨_,q⟩
      · exact ⟨_,r⟩
  obtain ⟨e,prep,bindings⟩ := ready.prepare
  have lookup {l : Loan} {v : Value} (mem : l ∈ (g.arranged dst layout).loans)
      (hit : read (Mixed.caller s (g.arranged dst layout)) l = some v) : e l.formal = some v := by
    obtain ⟨y,found,slot⟩ := bindings.loans _ mem
    rwa [← hit,found]
  obtain ⟨_,hit,seen,_⟩ := bindings.transfer (n := 3) (i := dst+1) List.mem_cons_self
  exact ⟨e,prep,lookup List.mem_cons_self p,
    lookup (List.mem_cons_of_mem _ List.mem_cons_self) q,
    lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) r,
    seen.trans (hit.symm.trans box)⟩

end Makoto.S1.Forest
