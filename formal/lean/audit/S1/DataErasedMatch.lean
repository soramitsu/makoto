import DataErasedVerify

/-! For static flow only, give a proof-only conditional, local proof,
    universal assertion, assumption or array snapshot a single ghost instruction at
    the same site. The full original instruction generates the goals and
    checks the source, destination and version of each snapshot. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

def slotOf : Stmt → Stmt
  | ⟨.Ghost (.If cond ..),site,span⟩ | ⟨.Ghost (.AssertBy cond ..),site,span⟩
  | ⟨.Ghost (.Assume cond),site,span⟩
  | ⟨.Ghost (.AssertForall _ _ cond _),site,span⟩ =>
    ⟨.Ghost (.Assert cond .Auto),site,span⟩
  | ⟨.Ghost (.Match ..),site,span⟩ =>
    ⟨.Ghost (.Assert ⟨.Bool true,.Bool,span⟩ .Auto),site,span⟩
  | ⟨.Ghost (.Let dst v),site,span⟩ =>
    let k := if (Snapshot.source v).isSome then GhostKind.Assert ⟨.Bool true,.Bool,span⟩ .Auto
      else .Let dst v
    ⟨.Ghost k,site,span⟩
  | x => x

def slots (w : Window) : Window := ⟨w.body.map slotOf,w.pc⟩

theorem stable (p : Program) (a : Advice) (f : Func) (s : Store) (x : Stmt) :
    (slotOf x).site = x.site ∧ locking (slotOf x) = locking x ∧
    plan p a (slotOf x) = plan p a x ∧
    Full.perform f s (slotOf x).kind = Full.perform f s x.kind ∧
    Calls.inside f s (slotOf x).kind = Calls.inside f s x.kind := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | skip
  case Ghost g => cases g <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem mapped (w : Window) : machine.fetch (slots w) =
    (machine.fetch w).map (fun (x,v) => (slotOf x,slots v)) := by
  simp [machine,advance,slots,List.getElem?_map,Function.comp_def]

inductive Slice : Window → Window → Prop where
  | same (w) : Slice w w
  | projected (w) : Slice w (slots w)

inductive Chain : Spine Window → Spine Window → Prop where
  | nil : Chain [] []
  | block {w v k l} (cursor : Slice w v) (tail : Chain k l) :
    Chain (.block w::k) (.block v::l)
  | loop {k l} (x ph first) (tail : Chain k l) :
    Chain (.loop x ph first::k) (.loop x ph first::l)

inductive FrameLink : Frame Window → Frame Window → Prop where
  | link {k l fid waited unlock} (stack : Chain k l) :
    FrameLink ⟨fid,k,waited,unlock⟩ ⟨fid,l,waited,unlock⟩

inductive Frames : List (Frame Window) → List (Frame Window) → Prop where
  | nil : Frames [] []
  | cons {x y u v} (live : FrameLink x y) (tail : Frames u v) : Frames (x::u) (y::v)

inductive Linked : Config Window → Config Window → Prop where
  | link {x y u v ticks} (live : FrameLink x y) (saved : Frames u v) :
    Linked ⟨x,u,ticks⟩ ⟨y,v,ticks⟩

inductive Jump : Except Trap (Spine Window) → Except Trap (Spine Window) → Prop where
  | both {k l} (stack : Chain k l) : Jump (.ok k) (.ok l)
  | bad (why) : Jump (.error why) (.error why)

variable {k l : Spine Window} {c z : Config Window}

theorem jump (h : Chain k l) (leave : Bool) (d : Nat) :
    Jump (unwind leave d k) (unwind leave d l) := by
  induction h generalizing d with
  | nil => exact .bad _
  | block _ _ ih => exact ih d
  | loop x ph first h ih =>
    cases d with
    | succ d => exact ih d
    | zero =>
      cases ph with
      | head => exact .bad _
      | top | body =>
        cases leave
        · exact .both (.loop _ _ _ h)
        · exact .both h

theorem sameCost (h : Chain k l) : k.map cost = l.map cost := by
  induction h with
  | nil => rfl
  | block _ _ ih | loop _ _ _ _ ih => simp [cost,ih]

theorem billing {a b} (h : FrameLink a b) : bill a = bill b := by
  cases h with | link chain => simp [bill,sameCost chain]

theorem ranked (h : Linked c z) (b : Budget) : rank b c = rank b z := by
  cases h with
  | link live saved =>
    have savedCost : ∀ {u v}, Frames u v → u.map bill = v.map bill := by
      intro u v all
      induction all with
      | nil => rfl
      | cons left _ ih => simp [billing left,ih]
    simp [rank,Raw.charge,billing live,savedCost saved]

#print axioms stable
#print axioms mapped
#print axioms jump
#print axioms ranked
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
