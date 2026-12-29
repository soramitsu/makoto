import DataErasedVerify

/-! For static flow only, give a proof-only conditional, local proof,
    universal assertion, assumption, scalar binding or sequence snapshot one ghost tick.
    Descend through conditionals, loops, and switch arms. The original
    instructions still generate their own goals and snapshot checks. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

mutual
def slotOf : Stmt → Stmt
  | ⟨.If c left right,site,span⟩ =>
    ⟨.If c (slotsOf left) (slotsOf right),site,span⟩
  | ⟨.While h c inv dec b flag,site,span⟩ =>
    ⟨.While (slotsOf h) c inv dec (slotsOf b) flag,site,span⟩
  | ⟨.Switch o as,site,span⟩ => ⟨.Switch o (slotArms as),site,span⟩
  | ⟨.Ghost (.If cond ..),site,span⟩ | ⟨.Ghost (.AssertBy cond ..),site,span⟩
  | ⟨.Ghost (.Assume cond),site,span⟩
  | ⟨.Ghost (.AssertForall _ _ cond _),site,span⟩ =>
    ⟨.Ghost (.Assert cond .Auto),site,span⟩
  | ⟨.Ghost (.Match ..),site,span⟩ =>
    ⟨.Ghost (.Assert ⟨.Bool true,.Bool,span⟩ .Auto),site,span⟩
  | ⟨.Ghost (.Let dst v),site,span⟩ =>
    let k := if (Snapshot.source v).isSome || (Subrange.source v).isSome || Binding.supported v.ty then
        GhostKind.Assert ⟨.Bool true,.Bool,span⟩ .Auto
      else .Let dst v
    ⟨.Ghost k,site,span⟩
  | x => x

def slotsOf : List Stmt → List Stmt
  | [] => []
  | x::xs => slotOf x :: slotsOf xs

def slotArms : List SwitchArm → List SwitchArm
  | [] => []
  | ⟨pat,body⟩::as => ⟨pat,slotsOf body⟩ :: slotArms as
end

theorem slotsOf_eq (xs : List Stmt) : slotsOf xs = xs.map slotOf := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [slotsOf,List.map_cons,ih]

theorem patterns (as : List SwitchArm) : (slotArms as).map (·.pattern) = as.map (·.pattern) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a
    simp only [slotArms,List.map_cons,ih]

theorem armAt (as : List SwitchArm) (i : Nat) :
    (slotArms as)[i]? = (as[i]?).map fun a => ⟨a.pattern,a.body.map slotOf⟩ := by
  induction as generalizing i with
  | nil => simp [slotArms]
  | cons a as ih =>
    cases a
    cases i <;> simp [slotArms,slotsOf_eq,ih]

def slots (w : Window) : Window := ⟨w.body.map slotOf,w.pc⟩

def repeatBody (x : Loop) : Loop := {x with head := x.head.map slotOf,body := x.body.map slotOf}

inductive PairedPlan : Raw.Op → Raw.Op → Prop where
  | same (op) : PairedPlan op op
  | iteration (x) : PairedPlan (.loop x) (.loop (repeatBody x))
  | entered (code) : PairedPlan (.enter code) (.enter (code.map slotOf))

theorem selected (p : Program) (a : Advice) (o : Operand) (as : List SwitchArm) (site : Nat) (span : Span) :
    PairedPlan (plan p a ⟨.Switch o as,site,span⟩) (plan p a ⟨.Switch o (slotArms as),site,span⟩) := by
  simp only [plan,armAt]
  split
  · exact .same _
  cases h : as[a.arm]? with
  | none => exact .same _
  | some arm => exact .entered arm.body

theorem stable (p : Program) (a : Advice) (f : Func) (s : Store) (x : Stmt) :
    (slotOf x).site = x.site ∧ locking (slotOf x) = locking x ∧
    PairedPlan (plan p a x) (plan p a (slotOf x)) ∧
    Full.perform f s (slotOf x).kind = Full.perform f s x.kind ∧
    Calls.inside f s (slotOf x).kind = Calls.inside f s x.kind := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | exact ⟨rfl,rfl,.same _,rfl,rfl⟩ | skip
  case If c left right =>
    refine ⟨rfl,rfl,?_,rfl,rfl⟩
    simp only [slotOf,plan,slotsOf_eq]
    split
    · exact .same _
    split <;> exact .entered _
  case While h c inv dec b flag =>
    refine ⟨rfl,rfl,?_,rfl,rfl⟩
    simp only [slotOf,slotsOf_eq,plan]
    exact .iteration ⟨site,h,c,inv,dec,b⟩
  case Switch o as =>
    refine ⟨rfl,rfl,selected _ _ _ _ _ _,?_,?_⟩
    · simp only [slotOf,Full.perform,patterns]
    · simp only [slotOf,Calls.inside,Full.perform,patterns]
  case Ghost g => cases g <;> exact ⟨rfl,rfl,.same _,rfl,rfl⟩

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

  | repeated {k l} (x ph first) (tail : Chain k l) :
    Chain (.loop x ph first::k) (.loop (repeatBody x) ph first::l)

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
  | loop x ph first h ih | repeated x ph first h ih =>
    cases d with
    | succ d => exact ih d
    | zero =>
      cases ph with
      | head => exact .bad _
      | top | body =>
        cases leave
        · first | exact .both (.loop _ _ _ h) | exact .both (.repeated _ _ _ h)
        · exact .both h

theorem sameCost (h : Chain k l) : k.map cost = l.map cost := by
  induction h with
  | nil => rfl
  | block _ _ ih | loop _ _ _ _ ih => simp [cost,ih]
  | repeated _ ph _ _ ih => cases ph <;> simp [cost,ih]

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

#print axioms patterns
#print axioms armAt
#print axioms selected
#print axioms stable
#print axioms mapped
#print axioms jump
#print axioms ranked
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
