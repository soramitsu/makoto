import HostProjectedLengthAdmission

/-! A change to the reserve capacity or backing name preserves the
    complete logical value, even below records, arrays and boxes. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

def rebuild : Kind → List Goal.Image → Goal.Image
  | .box _,[x] => x
  | k,xs => .node ((Goal.label k).getD .unit) xs

theorem rebuilt (kind : Kind) (xs : List Full.Value) :
    Goal.image (.node kind xs) = rebuild kind (xs.map Goal.image) := by
  cases kind <;> try simp only [Goal.image,rebuild]
  cases xs with
  | nil => simp [Goal.image]
  | cons x xs => cases xs <;> simp [Goal.image]

theorem replaceImage {path : List Nat} {before after : Full.Value}
    (read : Full.get path v = some before) (put : patch path v after = some w)
    (equal : Goal.image before = Goal.image after) : Goal.image v = Goal.image w := by
  induction path generalizing v w with
  | nil => cases read; cases put; exact equal
  | cons i path ih =>
    obtain ⟨kind,xs⟩ := v
    cases atSlot : xs[i]? with
    | none => simp [Full.get,atSlot] at read
    | some x =>
      simp only [Full.get,patch,atSlot,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read put
      obtain ⟨y,write,rfl⟩ := put
      have unchanged := ih read write
      rw [rebuilt,rebuilt,List.map_set,← unchanged]
      have same : (xs.map Goal.image).set i (Goal.image x) = xs.map Goal.image := by
        apply List.ext_getElem?
        intro k
        by_cases eq : k = i
        · subst k
          have enough : i < xs.length := (List.getElem?_eq_some_iff.mp atSlot).choose
          simp [enough,(List.getElem?_eq_some_iff.mp atSlot).choose_spec]
        exact List.getElem?_set_ne (Ne.symm eq)
      rw [same]

def Back (s t : Store) (src : Lengths.Origin) : Prop :=
  ∀ i j, src i = some j →
    (t.locals[i]?).map Goal.image = (s.locals[j]?).map Goal.image

def kill (i : Nat) : Lengths.Origin := fun l => if i = l then none else some l

theorem reserve {plan : Plan} {x : Input} {choice : Decision} {fresh : Nat}
    (access : Access s plan x) (write : Wrote s t plan x choice fresh) :
    Back s t (kill plan.dst) := by
  intro i j fact
  unfold kill at fact
  split at fact <;> try contradiction
  rename_i ne
  cases fact
  by_cases atRoot : i = plan.target.localId
  · obtain ⟨old,get⟩ := atPlace access.found
    obtain ⟨w,a,b,patching,put,out,rfl⟩ := write
    have agreed : Goal.image x.before = Goal.image (x.after plan choice fresh) := by
      simp [Input.before,Input.after,Input.site,Site.value,Goal.image,Goal.label]
    have next := replaceImage get patching agreed
    have hit : b.locals[i]? = some w := by rw [Static.slotNe out (Ne.symm ne),atRoot,Static.slotEq put]
    change (b.locals[i]?).map _ = _
    rw [hit,atRoot,old,Option.map_some,Option.map_some,next]
  rw [write.slots.2.1 i (Ne.symm ne) atRoot]

#print axioms rebuilt
#print axioms replaceImage
#print axioms reserve
end Makoto.S1.HostReserve.Projected.Post
