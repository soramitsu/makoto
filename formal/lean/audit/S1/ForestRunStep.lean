import ForestRunPut

/-! A completed allocation attempt advances the oracle exactly once.
On refusal the option is consumed and no argument is evaluated. On
success the helper consumes the box and both owning slots end empty. -/
namespace Makoto.S1.Forest

def Call.step (g : Call) (oracle : Heap.Oracle) (n src dst site : Nat)
    (s : Frame) (cursor : Nat) : Option (Frame × Nat) := do
  let ((grant,t),next) ← Chain.runBox (allocPlan n dst) dst s oracle cursor
  if grant then return (← Chain.invoke (g.plan dst) (← g.ranges site src dst t),next)
  return (t,next)

variable {s : Frame} {ns : List Nat} {a : Roots} {g : Call}
  {dst src n k : Nat} {x : Int}

private theorem move_option (empty : s dst = none) {y : Option Value}
    (allowed : (Value.optional y).allowed .read = true) :
    operand (setSlot s dst (some (.optional y))) (.move dst) = some (.optional y,s) := by
  have clear : setSlot (setSlot s dst (some (.optional y))) dst none = s := by
    funext j
    by_cases h : j = dst <;> simp [setSlot,h,empty]
  have opt : setSlot s dst (some (.optional y)) dst = some (.optional y) := if_pos rfl
  simp [operand,readSlot,opt,allowed,guard,Value.mustCopy,clear]

private theorem allocate (slot : s (n+1) = some (.num .u8 x))
    (free : s dst = none ∧ s (dst+1) = none) (oracle : Heap.Oracle) (cursor : Nat) :
    Chain.runBox (allocPlan n dst) dst s oracle cursor =
      some ((oracle cursor,if oracle cursor then
        setSlot s (dst+1) (some (.box (.num .u8 x))) else s),cursor+1) := by
  let e := setSlot (fun _ => none) 0 (some (.num .u8 x))
  have copied : operand s (.copy (n+1)) = some (.num .u8 x,s) := by
    simp [operand,readSlot,slot,Value.num,Value.allowed,guard]
  have valid : (allocPlan n dst).check s = true := by
    simp [Mixed.Plan.check,allocPlan,Mixed.Plan.formals,Mixed.independent,free.1]
  have prep : Mixed.prepare s (allocPlan n dst) = some (s,e) := by
    simp only [Mixed.prepare,valid]
    simp only [allocPlan,Mixed.stage,copied]
    rfl
  have seen : readSlot e 0 = some (.num .u8 x) := by
    simp [e,readSlot,setSlot,Value.num,Value.allowed,guard]
  have finish (v : Value) : Mixed.finish (allocPlan n dst) s e v =
      some (setSlot s dst (some v)) := rfl
  simp only [Chain.runBox,prep,seen,Heap.run,finish,Bind.bind,Option.bind]
  cases oracle cursor
  · have no := move_option (y := none) free.1 rfl
    change ((do
      let (v,f) ← operand (setSlot s dst (some (.optional none))) (.move dst)
      let p := Switch.Pattern.bind 1 [some (dst+1)]
      if Switch.acceptsPattern p v then return (true,← Switch.install (.move dst) p v f)
      guard (Switch.acceptsPattern .none v)
      return (false,← Switch.install (.move dst) .none v f)) : Option (Bool × Frame)).map
        (fun y => (y,cursor+1)) = _
    rw [no]
    rfl
  · let b := Value.box (.num .u8 x)
    have yes := move_option (y := some b) free.1 rfl
    have install : Switch.install (.move dst) (.bind 1 [some (dst+1)]) (.optional (some b)) s =
        some (setSlot s (dst+1) (some b)) := by
      simp [Switch.install,Switch.targets,Switch.fields,Switch.bindFields]
      change (match s (dst+1) with | none => true | some old => old.allowed .copy) = true
      rw [free.2]
    change ((do
      let (v,f) ← operand (setSlot s dst (some (.optional (some b)))) (.move dst)
      let p := Switch.Pattern.bind 1 [some (dst+1)]
      if Switch.acceptsPattern p v then return (true,← Switch.install (.move dst) p v f)
      guard (Switch.acceptsPattern .none v)
      return (false,← Switch.install (.move dst) .none v f)) : Option (Bool × Frame)).map
        (fun y => (y,cursor+1)) = _
    rw [yes]
    change ((do return (true,← Switch.install (.move dst) (.bind 1 [some (dst+1)])
        (.optional (some b)) s)) : Option (Bool × Frame)).map (fun y => (y,cursor+1)) = _
    rw [install]
    rfl

theorem Call.step_ok (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (base : State ns s a) (idx : s src = some (.num .usize k))
    (arg : s (ns.length+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (early : src < dst) (far : ns.length ≤ src) (tiny : ∀ n ∈ ns, n ≤ 65535)
    (ord : g.Bounded ns.length) (fit : g.Fits ns k)
    (free : s dst = none ∧ s (dst+1) = none) :
    ∃ t, g.step oracle ns.length src dst site s cursor = some (t,cursor+1) ∧
      State ns t (if oracle cursor then g.changed k x a else a) ∧
      Delta ns.length (dst+2) (dst+14) s t := by
  have alloc := allocate arg free oracle cursor
  cases grant : oracle cursor
  · exact ⟨s,by simp [step,alloc,grant],base,Delta.refl⟩
  let v := setSlot s (dst+1) (some (.box (.num .u8 x)))
  have store : State ns v a := base.slot _ (by omega)
  have fixed (j : Nat) (h : j ≠ dst+1) : v j = s j := slot_frame _ _ h
  obtain ⟨u,run,stored,checked,stable⟩ := ranges_ok site store
    ((fixed src (by omega)).trans idx) early far tiny ord fit
  have pack : u (dst+1) = some (.box (.num .u8 x)) :=
    (stable.off _ (by omega) (by omega)).trans (if_pos rfl)
  obtain ⟨t,_,_,call,_,_,_,_,_,_,state,keep,gone⟩ :=
    invoke_ok stored checked pack (by omega) ord fit small
  refine ⟨t,?_,state,?_,?_⟩
  · unfold v at run
    simp [step,alloc,grant,run,call]
  · intro j high off
    by_cases owned : j = dst+1
    · subst j
      exact gone.trans free.2.symm
    exact (keep j high owned).trans ((stable.off j high off).trans (fixed j owned))
  · intro j high
    by_cases owned : j = dst+1
    · subst j
      exact .inl (gone.trans free.2.symm)
    rw [keep j high owned,← fixed j owned]
    exact stable.scalar j high

end Makoto.S1.Forest
