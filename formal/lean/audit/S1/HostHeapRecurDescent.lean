import HostHeapCountPackage

/-! A rule for recursive procedures in the mixed host and heap
    interpreter. The active configuration includes both stacks. Each
    branch may choose a different smaller call after reading either
    stream. The caller must account for the cost of restoring its frame. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Job where
  p : Schema.Program
  f : Func
  obs : Obs
  b : Budget
  post : VC.Goal Window

structure Point where
  ctrl : Config Window
  data : State

def Job.runs (j : Job) (fuel : Nat) (x : Point) :=
  VC.generate machine j.p j.f j.obs j.b false j.post fuel x.ctrl x.data

def Job.Prefix (j : Job) (x : Point) (cost : Nat) (finish : Point → Prop) :=
  ∀ left, (∀ y, finish y → j.runs left y) → j.runs (left+cost) x

variable {j : Job} {x : Point} {d : Config Window} {cost : Nat} {finish : Point → Prop}

theorem here (atEnd : finish x) : j.Prefix x 0 finish :=
  fun _ k => k _ atEnd

theorem step {a : Advice} {m : Raw.Mark} {out : Bool → State}
    (room : spent machine j.b x.ctrl = false)
    (effect : ∀ grant, ∀ t : Machine.Choice j.obs,
      select (operation machine j.p j.f x.data x.ctrl.live.stack) grant t =
        .ok {data := out grant,advice := a})
    (control : Raw.step machine j.p j.b a x.ctrl = ⟨m,.running,d⟩)
    (shaped : ∀ grant, Calls.shape j.p (out grant).calls = true)
    (later : ∀ grant, j.Prefix ⟨d,out grant⟩ cost finish) :
    j.Prefix x (cost+1) finish := by
  intro left k
  change VC.generate _ _ _ _ _ _ _ (left+cost+1) _ _
  rw [VC.generate,VC.step,if_neg (by rw [room];decide)]
  intro grant t
  change VC.follow machine j.p j.b false j.post _ x.ctrl
    (select (operation machine j.p j.f x.data x.ctrl.live.stack) grant t)
  rw [effect]
  simp only [VC.follow,control]
  exact ⟨shaped grant,later grant left k⟩

variable {A : Type} {start : A → Point} {endAt : A → Point → Prop}
    {height price : A → Nat}

/-- A prefix reaches the entry of the recursive call. A suffix
    transports every possible result of the callee to a caller result. -/
def Descent (j : Job) (start : A → Point) (endAt : A → Point → Prop)
    (height price : A → Nat) (a : A) :=
  ∃ pre, pre ≤ price a ∧ j.Prefix (start a) pre fun y =>
    ∃ child tail, start child = y ∧ height child < height a ∧
      pre + price child + tail = price a ∧
      ∀ z, endAt child z → j.Prefix z tail (endAt a)

theorem recursion (base : ∀ a, height a = 0 → j.Prefix (start a) (price a) (endAt a))
    (smaller : ∀ a, 0 < height a → Descent j start endAt height price a)
    (a : A) : j.Prefix (start a) (price a) (endAt a) := by
  induction a using (measure height).wf.induction with
  | h a ih =>
    rcases Nat.eq_zero_or_pos (height a) with zero|pos
    · exact base a zero
    obtain ⟨pre,enough,enter⟩ := smaller a pos
    intro left k
    rw [show left+price a = left+(price a-pre)+pre by omega]
    apply enter
    rintro _ ⟨child,tail,rfl,less,time,returning⟩
    rw [show left+(price a-pre) = left+tail+price child by omega]
    apply ih child less
    exact fun z ok => returning z ok left k


#print axioms here
#print axioms step
#print axioms recursion

end Makoto.S1.HostReserve.VC.Recur
