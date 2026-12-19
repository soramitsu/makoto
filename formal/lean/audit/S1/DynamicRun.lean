import DynamicRules
import DynamicStep

/-! Frame semantics for the three decoded control structures. The budget
only counts loop tests or recursive entries. The result theorem quantifies
over all budgets larger than the input, with no fixed depth limit. -/
namespace Makoto.S1.Dynamic
open Loans
set_option maxHeartbeats 2200000

abbrev Result := Except Fault Frame

def flagAt (site : Nat) (s : Frame) (i : Nat) : Except Fault Bool := do
  let (.scalar (.flag b),_) ← need ⟨6,site⟩ (operand s (.copy i))
    | throw ((⟨6,site⟩ : Makoto.S1.Site).fault "invalid-frame")
  return b

def applyAt (m : Mode) (site src dst x : Nat) (s : Frame) : Result :=
  match m with
  | .element => elementStep site src dst x s
  | .slice hi 0 => windowStep site src dst (dst+1) hi x s
  | .slice _ (_+1) => .error ((⟨5,0⟩ : Makoto.S1.Site).fault "unsupported-store")

def rootLoan := projected 0 0 []

def pass (s : Frame) : Result := do
  let (j,caller) ← need ⟨6,5⟩ (operand s (.copy 3))
  need ⟨6,5⟩ (snapshot caller (setSlot (fun _ => none) 1 (some j)) [rootLoan])

def resumeAt (s t : Frame) := need ⟨6,5⟩ (restore t [rootLoan] s)

def guarded (m : Mode) (x limit : Nat) (s : Frame) : Result := do
  let t ← execute ⟨6,0⟩ s (.bind 2 (.binary .lt (.copy 1) (.const (.num .usize limit))))
  if ← flagAt 1 t 2 then applyAt m 2 1 3 x t else return t

def rounds (m : Mode) (x d : Nat) : Nat → Frame → Result
  | 0, _ => .error ((⟨6,1⟩ : Makoto.S1.Site).fault "cut")
  | fuel+1, s => do
    let t ← execute ⟨6,2⟩ s (.bind 3 (.binary .gt (.copy 2) (.const (.num .usize 0))))
    if ← flagAt 1 t 3 then
      let u ← execute ⟨6,3⟩ t (.bind 4 (.binary .sub (.copy 2) (.const (.num .usize d))))
      let v ← execute ⟨6,4⟩ u (.assign ⟨2,[]⟩ (.copy 4))
      rounds m x d fuel (← applyAt m 5 2 5 x v)
    else return t

def descent (m : Mode) (x d : Nat) : Nat → Frame → Result
  | 0, _ => .error ((⟨6,5⟩ : Makoto.S1.Site).fault "cut")
  | fuel+1, s => do
    let t ← execute ⟨6,0⟩ s (.bind 2 (.binary .gt (.copy 1) (.const (.num .usize 0))))
    if ← flagAt 1 t 2 then
      let u ← execute ⟨6,2⟩ t (.bind 3 (.binary .sub (.copy 1) (.const (.num .usize d))))
      let v ← applyAt m 3 3 4 x u
      let out ← descent m x d fuel (← pass v)
      resumeAt v out
    else return t

def Shape.run (q : Shape) (s : Frame) (fuel : Nat) : Result :=
  match q.form with
  | .branch l => guarded q.mode q.x l s
  | .loop _ _ d => do
    let t ← execute ⟨6,0⟩ s (.bind 2 (.use (.copy 1)))
    rounds q.mode q.x d fuel t
  | .recur _ d => descent q.mode q.x d fuel s

def Live (xs : List Value) := ∀ x ∈ xs, x.allowed .read = true

def Stable (s t : Frame) := t 1 = s 1 ∧ ∀ j, 7 ≤ j → t j = s j

def Complete (s : Frame) (k : Nat) (run : Nat → Result) (ys : List Value) :=
  ∃ t, (∀ fuel, k < fuel → run fuel = .ok t) ∧ t 0 = some (.array ys) ∧ Stable s t

def painted (x : Nat) : Nat → List Value → List Value
  | 0, xs => xs
  | k+1, xs => painted x k (xs.set k (.num .u8 x))

variable {s t u : Frame} {xs : List Value} {k x high site src dst : Nat} {m : Mode}

theorem painted_exact (inside : k ≤ xs.length) :
    (painted x k xs).length = xs.length ∧ ∀ i, (painted x k xs)[i]? =
      if i < k then some (.num .u8 x) else xs[i]? := by
  induction k generalizing xs with
  | zero => simp [painted]
  | succ k ih =>
    obtain ⟨size,all⟩ := ih (xs := xs.set k (.num .u8 x)) (by simp; omega)
    rw [painted]
    refine ⟨by simpa using size,fun i => ?_⟩
    rw [all]
    by_cases eq : i = k
    · subst i
      simp [List.getElem?_set_self (show k < xs.length by omega)]
    · rw [List.getElem?_set_ne (by omega)]
      split <;> split <;> first | rfl | omega

theorem Live.written (h : Live xs) : Live (xs.set k (.num .u8 x)) := by
  intro y hy
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hy
  by_cases eq : k = i
  · subst i
    have inside := (List.getElem?_eq_some_iff.mp hi).choose
    rw [List.length_set] at inside
    rw [List.getElem?_set_self inside] at hi
    cases hi
    rfl
  · rw [List.getElem?_set_ne eq] at hi
    exact h _ (List.mem_of_getElem? hi)

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.1.trans a.1,fun i hi => (b.2 i hi).trans (a.2 i hi)⟩

theorem flagAt_ok {i : Nat} {b : Bool} (h : s i = some (.scalar (.flag b))) :
    flagAt site s i = .ok b := by
  simp [flagAt,operand,readSlot,h,Value.allowed,need,guard]
  rfl

theorem applyAt_ok (first : m.first) (small : x < 256)
    (base : s 0 = some (.array xs)) (live : Live xs)
    (idx : s src = some (.num .usize k))
    (low : k < m.top xs.length) (up : m.top xs.length ≤ xs.length)
    (size : xs.length ≤ 65535) (free : 3 ≤ dst ∧ dst ≤ 5) :
    ∃ t, applyAt m site src dst x s = .ok t ∧
      t 0 = some (.array (xs.set k (.num .u8 x))) ∧ Stable s t ∧
      ∀ i, 0 < i → i < dst → t i = s i := by
  cases m with
  | element =>
    change k < xs.length at low
    rw [applyAt,elementStep_ok site base live idx low (by omega) small (by omega)]
    refine ⟨_,rfl,if_pos rfl,⟨?_,?_⟩,?_⟩ <;> intros <;>
      simp only [setSlot] <;> (repeat' split) <;> first | rfl | omega
  | slice hi pos =>
    change pos = 0 at first
    subst pos
    change k < hi at low
    change hi ≤ xs.length at up
    rw [applyAt,windowStep_ok site base live idx low up (by omega) small
      (by omega) (by omega) (by omega)]
    refine ⟨_,rfl,if_pos rfl,⟨?_,?_⟩,?_⟩ <;> intros <;>
      simp only [setSlot] <;> (repeat' split) <;> first | rfl | omega

theorem pass_ok (base : s 0 = some (.array xs)) (live : Live xs)
    (idx : s 3 = some (.num .usize k)) :
    ∃ input, pass s = .ok input ∧ input 0 = some (.array xs) ∧ input 1 = some (.num .usize k) := by
  have copy : operand s (.copy 3) = some (.num .usize k,s) := by
    simp [operand,readSlot,idx,Value.allowed,Value.num,guard]
  have ok : read s rootLoan = some (.array xs) := by
    simp [Loans.read,rootLoan,projected,readView,view,base,descend,Value.allowed,allowed_all_iff.mpr live,guard]
  let seed := setSlot (fun _ => none) 1 (some (.num .usize k))
  have saved := snapshot_one (seed := seed) rfl ok
  unfold seed at saved
  refine ⟨setSlot seed 0 (some (.array xs)),?_,rfl,rfl⟩
  simp only [pass,copy,need,Bind.bind,Except.bind,saved]
  rfl

theorem resume_ok (s : Frame) (out : t 0 = some (.array xs)) :
    resumeAt s t = .ok (setSlot s 0 (some (.array xs))) := by
  have back : restore t [rootLoan] s = some (setSlot s 0 (some (.array xs))) := by
    change (t 0).bind (fun z => (assign s ⟨0,[]⟩ z).bind some) = _
    rw [out]
    rfl
  rw [resumeAt,back]
  rfl

end Makoto.S1.Dynamic
