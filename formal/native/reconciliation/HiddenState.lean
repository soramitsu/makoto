import SegmentRetail

/-!
A sufficient condition for omitting machine state from an ARM64 checkpoint.

An instruction is an adaptive tree over hidden cells. Visible registers,
flags, PC and the observed memory map are available at decode time. All
other dependencies have to go through the tree. A demand can affect the
visible result, a fault, an address, or subsequent control flow. A private
update is a total function of an ordered list of cell contents. In
particular an update that never reaches a demand can depend on secrets.

The proofs compute dependencies backwards along the actual path and then
simulate forwards. No alternate execution is supplied as evidence.
Applying this to the generated Sail model still requires a faithful decoder,
a complete account of hidden dependencies, and the stated profile checks.
Memory byte masks alone do not provide these facts.
-/
namespace NiuePay.HiddenState
open SegmentReplay
set_option autoImplicit false

/-- Configuration includes all fixed feature and environment inputs.
Physical bytes here are those absent from the visible memory projection.
Variable internal cells include private temporaries and cycle counters. -/
inductive Cell where
  | control (index : Nat)
  | physical (address : Addr)
  | privateCell (index : Nat)
  | reg (index : Nat)
  deriving DecidableEq

abbrev Store := Cell → Nat
abbrev Mask := Cell → Prop
def Agree (keep : Mask) (x y : Store) : Prop := ∀ k, keep k → x k = y k

inductive Action where
  | demand (k : Cell)
  | assign (k : Cell) (args : List Cell)

/-- A key overwritten before use contributes no initial dependency.
The arguments of an update are needed only for a live destination. -/
def need : List Action → Mask → Mask
  | [], keep => keep
  | .demand k :: xs, keep => fun j => j = k ∨ need xs keep j
  | .assign k args :: xs, keep => fun j =>
      (j ≠ k ∧ need xs keep j) ∨ (need xs keep k ∧ j ∈ args)

theorem append (a b : List Action) (keep : Mask) :
    need (a ++ b) keep = need a (need b keep) := by
  induction a with
  | nil => rfl
  | cons act a ih => cases act <;> simp only [List.cons_append, need, ih]

def update (x : Store) (k : Cell) (args : List Cell) (f : List Nat → Nat) : Store :=
  fun j => if j = k then f (args.map x) else x j

theorem assign {k : Cell} {args : List Cell} {x y : Store} {keep : Mask}
    (eq : Agree (need [.assign k args] keep) x y) (f : List Nat → Nat) :
    Agree keep (update x k args f) (update y k args f) := by
  intro j live
  unfold update
  split
  next same =>
    subst j
    have a : args.map x = args.map y := List.map_congr_left (fun i h => eq i (.inr ⟨live,h⟩))
    rw [a]
  next diff => exact eq j (.inl ⟨diff,live⟩)

/-- Branches, effective addresses, exceptions and visible writes can
depend on hidden inputs only by passing through a demand. An update's
right hand side cannot inspect the store except through its arguments. -/
inductive Code where
  | done (v : View)
  | fault
  | ask (k : Cell) (next : Nat → Code)
  | put (k : Cell) (args : List Cell) (f : List Nat → Nat) (next : Code)

abbrev Reply := Option (View × Store)

def eval : Code → Store → List Action × Reply
  | .done v, x => ([], some (v,x))
  | .fault, _ => ([], none)
  | .ask k next, x =>
    let r := eval (next (x k)) x
    (.demand k :: r.1, r.2)
  | .put k args f next, x =>
    let r := eval next (update x k args f)
    (.assign k args :: r.1, r.2)

def Same (keep : Mask) : Reply → Reply → Prop
  | none, none => True
  | some (v, x), some (w, y) => v = w ∧ Agree keep x y
  | _, _ => False

theorem evaluate (p : Code) (x y : Store) (keep : Mask)
    (eq : Agree (need (eval p x).1 keep) x y) :
    (eval p x).1 = (eval p y).1 ∧ Same keep (eval p x).2 (eval p y).2 := by
  induction p generalizing x y with
  | done => exact ⟨rfl,rfl,eq⟩
  | fault => exact ⟨rfl,trivial⟩
  | ask k next ih =>
    have read : x k = y k := eq k (.inl rfl)
    have h := ih (x k) x y (fun j h => eq j (.inr h))
    simp only [eval, ← read]
    exact ⟨congrArg (List.cons _) h.1, h.2⟩
  | put k args f next ih =>
    have h := ih (update x k args f) (update y k args f) (assign eq f)
    exact ⟨congrArg (List.cons _) h.1, h.2⟩

/-- The frame property concerns every assignment, including a write that
would be undone before the end of the instruction. -/
def Preserved (fixed : Mask) (xs : List Action) : Prop :=
  ∀ k args, .assign k args ∈ xs → ¬fixed k

theorem frame {p : Code} {x y : Store} {v : View} {fixed : Mask}
    (stores : Preserved fixed (eval p x).1) (ok : (eval p x).2 = some (v,y)) :
    Agree fixed y x := by
  induction p generalizing x with
  | done =>
    have a := Option.some.inj ok
    have eq : x = y := (Prod.mk.inj a).2
    exact fun k _ => congrFun eq.symm k
  | fault => cases ok
  | ask k next ih =>
    exact ih (x k) (x := x)
      (fun j args h => stores j args (List.mem_cons_of_mem _ h)) ok
  | put k args f next ih =>
    have free : ¬fixed k := stores k args List.mem_cons_self
    have h := ih (x := update x k args f)
      (fun j a h => stores j a (List.mem_cons_of_mem _ h)) ok
    intro j keep
    have diff : j ≠ k := fun e => free (e ▸ keep)
    exact (h j keep).trans (if_neg diff)

variable {S : Type}

structure Decoder (S : Type) where
  cells : S → Store
  code : View → Code

variable {m : Machine S} {d : Decoder S}

def observe (m : Machine S) (d : Decoder S) (s : S) := (m.view s, d.cells s)

/-- A unary semantics obligation, including faults and the new hidden
contents. This must hold for each decoded instruction on the full domain.
It is not a comparison of two executions. -/
def Faithful (m : Machine S) (d : Decoder S) : Prop :=
  ∀ s, (m.step s).map (observe m d) = (eval (d.code (m.view s)) (d.cells s)).2

def actions (m : Machine S) (d : Decoder S) (s : S) :=
  (eval (d.code (m.view s)) (d.cells s)).1

theorem one (faithful : Faithful m d) {s a : S} {keep : Mask}
    (same : m.view s = m.view a)
    (eq : Agree (need (actions m d s) keep) (d.cells s) (d.cells a)) :
    actions m d s = actions m d a ∧
    Same keep ((m.step s).map (observe m d)) ((m.step a).map (observe m d)) := by
  rw [faithful, faithful]
  unfold actions
  rw [← same]
  exact evaluate _ _ _ _ eq


def history (m : Machine S) (d : Decoder S) : Nat → S → List Action
  | 0, _ => []
  | n+1, s => actions m d s ++ match m.step s with
    | none => []
    | some t => history m d n t

/-- The dependency test is performed only on the reference execution.
It gives equality of visible state at every prefix, the same hidden access
sequence and the same faults, even when a private cell becomes live only
after earlier instructions have assigned it. -/
theorem replay (faithful : Faithful m d) {s a : S} {keep : Mask} {n : Nat}
    (same : m.view s = m.view a)
    (eq : Agree (need (history m d n s) keep) (d.cells s) (d.cells a)) :
    history m d n s = history m d n a ∧
    Same keep ((run m n s).map (observe m d)) ((run m n a).map (observe m d)) ∧
    ∀ i, i ≤ n → (run m i s).map m.view = (run m i a).map m.view := by
  induction n generalizing s a with
  | zero =>
    refine ⟨rfl,⟨same,eq⟩,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi, run, run, Option.map_some, Option.map_some, same]
  | succ n ih =>
    cases left : m.step s with
    | none =>
      simp only [history, left, List.append_nil] at eq
      obtain ⟨log,matchStep⟩ := one faithful same eq
      rw [left] at matchStep
      cases right : m.step a with
      | none =>
        refine ⟨by simp only [history,left,right,log],?_,?_⟩
        · rw [run, run, left, right]; trivial
        · intro i _
          cases i with
          | zero => exact congrArg some same
          | succ j => rw [run, run, left, right]
      | some b => rw [right] at matchStep; cases matchStep
    | some t =>
      simp only [history, left, append] at eq
      obtain ⟨log,matchStep⟩ := one faithful same eq
      rw [left] at matchStep
      cases right : m.step a with
      | none => rw [right] at matchStep; cases matchStep
      | some b =>
        rw [right] at matchStep
        have ready : m.view t = m.view b ∧
            Agree (need (history m d n t) keep) (d.cells t) (d.cells b) := matchStep
        obtain ⟨logs,final,all⟩ := ih ready.1 ready.2
        refine ⟨by simp only [history,left,right,log,logs],?_,?_⟩
        · rw [run, run, left, right]; exact final
        · intro i hi
          cases i with
          | zero => exact congrArg some same
          | succ j => rw [run, run, left, right]; exact all j (Nat.le_of_succ_le_succ hi)

theorem untouched (faithful : Faithful m d) {s t : S} {n : Nat} {fixed : Mask}
    (ok : run m n s = some t) (safe : Preserved fixed (history m d n s)) :
    Agree fixed (d.cells t) (d.cells s) := by
  induction n generalizing s with
  | zero =>
    have eq : s = t := Option.some.inj ok
    subst t
    exact fun _ _ => rfl
  | succ n ih =>
    rw [run] at ok
    cases h : m.step s with
    | none => rw [h] at ok; cases ok
    | some u =>
      rw [h, Option.bind_some] at ok
      simp only [history, h] at safe
      have out := (faithful s).symm
      rw [h, Option.map_some] at out
      have head : Agree fixed (d.cells u) (d.cells s) :=
        frame (fun k args mem => safe k args (List.mem_append_left _ mem)) out
      have tail := ih ok (fun k args mem => safe k args (List.mem_append_right _ mem))
      exact fun k hk => (tail k hk).trans (head k hk)


/-- The adapter fixes system controls and installs precisely twelve
eight-byte block descriptors. No other physical bytes are treated as
fixed hidden state. All visible bytes are still compared via View. -/
def Protected : Mask
  | .control _ => True
  | .physical a => 0x40000020 ≤ a.toNat ∧ a.toNat < 0x40000080
  | .privateCell _ | .reg _ => False

def Profile (m : Machine S) (d : Decoder S) (pin : Store) : Prop :=
  ∀ s, m.allowed s ↔ Agree Protected (d.cells s) pin

def Clean (xs : List Action) : Prop :=
  (∀ k, need xs (fun _ => False) k → Protected k) ∧ Preserved Protected xs

private theorem initial {pin : Store} {s a : S} (profile : Profile m d pin)
    (ready : m.allowed s) (other : m.allowed a) {xs : List Action}
    (clean : Clean xs) :
    Agree (need xs (fun _ => False)) (d.cells s) (d.cells a) := by
  intro k live
  have hk := clean.1 k live
  exact ((profile s).mp ready k hk).trans ((profile a).mp other k hk).symm

private theorem split {i n : Nat} (hi : i ≤ n) (m : Machine S) (d : Decoder S) (s : S) :
    ∃ rest, history m d n s = history m d i s ++ rest := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi]
    exact ⟨[],rfl⟩
  | succ n ih =>
    cases i with
    | zero => exact ⟨_,rfl⟩
    | succ i =>
      cases h : m.step s with
      | none => exact ⟨[],by simp only [history,h,List.append_nil]⟩
      | some t =>
        obtain ⟨rest,ea⟩ := ih (Nat.le_of_succ_le_succ hi) t
        exact ⟨rest,by simp only [history,h,ea,List.append_assoc]⟩

theorem admissible {pin : Store} {s t : S} {n i : Nat} (faithful : Faithful m d)
    (profile : Profile m d pin) (ready : m.allowed s)
    (stable : Preserved Protected (history m d n s))
    (hi : i ≤ n) (ok : run m i s = some t) : m.allowed t := by
  obtain ⟨tail,splitAt⟩ := split hi m d s
  rw [splitAt] at stable
  have same := untouched faithful ok
    (fixed := Protected) (fun k a mem => stable k a (List.mem_append_left _ mem))
  exact (profile t).mpr (fun k hk => (same k hk).trans ((profile s).mp ready k hk))

/-- The continuous case. Test the initial dependencies of the entire
observed path once. This allows a hidden value written by one instruction
to be read by a different instruction. No intermediate state is reset. -/
theorem noninterference {pin : Store} {s a : S} {n : Nat} (faithful : Faithful m d)
    (profile : Profile m d pin) (ready : m.allowed s) (other : m.allowed a)
    (same : m.view s = m.view a) (clean : Clean (history m d n s)) :
    history m d n s = history m d n a ∧
    ∀ i, i ≤ n → (run m i s).map m.view = (run m i a).map m.view ∧
      ∀ b, run m i a = some b → m.allowed b := by
  obtain ⟨logs,_,all⟩ := replay faithful same (initial profile ready other clean)
  have stable := clean.2
  rw [logs] at stable
  exact ⟨logs, fun i hi => ⟨all i hi, fun _ => admissible faithful profile other stable hi⟩⟩

/-- A segmented proof needs a stronger condition. At a possible restart,
the next instruction must be independent of private cells even if an
earlier instruction initialized them in the reference run. -/
theorem localStep {pin : Store} {s : S} (faithful : Faithful m d)
    (profile : Profile m d pin) (ready : m.allowed s)
    (clean : Clean (actions m d s)) : Local m s := by
  intro t a step other same
  have seen : Clean (history m d 1 s) := by
    simp only [history,step,List.append_nil]
    exact clean
  obtain ⟨eq,valid⟩ :=
    (noninterference faithful profile ready other same.symm seen).2 1 (Nat.le_refl 1)
  have runS : run m 1 s = some t := by rw [run,step]; rfl
  rw [runS, Option.map_some] at eq
  cases next : m.step a with
  | none =>
    have no : run m 1 a = none := by rw [run,next]; rfl
    rw [no] at eq
    cases eq
  | some b =>
    have yes : run m 1 a = some b := by rw [run,next]; rfl
    rw [yes, Option.map_some] at eq
    exact ⟨b,rfl,valid b yes,(Option.some.inj eq).symm⟩

def Restartable (m : Machine S) (d : Decoder S) (n : Nat) (s : S) : Prop :=
  ∀ i, i < n → ∀ u, run m i s = some u → Clean (actions m d u)

theorem along {pin : Store} {s : S} {n : Nat} (faithful : Faithful m d)
    (profile : Profile m d pin) (ready : m.allowed s)
    (safe : Restartable m d n s) : Along m n s := by
  induction n generalizing s with
  | zero => intro i hi; omega
  | succ n ih =>
    have start := localStep faithful profile ready (safe 0 (Nat.zero_lt_succ n) s rfl)
    intro i hi u hit
    cases i with
    | zero =>
      have eq : s = u := Option.some.inj hit
      exact eq ▸ start
    | succ i =>
      rw [run] at hit
      cases h : m.step s with
      | none => rw [h] at hit; cases hit
      | some t =>
        rw [h,Option.bind_some] at hit
        obtain ⟨b,next,valid,_⟩ := start t s h ready rfl
        have same : b = t := Option.some.inj (next.symm.trans h)
        have tail : Restartable m d n t := by
          intro j hj v reached
          apply safe (j+1) (Nat.succ_lt_succ hj) v
          rw [run,h]
          exact reached
        exact ih (same ▸ valid) tail i (Nat.lt_of_succ_lt_succ hi) u hit

/-- An alternative to assuming SegmentReplay.Along for all 33 pieces.
This version requires unary step semantics and actual instruction
dependencies for the independent executions. -/
theorem evidence {pin : Store} {fixed : SegmentRetail.Bytes} (faithful : Faithful m d)
    (profile : Profile m d pin)
    (checked : ∀ i, i < 33 → ∃ u v, m.allowed u ∧ m.view u = SegmentRetail.point fixed i ∧
      run m (SegmentRetail.duration i) u = some v ∧ m.view v = SegmentRetail.point fixed (i+1) ∧
      Restartable m d (SegmentRetail.duration i) u) : SegmentRetail.Evidence m fixed := by
  intro i hi
  obtain ⟨u,v,allowed,src,ok,dst,clean⟩ := checked i hi
  exact ⟨u,v,src,ok,dst,along faithful profile allowed clean⟩


/-! Register support from a conservative source analysis. Unlike the
profile test, this varies only the selected omitted registers. Controls,
private nonregister cells, and omitted physical memory must agree. -/

def supported (count mask : Nat) := (List.range count).filter mask.testBit
def excluded (count mask : Nat) := (List.range count).filter (fun i => !(mask.testBit i))

theorem partition {count mask i : Nat} (h : i < count) :
    (i ∈ supported count mask ↔ mask.testBit i = true) ∧
    (i ∈ excluded count mask ↔ mask.testBit i = false) := by
  simp [supported,excluded,h]

theorem disjoint {count mask i : Nat} (h : i ∈ supported count mask) :
    i ∉ excluded count mask := by
  have keep := (List.mem_filter.mp h).2
  simp [excluded,keep]

def omitted (ids : List Nat) : Mask
  | .reg i => i ∈ ids
  | _ => False

def covers (ids : List Nat) : Mask
  | .reg i => i ∈ ids
  | _ => True

def VaryOnly (ids : List Nat) (x y : Store) : Prop :=
  Agree (fun k => ¬omitted ids k) x y

def within (allow : Mask) : Action → Prop
  | .demand k => allow k
  | .assign k args => allow k ∧ ∀ j ∈ args, allow j

def InScope (count mask : Nat) (xs : List Action) : Prop :=
  ∀ e ∈ xs, within (covers (supported count mask)) e

theorem dependencies {xs : List Action} {allow : Mask}
    (safe : ∀ e ∈ xs, within allow e) :
    ∀ k, need xs (fun _ => False) k → allow k := by
  induction xs with
  | nil => exact fun _ h => False.elim h
  | cons act xs ih =>
    have head := safe act List.mem_cons_self
    have tail := ih (fun e he => safe e (List.mem_cons_of_mem _ he))
    intro k live
    cases act with
    | demand j =>
      rcases live with same | rest
      · subst k; exact head
      · exact tail k rest
    | assign j args =>
      rcases live with rest | used
      · exact tail k rest.2
      · exact head.2 k used.2

private theorem apart {count mask : Nat} (k : Cell)
    (hk : covers (supported count mask) k) : ¬omitted (excluded count mask) k := by
  cases k with
  | reg i => exact disjoint hk
  | _ => exact id

theorem registers {s a : S} {n count mask : Nat} (faithful : Faithful m d)
    (same : m.view s = m.view a) (closed : InScope count mask (history m d n s))
    (change : VaryOnly (excluded count mask) (d.cells s) (d.cells a)) :
    history m d n s = history m d n a ∧
    ∀ i, i ≤ n → (run m i s).map m.view = (run m i a).map m.view := by
  have live : Agree (need (history m d n s) (fun _ => False)) (d.cells s) (d.cells a) :=
    fun k hk => change k (apart k (dependencies closed k hk))
  have sim := replay faithful same live
  exact ⟨sim.1,sim.2.2⟩

theorem unmodified {s t : S} {n count mask j : Nat} (faithful : Faithful m d)
    (closed : InScope count mask (history m d n s)) (hj : j ≤ n)
    (hit : run m j s = some t) :
    Agree (omitted (excluded count mask)) (d.cells t) (d.cells s) := by
  obtain ⟨rest,splitAt⟩ := split hj m d s
  rw [splitAt] at closed
  apply untouched faithful hit
  intro k args mem
  have h := closed (.assign k args) (List.mem_append_left _ mem)
  exact apart k h.1

/-- A syntactic upper bound. For an adaptive read, every continuation
has to obey the bound. It suffices to check the decoded programs at
the PC and fetch values reached by the reference path. -/
def Bounded (allow : Mask) : Code → Prop
  | .done _ | .fault => True
  | .ask k next => allow k ∧ ∀ v, Bounded allow (next v)
  | .put k args _ next => allow k ∧ (∀ j ∈ args, allow j) ∧ Bounded allow next

theorem branch {allow : Mask} {p : Code} (bounded : Bounded allow p) (x : Store) :
    ∀ e ∈ (eval p x).1, within allow e := by
  induction p generalizing x with
  | done | fault => intro e he; cases he
  | ask k next ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact bounded.1
    · exact ih (x k) (bounded.2 (x k)) x e tail
  | put k args f next ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact ⟨bounded.1,bounded.2.1⟩
    · exact ih bounded.2.2 (update x k args f) e tail

def Visits (m : Machine S) (s : S) (n : Nat) (domain : View → Prop) : Prop :=
  ∀ i, i < n → ∀ u, run m i s = some u → domain (m.view u)

def Dispatch (d : Decoder S) (count mask : Nat) (domain : View → Prop) : Prop :=
  ∀ v, domain v → Bounded (covers (supported count mask)) (d.code v)

theorem scope {s : S} {n count mask : Nat} {domain : View → Prop}
    (dispatch : Dispatch d count mask domain) (visited : Visits m s n domain) :
    InScope count mask (history m d n s) := by
  induction n generalizing s with
  | zero => intro e he; cases he
  | succ n ih =>
    have first := dispatch (m.view s) (visited 0 (Nat.zero_lt_succ n) s rfl)
    intro e member
    rw [history] at member
    rcases List.mem_append.mp member with h | h
    · exact branch first (d.cells s) e h
    cases next : m.step s with
    | none => rw [next] at h; cases h
    | some t =>
      rw [next] at h
      have tail : Visits m t n domain := by
        intro j hj u reached
        apply visited (j+1) (Nat.succ_lt_succ hj) u
        rw [run,next]
        exact reached
      exact ih tail e h


/-- The byte addresses admitted by the Sail trace observer are exactly
the 12 block descriptors initialized by the adapter. The rest of that
page is outside the protected physical footprint. -/
theorem descriptors (a : Addr) : Protected (.physical a) ↔
    ∃ i b : Nat, 4 ≤ i ∧ i < 16 ∧ b < 8 ∧ a.toNat = 0x40000000 + 8*i + b := by
  change 0x40000020 ≤ a.toNat ∧ a.toNat < 0x40000080 ↔ _
  constructor
  · intro h
    refine ⟨(a.toNat - 0x40000000)/8, (a.toNat - 0x40000000)%8, ?_⟩
    omega
  · rintro ⟨i,b,lo,hi,n,eq⟩
    omega

/-- The overwrite kills the incoming scratch dependency. Updating a
private counter from its own value is also harmless until a demand can
observe it. The unprotected scratch read would fail a restart check. -/
theorem overwritten (i j : Nat) (distinct : i ≠ j) :
    Clean [.assign (.privateCell i) [], .assign (.privateCell j) [.privateCell j],
           .demand (.privateCell i)] ∧
    ¬Clean [.demand (.privateCell i)] := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k live
    simp [need,Ne.symm distinct] at live
    exact (live.1 live.2.2).elim
  · intro k args hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with h | h | h <;> cases h <;> exact id
  · intro bad
    exact bad.1 _ (.inl rfl)

theorem indirect (i j : Nat) :
    ¬Clean [.assign (.privateCell i) [.privateCell j], .demand (.privateCell i)] := by
  intro bad
  exact bad.1 (.privateCell j) (.inr ⟨.inl rfl,List.mem_cons_self⟩)

/-- A changed control field can select an exception. This simple
guard illustrates why the profile must fix enabled execution rather
than let arbitrary control inputs vary with the private contents. -/
theorem controlFault (v : View) :
    ∃ (p : Code) (x y : Store),
      Clean (eval p x).1 ∧ (eval p x).2 = some (v,x) ∧ (eval p y).2 = none ∧
      ¬Agree Protected x y := by
  refine ⟨.ask (.control 0) (fun n => if n = 0 then .done v else .fault),
    fun _ => 0, fun _ => 1, ⟨?_,?_⟩,rfl,rfl,?_⟩
  · intro k h
    rcases h with rfl | stop
    · trivial
    · cases stop
  · intro k args h
    cases h with
    | tail _ rest => cases rest
  · intro same
    exact Nat.zero_ne_one (same (.control 0) trivial)

#print axioms append
#print axioms assign
#print axioms evaluate
#print axioms frame
#print axioms one
#print axioms replay
#print axioms untouched
#print axioms admissible
#print axioms noninterference
#print axioms localStep
#print axioms along
#print axioms evidence
#print axioms partition
#print axioms disjoint
#print axioms dependencies
#print axioms registers
#print axioms unmodified
#print axioms branch
#print axioms scope
#print axioms descriptors
#print axioms overwritten
#print axioms indirect
#print axioms controlFault
end NiuePay.HiddenState
