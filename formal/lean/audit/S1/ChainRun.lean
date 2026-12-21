import ChainRec

/-! The allocation oracle is indexed by the dynamic counter and the
allocation statement. Failure at one site only skips its own helper.
The following site always takes its arguments from the resulting frame. -/
namespace Makoto.S1.Chain

abbrev Grants := Nat → Nat → Bool

def sequence (grant : Nat → Bool) (src : Nat) :
    List Call → Nat → Nat → Frame → Option Frame
  | [],_,_,s => some s
  | g::gs,site,dst,s => do
    let t ← g.step site src dst s (grant site)
    sequence grant src gs (site+6) (dst+8) t

def atIndex (gs : List Call) (grants : Grants) (site src dst : Nat) (s : Frame) : Option Frame :=
  do sequence (grants (← index s src)) src gs site dst s

-- The decoded and normalized executions share the enclosing control
-- flow. The former uses call statements and the latter uses plans.
def guardBody (body : Frame → Option Frame) (limit : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,0⟩ s (.bind 5 (.binary .lt (.copy 3) (.const (.num .usize limit))))).toOption
  if ← (Dynamic.flagAt 1 t 5).toOption then body t else return t

def loopBody (body : Frame → Option Frame) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,2⟩ s (.bind 6 (.binary .gt (.copy 5) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 6).toOption then
      let u ← (execute ⟨6,3⟩ t
        (.bind 7 (.binary .sub (.copy 5) (.const (.num .usize delta))))).toOption
      let v ← (execute ⟨6,4⟩ u (.assign ⟨5,[]⟩ (.copy 7))).toOption
      loopBody body delta fuel (← body v)
    else return t

def recurse (body : Frame → Option Frame) (plan : Mixed.Plan) (delta : Nat) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,s => do
    let t ← (execute ⟨6,0⟩ s (.bind 5 (.binary .gt (.copy 3) (.const (.num .usize 0))))).toOption
    if ← (Dynamic.flagAt 1 t 5).toOption then
      let u ← (execute ⟨6,2⟩ t
        (.bind 6 (.binary .sub (.copy 3) (.const (.num .usize delta))))).toOption
      let v ← body u
      let (saved,input) ← Mixed.prepare v plan
      let out ← recurse body plan delta fuel input
      Mixed.finish plan saved out .unit
    else return t

def guarded (gs : List Call) (grants : Grants) := guardBody (atIndex gs grants 2 3 6)
def rounds (gs : List Call) (grants : Grants) := loopBody (atIndex gs grants 5 5 8)
def descent (gs : List Call) (grants : Grants) := recurse (atIndex gs grants 3 6 7) recPlan

def Shape.run (q : Shape) (grants : Grants) (s : Frame) (fuel : Nat) : Option Frame :=
  match q.form with
  | .branch l => guarded q.calls grants l s
  | .loop _ _ d => do
    let t ← (execute ⟨6,0⟩ s (.bind 5 (.use (.copy 3)))).toOption
    rounds q.calls grants d fuel t
  | .recur _ d => descent q.calls grants d fuel s

def effect (grants : Grants) (k : Nat) (x : Int) : List Call → Nat → Roots → Roots
  | [],_,a => a
  | g::gs,site,a => effect grants k x gs (site+6) (g.changed a k x (grants k site))

def sweep (gs : List Call) (grants : Grants) (site : Nat) (x : Int) : Nat → Roots → Roots
  | 0,a => a
  | k+1,a => sweep gs grants site x k (effect grants k x gs site a)

def Shape.output (q : Shape) (grants : Grants) (i : Nat) (x : Int) (a : Roots) :=
  match q.form with
  | .branch l => if i < l then effect grants i x q.calls 2 a else a
  | .loop .. => sweep q.calls grants 5 x i a
  | .recur .. => sweep q.calls grants 3 x i a

def start : Dynamic.Form → Nat
  | .branch .. => 6
  | .loop .. => 8
  | .recur .. => 7

def requires (i : Nat) : Dynamic.Form → Prop
  | .branch .. => True
  | .loop l .. | .recur l .. => i ≤ l

def Vacant (s : Frame) : Nat → List Call → Prop
  | _,[] => True
  | dst,_::gs => (s dst = none ∧ s (dst+1) = none) ∧ Vacant s (dst+8) gs

def Stable (lo hi : Nat) (s t : Frame) :=
  ∀ j, 2 < j → (j < lo ∨ hi ≤ j) → t j = s j

-- Even inside the scratch region, the only values left by the run
-- are flags and numbers. In particular no temporary keeps a box.
def ScalarTemps (s t : Frame) :=
  ∀ j, 2 < j → t j = s j ∨ ∃ v : Scalar, t j = some (.scalar v)

def Complete (q : Shape) (dst : Nat) (s : Frame) (i : Nat)
    (run : Nat → Option Frame) (a : Roots) :=
  ∃ t, (∀ fuel, i < fuel → run fuel = some t) ∧ State q.sizes t a ∧
    Stable 5 (dst + 8 * q.calls.length) s t ∧ Vacant t dst q.calls ∧ ScalarTemps s t

variable {s t u : Frame} {lo hi l h j dst : Nat} {a : Roots} {sizes : Nat → Nat} {gs : List Call}

theorem Vacant.keep (ok : Vacant s dst gs) (stable : ∀ i, dst ≤ i → t i = s i) :
    Vacant t dst gs := by
  induction gs generalizing dst with
  | nil => trivial
  | cons g gs ih =>
    rw [Vacant] at ok ⊢
    exact ⟨⟨(stable _ (by omega)).trans ok.1.1,(stable _ (by omega)).trans ok.1.2⟩,
      ih ok.2 (fun i lower => stable i (by omega))⟩

theorem Vacant.slot (ok : Vacant s dst gs) (v : Value) (low : j < dst) :
    Vacant (setSlot s j (some v)) dst gs :=
  ok.keep fun _ _ => slot_frame _ _ (by omega)

theorem initial_vacant (a : Roots) (i : Nat) (x : Int) (later : 4 < dst) :
    Vacant (initial a i x) dst gs := by
  induction gs generalizing dst with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨⟨initial_free _ _ _ later,initial_free _ _ _ (by omega)⟩,ih (by omega)⟩

theorem Stable.trans (a : Stable lo hi s t) (b : Stable lo hi t u) : Stable lo hi s u :=
  fun j pos off => (b j pos off).trans (a j pos off)

theorem Stable.widen (a : Stable lo hi s t) (lower : l ≤ lo) (upper : hi ≤ h) :
    Stable l h s t := fun j pos off => a j pos (by omega)

theorem Stable.slot (s : Frame) (v : Value) (lower : lo ≤ j) (upper : j < hi) :
    Stable lo hi s (setSlot s j (some v)) := fun _ _ off => slot_frame _ _ (by omega)

theorem ScalarTemps.trans (a : ScalarTemps s t) (b : ScalarTemps t u) : ScalarTemps s u := by
  intro j pos
  rcases b j pos with eq | scalar
  · rw [eq]
    exact a j pos
  · exact .inr scalar

theorem ScalarTemps.slot (s : Frame) (j : Nat) (v : Scalar) :
    ScalarTemps s (setSlot s j (some (.scalar v))) := by
  intro i _
  by_cases same : i = j
  · exact .inr ⟨v,if_pos same⟩
  · exact .inl (slot_frame _ _ same)

theorem State.slot (ok : State sizes s a) (v : Value) (pos : 2 < j) :
    State sizes (setSlot s j (some v)) a :=
  ⟨fun i lt => (slot_frame _ _ (by omega)).trans (ok.root i lt),ok.size,ok.live,ok.copyable⟩

end Makoto.S1.Chain
