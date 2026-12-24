import IntegratedCursor

/-! The MOPS loop as two plans of observable requests. The word machine
    tests its emitted guard and assertions at every iteration. The interval
    specification consumes exactly one smallest permitted block at a time.
    Plans describe potential requests. Interpretation stops on the first
    failed request, including a failure after a successful store. -/
namespace NiuePay.IntegratedStage
open IntegratedCursor IntegratedMemory EffectMopsChoice
set_option autoImplicit false
set_option maxHeartbeats 8000000

abbrev Byte := BitVec 8
abbrev Tag := BitVec 4

structure Config where
  prologue : Bool
  data : Byte
  flags : BitVec 4

inductive Reg where
  | n | d | s
  deriving DecidableEq, Repr

inductive Request where
  | load (a : Addr)
  | write (a : Addr) (width : Nat) (byte : Option Byte)
  | tag (a : Addr) (value : Tag)
  | save (reg : Reg) (value : Addr)
  | flags (value : BitVec 4)
  deriving DecidableEq, Repr

def addressTag (a : Addr) : Tag := (a >>> 56).setWidth 4

/-- Pure size-control checks in the two generated branches, and the
    nonzero alignment and size conditions of the memory interface. -/
def bound (p : Plan) (h : Head) (b : Nat) : Bool :=
  if signed p then
    if reverseAt p h.total then decide ((b:Int) ≤ h.remaining.toInt)
    else decide ((b:Int) ≤ -h.remaining.toInt)
  else decide (b ≤ h.remaining.toNat)

def safe (p : Plan) (h : Head) (b : Nat) : Bool :=
  bound p h b &&
  (if copy p.kind then decide (0 ≤ (b:Int)*8-1 ∧ (b:Int)*8-1 < 8)
   else decide (0 ≤ (b:Int)*8) && (p.kind != .setg || decide (b % 16 = 0))) &&
  decide (0 < b ∧ (location p h h.dst b).toNat % b = 0)

theorem checked (p : Plan) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    safe p (encode p s (n+1)) (stride p) = true := by
  have a := amount p s n ok
  dsimp only at a
  have h : bound p (encode p s (n+1)) (stride p) = true := by
    simp only [bound]
    split at a <;> rename_i branch
    · rw [if_pos branch]
      split at a <;> rename_i rev
      · rw [if_pos rev]; exact decide_eq_true a
      · rw [if_neg rev]; exact decide_eq_true a
    · rw [if_neg branch]; exact decide_eq_true a
  simp only [safe,h,(target p s n ok).1,Bool.true_and]
  by_cases g : p.kind = .setg
  · have no : backwards p = false := by
      cases way : backwards p
      · rfl
      · have := ok.direction way
        rw [g] at this
        contradiction
    have align := (ok.alignment g).2 (by omega)
    simp [stride,g,point,no,copy,align]
  · simp [stride,g,Nat.mod_one]

/-- The copy stub materializes 1. The set stub copies its last argument. -/
def selected (p : Plan) : Nat :=
  match p.kind with
  | .cpy | .cpyf => 1
  | .set => 1
  | .setg => 16

theorem chosen (p : Plan) : selected p = stride p := by
  cases k : p.kind <;> simp [stride,selected,k]

def tagLoop (a : Addr) (t : Tag) : Nat → List Request
  | 0 => []
  | j+1 => .tag (a + word (j*16)) t :: tagLoop a t j

def requests (p : Plan) (c : Config) (h : Head) (b : Nat) : List Request :=
  let d := location p h h.dst b
  let s := location p h h.src b
  if copy p.kind then [.load s,.write d b none] else
    [.write d b (some c.data)] ++
    if p.kind == .setg then tagLoop d (addressTag d) (b / 16) else []

def save (p : Plan) (h : Head) : List Request :=
  [.save .n h.total,.save .d h.dst] ++ (if copy p.kind then [.save .s h.src] else [])

def update (p : Plan) (c : Config) (h : Head) : List Request :=
  if c.prologue then [] else if signed p then [.save .n h.total] else save p h

def finish (p : Plan) (c : Config) (h : Head) : List Request :=
  if c.prologue then save p h ++ [.flags c.flags] else []

def wordRun (p : Plan) (c : Config) : Nat → Head → Option (List Request × Head)
  | 0, h => if live p h.remaining then none else some (finish p c h,h)
  | fuel+1, h =>
    if live p h.remaining then
      let b := selected p
      if safe p h b then
        let next := advance p h b
        (wordRun p c fuel next).map (fun pair =>
          (requests p c h b ++ update p c next ++ pair.1, pair.2))
      else none
    else some (finish p c h,h)

/-- Byte copy, byte set and tagged granule set in the logical interval.
    A write with no byte literal consumes the byte just read. -/
def block (p : Plan) (c : Config) (s : Span) (n : Nat) : List Request :=
  let d := point p s n s.dst
  let r := point p s n s.src
  match p.kind with
  | .cpy | .cpyf => [.load r,.write d 1 none]
  | .set => [.write d 1 (some c.data)]
  | .setg => [.write d 16 (some c.data),.tag d (addressTag d)]

def logical (p : Plan) (c : Config) : Nat → Span → List Request × Head
  | 0, s => let h := encode p s 0; (finish p c h,h)
  | n+1, s =>
    let rest := logical p c n (after p s)
    let visible := update p c (encode p (after p s) n)
    (block p c s n ++ visible ++ rest.1,rest.2)

theorem single (p : Plan) (c : Config) (s : Span) (n : Nat) (ok : Good p s (n+1)) :
    requests p c (encode p s (n+1)) (stride p) = block p c s n := by
  have ⟨d,r⟩ := target p s n ok
  simp only [requests,d]
  cases k : p.kind
  · rw [r (by simp [k,copy])]
    simp [copy, k, stride, block]
  · rw [r (by simp [k,copy])]
    simp [copy, k, stride, block]
  · simp [copy, k, stride, block]
  · simp [copy, k, stride, block,tagLoop]
    rfl

theorem lengthExact (p : Plan) (c : Config) (s : Span) (n fuel : Nat) (ok : Good p s n) :
    wordRun p c fuel (encode p s n) =
      if n ≤ fuel then some (logical p c n s) else none := by
  induction n generalizing s fuel with
  | zero => cases fuel <;> simp [logical,wordRun,done]
  | succ n ih =>
    cases fuel with
    | zero => simp [wordRun,(ready p s n ok).1]
    | succ fuel =>
      simp only [wordRun,(ready p s n ok).1,chosen,checked p s n ok,↓reduceIte,
        step p s n ok,single p c s n ok,ih _ _ (continued _ _ _ ok),Nat.succ_le_succ_iff]
      split <;> rfl

theorem residual (p : Plan) (c : Config) (s : Span) (n : Nat) :
    (logical p c n s).2.remaining = 0 ∧
    (logical p c n s).2.total =
      if p.mode = .signedForward then -word s.residual else word s.residual := by
  induction n generalizing s with
  | zero =>
    have z : word 0 = 0 := rfl
    simp [logical,encode,size,z]
  | succ n ih =>
    have h := ih (after p s)
    have same : (after p s).residual = s.residual := by unfold after; split <;> rfl
    simp only [logical,same] at h ⊢
    exact h

#print axioms checked
#print axioms chosen
#print axioms single
#print axioms lengthExact
#print axioms residual
end NiuePay.IntegratedStage
