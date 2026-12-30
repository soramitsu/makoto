import DataCallPlaces
import DataBytes

/-! Two checked endpoints can share an input even when the compiler gives
    each check its own immutable temporary. The map records the source of
    a value, never the fact that a bounds check took place. The ordinary
    place rule still requires a ticket for every projected argument. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

inductive Origin where
  | slot (i : Nat)
  | literal (n : String)
  | offset (i : Nat) (delta : Int)
  deriving DecidableEq

abbrev Sources := Nat → Option Origin
abbrev Values := Nat → Option Value

def startAt : Sources := fun i => some (.slot i)

/-- The arithmetic origin records both the original word and the fact
    that the shifted result is a nonnegative machine word. -/
def Present (v : Values) : Origin → Option Value → Prop
  | .slot i, x => x = v i
  | .literal n, x => x = constant (.Int n .Usize)
  | .offset i delta, x => ∃ n : Int, v i = some (number n .Usize) ∧
      0 ≤ n + delta ∧ x = some (number (n + delta) .Usize)

theorem unique {v : Values} {h : Origin} {x y : Option Value}
    (left : Present v h x) (right : Present v h y) : x = y := by
  cases h with
  | slot | literal => exact left.trans right.symm
  | offset =>
    obtain ⟨n,atN,_,rfl⟩ := left
    obtain ⟨k,atK,_,rfl⟩ := right
    cases atN.symm.trans atK
    rfl

def different (src : Sources) (i j : Nat) : Bool :=
  match src i with
  | some (.offset k a) =>
    match src j with
    | some (.slot l) => decide (k = l ∧ a ≠ 0)
    | some (.offset l b) => decide (k = l ∧ a ≠ b)
    | _ => false
  | _ => false

def Tracks (src : Sources) (v : Values) (m : Store) :=
  ∀ i h, src i = some h → Present v h m.locals[i]?

theorem initial (m : Store) : Tracks startAt (fun i => m.locals[i]?) m := by
  intro i h atI
  cases atI
  rfl

def same (src : Sources) (i j : Nat) :=
  decide (i = j) || (src i).any fun h => decide (src j = some h)

def apart (src : Sources) : Claim → Bool
  | .differ i j => different src i j || different src j i
  | .outside i a b => same src i b || same src a b
  | .between a b c d => same src a b || same src c d || same src b c || same src d a

variable {src : Sources} {v : Values} {s t u : Store} {i j : Nat}
theorem unequal (tracked : Tracks src v s) (ok : different src i j = true) : s.nat i ≠ s.nat j := by
  unfold different at ok
  split at ok <;> try contradiction
  rename_i k a left
  obtain ⟨n,atN,low,hit⟩ := tracked i _ left
  rw [Static.natOf hit low]
  split at ok <;> try contradiction
  · rename_i l right
    obtain ⟨rfl,ne⟩ := of_decide_eq_true ok
    have atJ : s.locals[j]? = some (number n .Usize) := (tracked j _ right).trans atN
    by_cases good : 0 ≤ n
    · rw [Static.natOf atJ good]
      intro h
      have := Option.some.inj h
      omega
    · simp [Store.nat,atJ,number,guard,good]
      intro h
      contradiction
  · rename_i l b right
    obtain ⟨rfl,ne⟩ := of_decide_eq_true ok
    obtain ⟨m,atM,lowM,hitM⟩ := tracked j _ right
    cases atN.symm.trans atM
    rw [Static.natOf hitM lowM]
    intro h
    have := Option.some.inj h
    omega


theorem equal (tracked : Tracks src v s) (ok : same src i j = true) : s.nat i = s.nat j := by
  simp only [same,Bool.or_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | ⟨h,left,right⟩
  · rfl
  · simp only [Store.nat,unique (tracked i h left) (tracked j h right)]

theorem separates {c : Claim} (tracked : Tracks src v s) (ok : apart src c = true) : c.Holds s := by
  have eq {l r x y : Nat} (a : s.nat l = some x) (b : s.nat r = some y)
      (same' : same src l r = true) : x = y :=
    Option.some.inj (a.symm.trans ((equal tracked same').trans b))
  cases c with
  | differ =>
    rcases Bool.or_eq_true_iff.mp ok with one | two
    · exact unequal tracked one
    · exact Ne.symm (unequal tracked two)
  | outside =>
    intro n a b read low high
    rcases Bool.or_eq_true_iff.mp ok with e | e
    · exact .inr (Nat.le_of_eq (eq read high e).symm)
    · have := eq low high e
      omega
  | between =>
    intro a b c d left right low high
    simp only [apart,Bool.or_eq_true] at ok
    rcases ok with ((e | e) | e) | e
    · exact .inl (eq left right e)
    · exact .inr (.inl (eq low high e))
    · exact .inr (.inr (.inl (Nat.le_of_eq (eq right low e))))
    · exact .inr (.inr (.inr (Nat.le_of_eq (eq high left e))))

theorem disjoint {args : List Arg} (tracked : Tracks src v s)
    (ok : (duties args).all (apart src) = true) : Disjoint s args :=
  fun _ hit => separates tracked (List.all_eq_true.mp ok _ hit)

def update (src : Sources) (dst : Nat) (value : Option Origin) : Sources :=
  fun i => if i = dst then value else src i

def source (src : Sources) : Operand → Option Origin
  | .Copy i => src i
  | .Const (.Int n .Usize) => some (.literal n)
  | _ => none

def reads : Operand → Bool
  | .Move _ => false
  | _ => true

def Known (v : Values) (a : Option Origin) (x : Value) :=
  ∀ h, a = some h → Present v h (some x)

theorem read {o : Operand} {x : Value} (tracked : Tracks src v s)
    (safe : reads o = true) (got : readOperand s o = some (x,t)) :
    t = s ∧ Known v (source src o) x := by
  cases o with
  | Move => contradiction
  | Copy k =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨_,load,_,_,rfl,rfl⟩ := got
    letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
    exact ⟨rfl,fun h hit => (Goal.loadSlot load).1 ▸ tracked k h hit⟩
  | Const c =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨_,found,rfl,rfl⟩ := got
    refine ⟨rfl,?_⟩
    intro h hit
    cases c <;> try contradiction
    rename_i n ty
    cases ty <;> try contradiction
    cases hit
    exact found.symm

theorem write {x : Value} {o : Option Origin} (tracked : Tracks src v s)
    (known : Known v o x) (set : assign s ⟨i,[]⟩ x = some t) :
    Tracks (update src i o) v t := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have put := (Goal.assignSlot set).2
  intro j h hit
  unfold update at hit
  split at hit
  · subst j
    exact (Static.slotEq put).symm ▸ known h hit
  · exact (Static.slotNe put (by assumption : j ≠ i)).symm ▸ tracked j h hit

#print axioms unique
#print axioms unequal
#print axioms separates
#print axioms disjoint
#print axioms read
#print axioms write
end Makoto.S1.Raw.Full.Calls.Partition
