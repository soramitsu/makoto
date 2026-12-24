import LoanLengthsSource

/-! The checker obtains the site, place, size and literal from the command.
Only the ticket, SSA context and facts are external to the typed body. The
index and endpoint writes use fresh usize locals, never helper assumptions
about the values in those slots. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Scope where
  title : String
  names : Nat → Option String
  version : Nat → Nat

def scope (f : Schema.Func) : Scope where
  title := f.name.modName ++ "::" ++ f.name.name
  names i := do
    let .Source s 0 := (← f.locals[i]?).origin | none
    return s
  version := fun _ => 0

def Scope.binder (σ : Scope) (i : Nat) := (σ.names i).map fun name =>
  "x" ++ toString (σ.version i) ++ "_" ++ name

def Scope.bump (σ : Scope) (i : Nat) : Scope :=
  { σ with version := fun j => if i = j then σ.version j + 1 else σ.version j }

def Scope.update (σ : Scope) : Local → Scope
  | .assign p _ => σ.bump p.root
  | _ => σ

def Scope.returned (σ : Scope) (p : Mixed.Plan) : Scope :=
  { σ with version := fun j =>
      if p.loans.any (fun l => l.exclusive && l.place.root == j) then σ.version j + 1
      else σ.version j }

inductive Op where
  | index (slot k : Nat)
  | window (left right lo hi : Nat)

def natValue (k : Nat) := Value.num .usize k
def numberArg (k : Nat) := Operand.const (natValue k)

def Op.cmd (p : Place) : Op → Local
  | .index i k => .bounds i (numberArg k) p
  | .window i j a b => .range p (numberArg a) (numberArg b) i j

def Op.limit : Op → Cap
  | .index _ k => ⟨k,true⟩
  | .window _ _ _ b => ⟨b,false⟩

def Op.label (σ : Scope) (n : Nat) (op : Op) :=
  σ.title ++ "#s" ++ toString n ++ ".bounds." ++ (if op.limit.strict then "1" else "2")

def Op.stage (s : Frame) : Op → Frame
  | .index i k => setSlot s i (some (natValue k))
  | .window i j a b => setSlot (setSlot s i (some (natValue a))) j (some (natValue b))

def occupied (s : Frame) (i : Nat) := (s i).isSome

def vacant (f : Proc) (live : Nat → Bool) (i : Nat) :=
  !live i && writable f.formals i && decide (localTy f.slots i = some (.Int .Usize))

def Op.space (f : Proc) (live : Nat → Bool) : Op → Bool
  | .index i k => vacant f live i && decide (Ty.usize.Fits k)
  | .window i j a b =>
    vacant f live i && vacant f live j &&
      decide (i ≠ j ∧ a ≤ b ∧ Ty.usize.Fits a ∧ Ty.usize.Fits b)

def Op.admit (ts : Table) (f : Proc) (σ : Scope) (n : Nat) (p : Place) (t : Ticket) (op : Op) :
    Option Unit := do
  let l ← layout ts f.slots p
  let binder ← σ.binder p.root
  t.check (op.label σ n) binder l op.limit

variable {ts : Table} {f : Proc} {σ : Scope} {n i j k a b : Nat} {p : Place} {t : Ticket}
  {op : Op} {s : Frame}

theorem sourceFacts (ok : op.admit ts f σ n p t = some ()) :
    ∃ shape binder, layout ts f.slots p = some shape ∧ σ.binder p.root = some binder ∧
      Selected t (op.label σ n) binder shape op.limit := by
  obtain ⟨l,found,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,name,result⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨_,_,found,name,select result⟩

theorem comparison (ok : op.admit ts f σ n p t = some ()) (valid : Valid ts f.slots s)
    (live : occupied s p.root = true) :
    ∃ width, extent s p = some width ∧ op.limit.holds width := by
  obtain ⟨l,binder,path,_,claim⟩ := sourceFacts ok
  exact ⟨_,size path valid live,claim.fits⟩

private theorem fetchNat (ok : Ty.usize.Fits k) : number s (numberArg k) = some k := by
  simp [number,numberArg,natValue,fetch,Mixed.moving,operand,Value.num,Value.literal,ok,guard]

private theorem putNat (ok : vacant f (occupied s) i = true) (k : Nat) :
    fresh f.slots f.formals s i (.Int .Usize) (natValue k) =
      some (setSlot s i (some (natValue k))) := by
  simp [vacant,occupied] at ok
  simp [fresh,ok.1.1,ok.1.2,ok.2,guard]

theorem advanced {width : Nat} (measured : extent s p = some width)
    (limit : op.limit.holds width) (space : op.space f (occupied s) = true) :
    advance ts f.slots f.formals s (op.cmd p) = some (op.stage s) := by
  cases op with
  | index i k =>
    change k < width at limit
    obtain ⟨empty,fit⟩ := Bool.and_eq_true_iff.mp space
    have safe : ¬((k : Int) < 0 ∨ (k : Int) ≥ width) := by omega
    simp only [Op.cmd,advance,fetchNat (of_decide_eq_true fit),measured,bind,Option.bind]
    rw [show guard _ = some () from if_pos safe]
    exact putNat empty k
  | window i j a b =>
    change b ≤ width at limit
    simp only [Op.space,Bool.and_eq_true,decide_eq_true_eq] at space
    obtain ⟨⟨left,right⟩,ne,ord,lo,hi⟩ := space
    have safe : i ≠ j ∧ ¬((a : Int) < 0 ∨ (b : Int) < a ∨ (b : Int) > width) := by omega
    have still : vacant f (occupied (setSlot s i (some (natValue a)))) j = true := by
      simpa only [vacant,occupied,slot_frame _ _ ne.symm] using right
    simp only [Op.cmd,advance,fetchNat lo,fetchNat hi,measured,bind,Option.bind]
    rw [show guard _ = some () from if_pos safe]
    change (fresh f.slots f.formals s i (.Int .Usize) (natValue a)).bind _ = _
    rw [putNat left]
    exact putNat still b

theorem staged (ok : op.admit ts f σ n p t = some ()) (valid : Valid ts f.slots s)
    (live : occupied s p.root = true) (space : op.space f (occupied s) = true) :
    advance ts f.slots f.formals s (op.cmd p) = some (op.stage s) := by
  obtain ⟨width,measured,limit⟩ := comparison ok valid live
  exact advanced measured limit space

theorem executed (ok : op.admit ts f σ n p t = some ()) (valid : Valid ts f.slots s)
    (live : occupied s p.root = true) (space : op.space f (occupied s) = true) (site : Makoto.S1.Site) :
    execute site s (op.cmd p) = .ok (op.stage s) ∧
    Valid ts f.slots (op.stage s) ∧ Keeps f.formals s (op.stage s) :=
  step valid (staged ok valid live space) site

end Makoto.S1.Loans.Nested.Borrow.Lengths
