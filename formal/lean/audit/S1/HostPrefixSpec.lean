import HostPrefixWindow

/-! A small interpreter for the decoded byte-slice contract. Reads use
    the returned store or the old argument as indicated. A reached index
    outside its slice has no value. -/
namespace Makoto.S1.HostPrefix.Specification
open Schema HostLive HostBuffers
set_option autoImplicit false
set_option maxHeartbeats 3000000

inductive Source where
  | message | before | current
  deriving DecidableEq

inductive Word where
  | lit (z : Int)
  | status
  | length (s : Source)
  | byte (s : Source) (i : Nat)
  deriving DecidableEq

inductive Predicate where
  | le (a b : Word)
  | lt (a b : Word)
  | eq (a b : Word)
  | and (a b : Predicate)
  | or (a b : Predicate)
  | implies (a b : Predicate)
  deriving DecidableEq

def source : Spec → Option Source
  | ⟨.View ⟨.Local 1,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩ => some .message
  | ⟨.View ⟨.Local 3,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩ => some .current
  | ⟨.View ⟨.Old ⟨.Local 3,.Slice (.Int .U8),_⟩,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩ =>
    some .before
  | _ => none

def word : Spec → Option Word
  | ⟨.Int z,.MathInt,_⟩ => z.toInt?.map .lit
  | ⟨.Int z,.Int .I64,_⟩ => do
    let n ← z.toInt?
    guard (Ty.i64.Fits n)
    return .lit n
  | ⟨.Result,.Int .I64,_⟩ | ⟨.Lift ⟨.Result,.Int .I64,_⟩,.MathInt,_⟩ => some .status
  | ⟨.SeqLen xs,.MathInt,_⟩ => (source xs).map .length
  | ⟨.SeqIndex xs ⟨.Int i,.MathInt,_⟩,.Int .U8,_⟩ => do
    return .byte (← source xs) (← i.toNat?)
  | _ => none

def parse : Nat → Spec → Option Predicate
  | n+1, ⟨.Binary op x y,.Bool,_⟩ => do
    match op with
    | .And => return .and (← parse n x) (← parse n y)
    | .Or => return .or (← parse n x) (← parse n y)
    | .Implies => return .implies (← parse n x) (← parse n y)
    | .Le => return .le (← word x) (← word y)
    | .Ge => return .le (← word y) (← word x)
    | .Lt => return .lt (← word x) (← word y)
    | .Gt => return .lt (← word y) (← word x)
    | .Eq => return .eq (← word x) (← word y)
    | _ => none
  | _,_ => none

structure State where
  message : List Int
  before : List Int
  current : List Int
  status : Int

def State.bytes (s : State) : Source → List Int
  | .before => s.before
  | .current => s.current
  | .message => s.message

def Word.eval (s : State) : Word → Option Int
  | .lit z => some z
  | .status => some s.status
  | .length src => some (Seq.len (s.bytes src))
  | .byte src i => (s.bytes src)[i]?

def Predicate.eval (s : State) : Predicate → Option Bool
  | .le x y => do return decide ((← x.eval s) ≤ (← y.eval s))
  | .lt x y => do return decide ((← x.eval s) < (← y.eval s))
  | .eq x y => do return decide ((← x.eval s) = (← y.eval s))
  | .and a b => do if ← a.eval s then b.eval s else return false
  | .or a b => do if ← a.eval s then return true else b.eval s
  | .implies a b => do if ← a.eval s then b.eval s else return true

def requires : List Predicate := [.le (.lit 3) (.length .message)]
def ensures : List Predicate := [
  .or (.and (.le (.lit (-4095)) .status) (.lt .status (.lit 0))) (.eq .status (.lit 96)),
  .implies (.lt (.length .current) (.lit 96)) (.lt .status (.lit 0)),
  .implies (.and (.lt (.lit 0) (.length .current)) (.lt (.length .current) (.lit 96)))
    (.eq (.byte .current 0) (.byte .before 0)),
  .implies (.lt (.lit 96) (.length .current)) (.eq (.byte .current 96) (.byte .before 96))]

def clauses (cs : List Clause) := cs.mapM fun c => parse 8 c.prop
def holds (cs : List Clause) (s : State) : Prop :=
  ∃ qs, clauses cs = some qs ∧ ∀ q ∈ qs, q.eval s = some true

def declares (f : Func) : Bool :=
  decide (clauses f.requires = some requires ∧ clauses f.ensures = some ensures)

theorem needs {f : Func} (ok : declares f = true) (s : State) :
    holds f.requires s ↔ 3 ≤ Seq.len s.message := by
  unfold declares at ok
  have h := (decide_eq_true_eq.mp ok).1
  simp [holds,h,requires,Predicate.eval,Word.eval,State.bytes]

private theorem atIndex (xs : List Int) (i : Nat) (ok : (i : Int) < Seq.len xs) :
    xs[i]? = some (Seq.get xs i) := by
  have lt : i < xs.length := by simpa [Seq.len] using ok
  simp [Seq.get,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]

theorem keeps {f : Func} (ok : declares f = true) {s : State}
    (valid : Contract s.before s.current s.status) : holds f.ensures s := by
  unfold declares at ok
  refine ⟨ensures,(decide_eq_true_eq.mp ok).2,?_⟩
  intro q mem
  simp only [ensures,List.mem_cons,List.not_mem_nil,or_false] at mem
  have same := valid.same
  rcases mem with rfl|rfl|rfl|rfl
  · have status := valid.status
    simp [Predicate.eval,Word.eval]
    split <;> simp_all <;> omega
  · have short := valid.small
    simpa [Predicate.eval,Word.eval,State.bytes] using short
  · by_cases h : 0 < Seq.len s.current ∧ Seq.len s.current < 96
    · have a := atIndex s.current 0 (by omega)
      have b := atIndex s.before 0 (by omega)
      simp [Predicate.eval,Word.eval,State.bytes,h.1,h.2,a,b,valid.first h]
    · by_cases pos : 0 < Seq.len s.current
      · have ge : ¬ Seq.len s.current < 96 := by omega
        simp [Predicate.eval,Word.eval,State.bytes,pos,ge]
      · simp [Predicate.eval,Word.eval,State.bytes,pos]
  · by_cases h : 96 < Seq.len s.current
    · have a := atIndex s.current 96 (by omega)
      have b := atIndex s.before 96 (by omega)
      simp [Predicate.eval,Word.eval,State.bytes,h,a,b,valid.suffix h]
    · simp [Predicate.eval,Word.eval,State.bytes,h]

end Makoto.S1.HostPrefix.Specification
