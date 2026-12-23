import audit.NativeProof.GroundWord
import Makoto.Proof.Seq

namespace NativeProof.GroundValues
open GroundSource

def arith : Arithmetic → Int → Int → Int
  | .add, a,b => a+b | .sub,a,b => a-b | .mul,a,b => a*b
  | .div,a,b => a/b | .mod,a,b => a%b | .tdiv,a,b => a.tdiv b | .tmod,a,b => a.tmod b

private theorem fits_ok {a b : Int} (h : fits a=some b) : a=b := by
  unfold fits at h; split at h <;> simp_all

private theorem div_ok {a b z v : Int} (h : checkedDiv a b z=some v) : z=v := by
  unfold checkedDiv at h
  split at h
  · contradiction
  · exact fits_ok h

theorem arithmetic (op : Arithmetic) (a b v : Int) (ok : number op a b=some v) : arith op a b=v := by
  cases op <;> simp only [number,arith] at ok ⊢
  all_goals first | exact fits_ok ok | skip
  all_goals by_cases zero : b=0
  all_goals first | (subst b; simpa using ok) | (rw [if_neg zero] at ok; exact div_ok ok)

theorem exponent (k v : Int) (ok : power k=some v) : Makoto.pow2 k=v := by
  unfold power at ok
  split at ok
  · exact fits_ok ok
  · contradiction

def comparison (op : Compare) (a b : Int) : Prop :=
  match op with | .lt => a<b | .le => a≤b | .gt => a>b | .ge => a≥b
theorem comparison_correct (op : Compare) (a b : Int) : GroundSource.compare op a b = true ↔ comparison op a b := by
  cases op <;> simp [GroundSource.compare,comparison]

def bigArith : BigNumber → Int → Int → Int
  | .add,a,b => a+b | .sub,a,b => a-b | .mul,a,b => a*b | .div,a,b => a/b | .mod,a,b => a%b

/-- Folding an arbitrary-precision example uses unbounded integers. It refuses
a zero divisor and keeps the Euclidean quotient and remainder of the prelude. -/
theorem big_arithmetic (op : BigNumber) (a b v : Int) (ok : bigNumber op a b=some v) :
    bigArith op a b=v := by
  cases op <;> simp only [bigNumber] at ok
  all_goals first | exact Option.some.inj ok | skip
  all_goals
    split at ok
    · contradiction
    · exact Option.some.inj ok

def bigComparison : BigRelation → Int → Int → Prop
  | .eq,a,b => a=b | .ne,a,b => a≠b | .lt,a,b => a<b | .le,a,b => a≤b | .gt,a,b => a>b | .ge,a,b => a≥b
theorem big_comparison (op : BigRelation) (a b : Int) :
    bigRelation op a b=true ↔ bigComparison op a b := by
  cases op <;> simp [bigRelation,bigComparison]

/-- A host conversion to usize can fail for an enormous positive Int.
If the sequence length fits the host, that index is already out of range. -/
def hostIndex (capacity : Nat) (i : Int) : Option Nat :=
  if 0≤i ∧ i.toNat<capacity then some i.toNat else none

def read [Inhabited α] (capacity : Nat) (s : List α) (i : Int) : α :=
  ((hostIndex capacity i).bind (fun j => s[j]?)).getD default

def update (capacity : Nat) (s : List α) (i : Int) (v : α) : List α :=
  match hostIndex capacity i with
  | some j => if j<s.length then s.set j v else s
  | none => s

theorem read_correct [Inhabited α] (s : List α) (i : Int) (cap : Nat) (valid : s.length≤cap) :
    read cap s i=Makoto.Seq.get s i := by
  by_cases pos : 0≤i
  · by_cases inside : i.toNat<cap
    · simp [read,hostIndex,pos,inside,Makoto.Seq.get,List.getD_eq_getElem?_getD]
    · simp [read,hostIndex,inside,Makoto.Seq.get,pos,List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show s.length≤i.toNat by omega)]
  · simp [read,hostIndex,pos,Makoto.Seq.get]

theorem update_correct (s : List α) (i : Int) (v : α) (cap : Nat) (valid : s.length≤cap) :
    update cap s i v=Makoto.Seq.update s i v := by
  by_cases hi : 0≤i
  · by_cases inside : i.toNat<s.length
    · simp [update,hostIndex,inside,hi,show i.toNat<cap by omega,Makoto.Seq.update]
    · have out := List.set_eq_of_length_le (l := s) (a := v) (show s.length≤i.toNat by omega)
      by_cases host : i.toNat<cap <;> simp [update,hostIndex,host,inside,hi,Makoto.Seq.update,out]
  · simp [update,hostIndex,hi,Makoto.Seq.update]

def lo (length : Nat) (a : Int) := min a.toNat length
def hi (length : Nat) (a b : Int) := min length (max (lo length a) b.toNat)
def slice (s : List α) (a b : Int) :=
  (s.drop (lo s.length a)).take (hi s.length a b-lo s.length a)

theorem slice_correct (s : List α) (a b : Int) : slice s a b=Makoto.Seq.subrange s a b := by
  unfold slice Makoto.Seq.subrange
  rw [List.drop_eq_drop_min (l := s) (i := a.toNat)]
  apply List.take_eq_take_iff.mpr
  simp [lo,hi]
  omega

theorem repeated_read [Inhabited α] (n : Nat) (v : α) (i : Int) :
    (if 0≤i ∧ i<(n : Int) then v else default) = Makoto.Seq.get (List.replicate n v) i := by
  unfold Makoto.Seq.get
  by_cases h : 0≤i
  · by_cases inside : i < (n:Int)
    · simp [h,inside,List.getD_eq_getElem?_getD,show i.toNat<n by omega]
    · simp [h,inside,List.getD_eq_getElem?_getD,show ¬i.toNat<n by omega]
  · simp [h]

theorem repeated_slice (n : Nat) (v : α) (a b : Int) :
    List.replicate (hi n a b-lo n a) v=Makoto.Seq.subrange (List.replicate n v) a b := by
  rw [←slice_correct]
  simp [slice,List.take_replicate,List.drop_replicate,lo,hi]
  congr 1
  omega

theorem scalar_sequence_equality [DecidableEq α] (a b : List α) (n : Nat) (v : α)
    (short : a.length < cap) (long : cap≤n) :
    decide (a=b)=(a==b) ∧ a≠List.replicate n v := by
  refine ⟨by apply Bool.eq_iff_iff.mpr; simp,?_⟩
  intro e
  have h := congrArg List.length e
  simp at h
  omega

inductive StoredList (α : Type) where
  | plain (xs : List α) | repeated (n : Nat) (v : α)
  deriving DecidableEq

def materialize : StoredList α → List α | .plain s => s | .repeated n v => List.replicate n v
def canonical (cap : Nat) : StoredList α → Prop | .plain s => s.length<cap | .repeated n _ => cap≤n

theorem representation_injective (cap : Nat) (positive : 0<cap) (a b : StoredList α)
    (ha : canonical cap a) (hb : canonical cap b) :
    materialize a=materialize b ↔ a=b := by
  refine ⟨?_,fun h => congrArg materialize h⟩
  intro eqn
  have len := congrArg List.length eqn
  cases a <;> cases b <;> simp [materialize,canonical] at eqn ha hb len ⊢
  · exact eqn
  · omega
  · omega
  · obtain rfl := len
    rename_i n v w
    cases n with
    | zero => omega
    | succ n => exact ⟨rfl,eqn.2.resolve_left (by omega)⟩

theorem option_range (o : Option α) (P : α → Prop) :
    (∀ x, o=some x → P x) ↔ (match o with | none => True | some x => P x) := by cases o <;> simp
theorem option_witness (o : Option α) (P : α → Prop) :
    (∃ x, o=some x ∧ P x) ↔ (match o with | none => False | some x => P x) := by cases o <;> simp

/-- Ukehi's half-open loop may stop at the first witness or counterexample.
Its fallback is the quantifier's value for an empty range. -/
def scan (all : Bool) (p : Int → Option Bool) : Nat → Int → Option Bool
  | 0,_ => some all
  | n+1,lo => do
    let v ← p lo
    if v=all then scan all p n (lo+1) else some (!all)

def onRange (P : Int → Prop) (all : Bool) (a b : Int) :=
  if all then ∀ j, a≤j → j<b → P j else ∃ j, a≤j ∧ j<b ∧ P j

theorem enumeration (all : Bool) (p : Int → Option Bool) (P : Int → Prop)
    (sound : ∀ i b, p i=some b → (b=true ↔ P i)) (lo : Int) (n : Nat) (v : Bool)
    (ok : scan all p n lo=some v) : (v=true ↔ onRange P all lo (lo+(n:Int))) := by
  induction n generalizing lo v with
  | zero =>
    simp [scan] at ok
    subst v
    cases all <;> simp [onRange] <;> omega
  | succ n ih =>
    cases hp : p lo with
    | none => simp [scan,hp] at ok
    | some first =>
      have firstTruth := sound _ _ hp
      by_cases matchAll : first=all
      · simp [scan,hp,matchAll] at ok
        have tail := ih (lo+1) _ ok
        have bound : lo+1+(n:Int)=lo+((n+1:Nat):Int) := by omega
        rw [bound] at tail
        cases all <;> subst first <;> simp [onRange] at tail firstTruth ⊢ <;> grind
      · simp [scan,hp,matchAll] at ok
        cases v <;> cases all <;> cases first <;> simp at ok matchAll
        all_goals simp [onRange] at firstTruth ⊢
        all_goals grind

theorem empty_or_inverted (lo hi : Int) (rev : hi≤lo) (all : Bool) (P : Int → Prop) :
    all=true ↔ onRange P all lo hi := by cases all <;> simp [onRange] <;> omega

theorem element_domain (xs : List Int) (lo hi : Int) :
    xs.all (fun v => decide (lo≤v ∧ v≤hi))=true ↔
      ∀ i : Int, 0≤i → i<Makoto.Seq.len xs → lo≤Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i≤hi := by
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro good i il ih
    have h : i.toNat<xs.length := by unfold Makoto.Seq.len at ih; omega
    simpa [Makoto.Seq.get,il,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using
      good xs[i.toNat] (List.getElem_mem _)
  · intro good v member
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp member
    have h := good (j:Int) (by omega) (by simpa [Makoto.Seq.len] using hj)
    simpa [Makoto.Seq.get,hj,List.getD_eq_getElem?_getD,e] using h

end NativeProof.GroundValues
