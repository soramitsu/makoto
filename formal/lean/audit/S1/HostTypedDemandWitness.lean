import HostTypedDemandValues
import HostTypedCarrierValuation

/-! Strict carrier witnesses in the order of the original parameters.
    Sequence type names are read through the specification carrier,
    while lengths and machine ranges are checked at full strength. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}

abbrev Carrier (p : Schema.Program) (t : Schema.Ty) := Fit p true (Carriers.carrier t)

def Fits (p : Schema.Program) : List Schema.Ty → List Image → Prop
  | [],[] => True
  | t::ts,d::ds => Carrier p t d ∧ Fits p ts ds
  | _,_ => False

def types (g : SpecFn) := g.locals.map (·.ty)

def Signature (p : Schema.Program) (g : SpecFn) (ds : List Image) :=
  g.params = List.range g.locals.length ∧ Fits p (types g) ds

def Ready (p : Schema.Program) (i : Nat) (g : SpecFn) (ds : List Image) :=
  p.specFns[i]? = some g ∧ Signature p g ds ∧ Permit p i ds

def simpleType : Schema.Ty → Bool
  | .MathInt | .Int _ | .Seq _ => true
  | _ => false

def seed : Schema.Ty → Image
  | .Seq _ => .node .list []
  | _ => .int 0

def checkRole (g : SpecFn) : Bool :=
  decide (g.params = List.range g.locals.length) &&
    match route g with
    | some .free => (types g).all simpleType
    | some .visit => decide (types g = [.Seq (.Int .U8),.MathInt])
    | some .divisor => decide (types g = [.Int .I32,.Int .I32])
    | none => false

theorem fitsSeed (ok : simpleType t = true) : Carrier p t (seed t) := by
  cases t <;> try contradiction
  case Int w =>
    apply Fit.int
    intro _
    cases w <;> decide
  case MathInt => exact Fit.math
  case Seq => exact Fit.slice (fun _ => Nat.zero_le _) (fun _ bad => by contradiction)

theorem fitsAll {ts : List Schema.Ty} (ok : ts.all simpleType = true) :
    Fits p ts (ts.map seed) := by
  induction ts with
  | nil => trivial
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ⟨fitsSeed ok.1,ih ok.2⟩

theorem width {ts : List Schema.Ty} (ok : Fits p ts ds) : ds.length = ts.length := by
  induction ts generalizing ds with
  | nil => cases ds <;> first | rfl | contradiction
  | cons _ _ ih =>
    cases ds with
    | nil => contradiction
    | cons d rest =>
      rw [Fits] at ok
      exact congrArg Nat.succ (ih ok.2)

theorem arity (ok : Signature p g ds) : ds.length = g.params.length := by
  rw [width ok.2,types,List.length_map,ok.1,List.length_range]

theorem exampleByte : Carrier p (.Seq (.Int .U8)) (row [0]) := by
  apply Fit.slice
  · intro _
    unfold most
    split <;> decide
  intro item mem
  change item ∈ [Image.int 0] at mem
  cases List.mem_singleton.mp mem
  exact Fit.int (fun _ => by decide)

theorem legalByte : Inside [0] 0 := by
  refine ⟨?_,by decide⟩
  intro n lo hi
  change n < 1 at hi
  have eq : n = 0 := by omega
  subst n
  decide

theorem typed (idx : p.specFns[i]? = some g) (ok : checkRole g = true) :
    ∃ ds, Ready p i g ds := by
  obtain ⟨params,supported⟩ := Bool.and_eq_true_iff.mp ok
  have order := of_decide_eq_true params
  cases rt : route g with
  | none => rw [rt] at supported; contradiction
  | some role =>
    cases role with
    | free =>
      rw [rt] at supported
      exact ⟨(types g).map seed,idx,⟨order,fitsAll supported⟩,g,.free,idx,rt,trivial⟩
    | divisor =>
      simp only [rt,decide_eq_true_eq] at supported
      refine ⟨[.int 0,.int 1],idx,⟨order,?_⟩,g,.divisor,idx,rt,0,1,by decide,rfl⟩
      rw [supported]
      exact ⟨Fit.int (fun _ => by decide),Fit.int (fun _ => by decide),trivial⟩
    | visit =>
      simp only [rt,decide_eq_true_eq] at supported
      refine ⟨[row [0],.int 0],idx,⟨order,?_⟩,g,.visit,idx,rt,[0],0,legalByte,rfl⟩
      rw [supported]
      exact ⟨exampleByte,Fit.math,trivial⟩

#print axioms arity
#print axioms typed
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed
