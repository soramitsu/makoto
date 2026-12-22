import InnerMaskArithmetic
import RequestRows
import PathRows

namespace NiuePay.InnerMasks
open ExecutionReplies ExecutionWrites InnerPaths InnerRequests
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def sourceValue : List Int → Value
  | [n,s,r,i,m] => sail n.toNat s.toNat r.toNat (test i) m.toNat
  | _ => .error wrongWidth

def emittedValue : List Int → Value
  | [n,s,r,i,m] => emitted n.toNat s.toNat r.toNat (test i) m.toNat
  | _ => .error wrongWidth

theorem result_eq (xs : List Int) : project (sourceValue xs) = result xs := by
  unfold sourceValue
  split
  · exact reply _ _ _ _ _
  · unfold result
    split
    · rename_i absent; exact False.elim (absent _ _ _ _ _ rfl)
    · rfl

theorem agreement (mode : Mode) (word : Nat) :
    emittedValue (args mode word) = sourceValue (args mode word) := by
  cases mode <;> apply InnerMasks.equal <;>
    simp [eval,packed,ExecutionOperands.slice,BitVec.toNat_ofNat] <;> omega

variable {σ : Type}

def onSource (s : Store σ) : Value → Response σ
  | .ok _ => .ok s
  | .error f => .thrown s f

def onC (s : Store σ) : Value → Pending σ
  | .ok _ => ⟨s,none⟩
  | .error f => ⟨s,some f⟩

/-- Instantiate only this helper. Other calls have no assumed contract. -/
def install (base : Handlers σ) : Handlers σ where
  sail q s := if q.name == "DecodeBitMasks" then onSource s (sourceValue q.arguments) else base.sail q s
  emitted q s := if q.name == "DecodeBitMasks" then onC s (emittedValue q.arguments) else base.emitted q s

structure Decoder where
  index : Fin 3909
  name : String
  mode : Mode
  prior : List (Expr × Fault)

def early (ps : List (Expr × Fault)) : List Event :=
  ps.map (fun (q,e) => ⟨q,.raise e⟩)

def site (d : Decoder) : Site :=
  ⟨d.name,"DecodeBitMasks",d.prior.length,terms d.mode⟩

def last (d : Decoder) : Event :=
  ⟨.num 1,.helper "DecodeBitMasks" d.prior.length⟩

def actual (d : Decoder) : Code :=
  inventory.get ⟨d.index.val,by rw [InnerPaths.count]; exact d.index.isLt⟩

def Linked (d : Decoder) :=
  site d ∈ sites ∧ actual d = ⟨early d.prior ++ [last d],[]⟩

def machine (m : Machine σ) (h : Handlers σ) (d : Decoder) :=
  scope m sites d.name (install h)

def guardFault (m : Machine σ) (s : Store σ) : List (Expr × Fault) → Option Fault
  | [] => none
  | (q,f)::ps => if holds m s false q then some f else guardFault m s ps

theorem prior_paths (m : Machine σ) (s : Store σ) (ps : List (Expr × Fault)) (es : List Event) :
    source m (early ps ++ es) s = (match guardFault m s ps with
      | some f => .thrown s f | none => source m es s) ∧
    generated m (early ps ++ es) ⟨s,none⟩ = (match guardFault m s ps with
      | some f => ⟨s,some f⟩ | none => generated m es ⟨s,none⟩) := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ps ih =>
    obtain ⟨q,e⟩ := x
    change source m (⟨q,.raise e⟩ :: (early ps ++ es)) s = _ ∧
      generated m (⟨q,.raise e⟩ :: (early ps ++ es)) ⟨s,none⟩ = _
    cases hit : holds m s false q <;>
      simp [source,generated,guardFault,sourceAction,generatedAction,test_agreement,hit,stop,ih]

theorem request_args (m : Machine σ) (s : Store σ) (d : Decoder) (c : Bool) :
    (request m s (site d) c).arguments = args d.mode m.lengths.word := fields _ _ _

theorem last_action (m : Machine σ) (h : Handlers σ) (s : Store σ) (d : Decoder)
    (link : Linked d) :
    let v := sourceValue (args d.mode m.lengths.word)
    source (machine m h d) [last d] s = onSource s v ∧
    generated (machine m h d) [last d] ⟨s,none⟩ = onC s v := by
  have located : find sites d.name "DecodeBitMasks" d.prior.length = some (site d) :=
    matched _ link.1
  have src : sourceAction (machine m h d) s (last d).action =
      onSource s (sourceValue (args d.mode m.lengths.word)) := by
    change (machine m h d).sail "DecodeBitMasks" d.prior.length s = _
    simp only [machine,scope,located,install,request_args]
    rfl
  have dst : generatedAction (machine m h d) s (last d).action =
      onC s (sourceValue (args d.mode m.lengths.word)) := by
    change (machine m h d).emitted "DecodeBitMasks" d.prior.length s = _
    simp only [machine,scope,located,install,request_args,agreement]
    rfl
  have active (c : Bool) : holds (machine m h d) s c (last d).active = true := by cases c <;> rfl
  simp only [source,generated,active,if_true,Option.isSome_none,Bool.false_eq_true,if_false,src,dst]
  cases sourceValue (args d.mode m.lengths.word) <;> exact ⟨rfl,trivial⟩

#print axioms result_eq
#print axioms agreement
#print axioms prior_paths
#print axioms request_args
#print axioms last_action
end NiuePay.InnerMasks
