import FeatureConfig
import DimensionRows

/-! The two models receive the same current length. The other helper
reply comes from the actual alias table and initialized feature vector. -/
namespace NiuePay.FeatureBank
open ExecutionDimensions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def resolve (k : String) : Option Feature := aliases.lookup k

def supported (d : Decoder) : Bool :=
  (resolve d.feature).any fun i => i.val > 7

theorem all_routes : ExecutionDimensions.inventory.all supported = true := by decide

theorem routed (d : Decoder) (h : d ∈ ExecutionDimensions.inventory) :
    ∃ i : Feature, resolve d.feature = some i ∧ 7 < i.val := by
  have ok := List.all_eq_true.mp all_routes d h
  unfold supported at ok
  cases e : resolve d.feature with
  | none => simp [e] at ok
  | some i => exact ⟨i,rfl,by simpa [e] using ok⟩

def dimension (d : Decoder) (word : Nat) (length : Int)
    (c : Bool) (a r : Bank) (clear : Bool) : Option Result := do
  let i ← resolve d.feature
  if c then
    let t ← program a r clear
    let b ← get t i
    emitted d word (fun _ => length) (fun _ => b)
  else
    return ExecutionDimensions.sail d word (fun _ => length) (fun _ => sail a r clear i.val)

theorem from_vector (d : Decoder) (h : d ∈ ExecutionDimensions.inventory) (word : Nat) (length : Int)
    (c : Bool) (a r : Bank) (clear : Bool) :
    ∃ i : Feature, resolve d.feature = some i ∧
      dimension d word length c a r clear = some
        (ExecutionDimensions.sail d word (fun _ => length) (fun _ => r i.val)) := by
  obtain ⟨i,route,hi⟩ := routed d h
  refine ⟨i,route,?_⟩
  have bit : sail a r clear i.val = r i.val := by
    simp [sail,i.isLt,show ¬ i.val ≤ 7 by omega]
  cases c <;> simp only [dimension,route,Option.bind_eq_bind,Option.bind_some,
    Bool.false_eq_true,↓reduceIte,initialized,lookup,bit,covered d h] <;> rfl

theorem both (d : Decoder) (h : d ∈ ExecutionDimensions.inventory) (word : Nat) (length : Int)
    (a r : Bank) (clear : Bool) :
    dimension d word length true a r clear = dimension d word length false a r clear := by
  obtain ⟨_,e,left⟩ := from_vector d h word length true a r clear
  obtain ⟨_,u,right⟩ := from_vector d h word length false a r clear
  cases Option.some.inj (e.symm.trans u)
  exact left.trans right.symm

example : resolve "HaveSMEB16B16" = some ⟨253, by decide⟩ := by decide
example : resolve "HaveSMEB16B16" ≠ some ⟨251, by decide⟩ := by decide
example : resolve "HaveSME_unknown" = none := by decide

/- The length routines are abstracted to normal replies. The trace
records both the unconditional streaming read and every extra read. -/
inductive Ask where
  | svl | sme | sm | nsvl
  deriving DecidableEq

def lengthRead (name : String) (c : Bool) (a r : Bank) (clear sm : Bool)
    (svl nsvl : Int) : Option (List Ask × Int) := do
  if name = "CurrentSVL_read" then return ([.svl],svl)
  guard (name = "CurrentVL_read")
  let i ← resolve "HaveSME"
  let enabled ← if c then (program a r clear).bind (fun t => get t i)
                else some (sail a r clear i.val)
  let events := if enabled then [Ask.svl,.sme,.sm] else [.svl,.sme]
  let stream := if c then (if enabled then sm.toNat == 1 else false) else enabled && sm
  return if stream then (events,svl) else (events ++ [.nsvl],nsvl)

theorem current_helpers :
    ExecutionDimensions.inventory.all (fun d =>
      d.current == "CurrentSVL_read" || d.current == "CurrentVL_read") = true ∧
    resolve "HaveSME" = some ⟨233,by decide⟩ := by decide

theorem reply (d : Decoder) (h : d ∈ ExecutionDimensions.inventory)
    (a r : Bank) (clear sm : Bool) (svl nsvl : Int) :
    ∃ answer, ∀ c : Bool, lengthRead d.current c a r clear sm svl nsvl = some answer := by
  have hr := List.all_eq_true.mp current_helpers.1 d h
  simp only [Bool.or_eq_true,beq_iff_eq] at hr
  rcases hr with first | other
  · exact ⟨([.svl],svl),fun _ => by simp [lengthRead,first]⟩
  · let events := if r 233 then [Ask.svl,.sme,.sm] else [.svl,.sme]
    refine ⟨if r 233 && sm then (events,svl) else (events ++ [.nsvl],nsvl),?_⟩
    intro c
    cases c <;> cases sm <;> cases bit : r 233 <;>
      simp [lengthRead,other,guard,current_helpers.2,query,sail,events,bit,
        show (233 : Feature).val = 233 by rfl]

def request (d : Decoder) (word : Nat) (c : Bool) (a r : Bank) (clear sm : Bool)
    (svl nsvl : Int) : Option (List Ask × Result) := do
  let (trace,length) ← lengthRead d.current c a r clear sm svl nsvl
  let out ← dimension d word length c a r clear
  return (trace,out)

theorem requests (d : Decoder) (h : d ∈ ExecutionDimensions.inventory) (word : Nat)
    (a r : Bank) (clear sm : Bool) (svl nsvl : Int) :
    ∃ trace value, ∀ c : Bool,
      request d word c a r clear sm svl nsvl = some (trace,value) := by
  obtain ⟨⟨trace,len⟩,same⟩ := reply d h a r clear sm svl nsvl
  obtain ⟨i,_,result⟩ := from_vector d h word len false a r clear
  refine ⟨trace,ExecutionDimensions.sail d word (fun _ => len) (fun _ => r i.val),?_⟩
  intro c
  cases c <;> simp [request,same,both d h,result]

#print axioms current_helpers
#print axioms reply
#print axioms requests
#print axioms all_routes
#print axioms routed
#print axioms from_vector
#print axioms both
end NiuePay.FeatureBank
