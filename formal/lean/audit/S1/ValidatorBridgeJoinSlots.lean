import ValidatorBridgeJoinSafe
import DataSubsetCert

/-! The static fragment contains no calls. Check an individual
    function at its original slot even if other bodies require
    features outside this validator. Decode with byte-sized fuel. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Static

variable {p : Schema.Program} {f : Func} {fuel fid n k : Nat} {args : List Value}
variable {s t : Store} {c z : Config Window} {b : Budget} {why : Fault}

theorem localFaults (ok : functionAt p f fuel = true) (begins : Begins p fid args b f c s)
    (path : Live machine engine p f b k c s z t) (bad : Fails machine engine p f b z t why) :
    (why = .limit ∧ spent machine b z = true) ∨
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  have good := functionOf ok
  have closed := closedOf good
  exact (blames closed (remains closed (entered good begins) path) bad).imp id named.mp

theorem outcome {code : Block} (ok : functionAt p f fuel = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    (∃ out, enter p fid args b n = .success out ∧ Ensures p fid args b n out) ∨
    ∃ why i ticks, enter p fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  cases result : enter p fid args b n with
  | success out => exact .inl ⟨out,rfl,ensured result⟩
  | rejected why i ticks =>
    refine .inr ⟨why,i,ticks,rfl,?_⟩
    rcases Nat.eq_zero_or_pos b.depth with zero | depth
    · simp [enter,zero] at result
      simp [← result.1]
    obtain ⟨c,s,begins,_⟩ := begun (functionOf ok) index body good depth
    obtain ⟨k,z,t,_,path,stops,_⟩ := refused begins result
    rcases stops.2 with ⟨_,eq,_⟩ | ⟨_,_,bad⟩
    · simp [eq,engine]
    rcases localFaults ok begins path bad with ⟨rfl,_⟩ | known
    · simp
    exact List.mem_append_left [Fault.limit] known

def verify (bs : List UInt8) (slots : List Nat) (fuel : Nat) : Bool :=
  !slots.isEmpty && (Goal.Subset.readCore bs).any fun p =>
    slots.all fun i => p.fns[i]?.any fun f => f.body.isSome && functionAt p f fuel

def SafeSlot (bs : List UInt8) (p : Schema.Program) (i : Nat) : Prop :=
  ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
    ∀ args b n, Admissible p f args →
      (∃ out, entryAt (bs.length+1) bs i args b n = .success out ∧ Ensures p i args b n out) ∨
      ∃ why pos ticks, entryAt (bs.length+1) bs i args b n = .rejected why pos ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]

theorem verified {bs : List UInt8} {slots : List Nat}
    (ok : verify bs slots fuel = true) :
    slots ≠ [] ∧ ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ ∀ i ∈ slots, SafeSlot bs p i := by
  simp only [verify,Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true,List.all_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨someSlot,p,read,test⟩ := ok
  rw [Goal.Subset.readExact] at read
  refine ⟨fun empty => by simp [empty] at someSlot,p,uniqueAt read,?_⟩
  intro i inside
  obtain ⟨f,index,⟨code,body⟩,checked⟩ := test i inside
  refine ⟨f,code,index,body,?_⟩
  intro xs budget fuel good
  rw [entryRead read]
  exact outcome checked index body good

#print axioms localFaults
#print axioms outcome
#print axioms verified
end Makoto.S1.ValidatorBridge.Flow.Joins
