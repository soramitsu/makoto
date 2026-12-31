import DataStreamRangePacket

/-! Recognize a closed integer interval on any signed or unsigned
    result. The proof reads the actual postcondition, including its
    decimal literals, and recovers the typed number returned by Core. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def within (width : IntTy) (lo hi : Int) : Clause → Bool
  | ⟨⟨.Binary .And
      ⟨.Binary .Le ⟨.Int lower,.MathInt,_⟩
        ⟨.Lift ⟨.Result,.Int first,_⟩,.MathInt,_⟩,.Bool,_⟩
      ⟨.Binary .Le ⟨.Lift ⟨.Result,.Int second,_⟩,.MathInt,_⟩
        ⟨.Int upper,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩,_,_⟩ =>
    decide (width = first ∧ width = second ∧ lower.toInt? = some lo ∧ upper.toInt? = some hi)
  | _ => false

def total (bs : List UInt8) (rounds : Nat) (width : IntTy) (lo hi : Int) :
    Option (Schema.Program × Nat × Packet) := do
  let (p,t) ← verify bs rounds
  let i ← p.entry
  let f ← p.fns[i]?
  guard (f.body.isSome && f.params.isEmpty && f.requires.isEmpty &&
    !f.mayDiverge && decide (f.ret = .Int width) && f.ensures.any (within width lo hi))
  return (p,i,t)

def Bounded (width : IntTy) (lo hi : Int) (v : Value) :=
  ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ v = Full.number z width

variable {p : Schema.Program} {f : Func} {i : Nat} {b : Budget} {n : Nat}
    {bs : List UInt8} {t : Packet} {input : Oracle} {out : Good} {v : Value}
    {width : IntTy} {lo hi : Int} {rounds : Nat}

theorem entry (ok : total bs rounds width lo hi = some (p,i,t)) :
    verify bs rounds = some (p,t) ∧ p.entry = some i ∧ ∃ f code,
    p.fns[i]? = some f ∧ f.body = some code ∧ f.params = [] ∧ f.requires = [] ∧
    f.mayDiverge = false ∧ f.ret = .Int width ∧ f.ensures.any (within width lo hi) = true := by
  simp only [total,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,guarded,Bool.and_eq_true,
    Bool.not_eq_true',List.isEmpty_iff,Option.isSome_iff_exists,decide_eq_true_eq] at ok
  obtain ⟨_,_,checked,_,main,f,index,_,⟨⟨⟨⟨⟨⟨code,body⟩,args⟩,pre⟩,finite⟩,ty⟩,claim⟩,rfl,rfl,rfl⟩ := ok
  exact ⟨checked,main,f,code,index,body,args,pre,finite,ty,claim⟩

theorem payload [Meaning] {s : Store} (claim : f.ensures.any (within width lo hi) = true)
    (post : Promises p f [] s v) (typed : fits p false 64 (.Int width) v = true) :
    Bounded width lo hi v := by
  obtain ⟨c,mem,shape⟩ := List.any_eq_true.mp claim
  obtain ⟨z,rfl,_⟩ := Static.isNumber (Static.fitsHas typed)
  have good := post c mem
  unfold within at shape
  split at shape <;> try contradiction
  obtain ⟨_,_,low,high⟩ := of_decide_eq_true shape
  refine ⟨z,?_,?_,rfl⟩
  all_goals
    simp only [Goal.mean,Goal.meanBinary,low,high,Option.getD_some,Goal.judgedYes,
      Goal.image,Full.number,Goal.label,List.map_nil,Image.numInt,Goal.intOp,Goal.compared] at good
  · exact good.1
  exact good.2

theorem resultBound [Meaning] (index : p.fns[i]? = some f) (ret : f.ret = .Int width)
    (claim : f.ensures.any (within width lo hi) = true)
    (post : Promises p f [] out.memory.live.store out.value)
    (safe : Calls.Ensures p i [] b n out input) : Bounded width lo hi out.value := by
  obtain ⟨g,_,_,_,begins,_,_,_,_,_,fit,_⟩ := safe
  have eq := Option.some.inj (begins.2.1.symm.trans index)
  rw [eq,ret] at fit
  exact payload claim post fit

#print axioms entry
#print axioms payload
#print axioms resultBound
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
