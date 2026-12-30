import DataStreamControl

/-! A useful nontrivial postcondition for readers with a fallback:
    all successful returns supply a byte. Recognize its Core expression
    independently of source locations. Interpret it through the original
    clauses and the ordinary call's return type. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def present : Clause → Bool
  | ⟨⟨.Binary .Eq ⟨.Tag ⟨.Result,.Option (.Int .U8),_⟩,.MathInt,_⟩
      ⟨.Int "1",.MathInt,_⟩,.Bool,_⟩,_,_⟩ => true
  | _ => false

def total (bs : List UInt8) : Option (Schema.Program × Nat × Packet) := do
  let (p,t) ← verify bs
  let i ← p.entry
  let f ← p.fns[i]?
  guard (f.body.isSome && f.params.isEmpty && f.requires.isEmpty &&
    !f.mayDiverge && optionalByte f.ret && f.ensures.any present)
  return (p,i,t)

variable {p : Schema.Program} {f : Func} {i : Nat} {b : Budget} {n : Nat}
  {bs : List UInt8} {t : Packet} {input : Oracle} {out : Good} {v : Value}

theorem entry (ok : total bs = some (p,i,t)) :
    verify bs = some (p,t) ∧ p.entry = some i ∧ ∃ f code,
    p.fns[i]? = some f ∧ f.body = some code ∧ f.params = [] ∧ f.requires = [] ∧
    f.mayDiverge = false ∧ f.ret = byteType ∧ f.ensures.any present = true := by
  simp only [total,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,guarded,Bool.and_eq_true,
    Bool.not_eq_true',List.isEmpty_iff,Option.isSome_iff_exists] at ok
  obtain ⟨_,_,checked,_,main,f,index,_,⟨⟨⟨⟨⟨⟨code,body⟩,args⟩,pre⟩,finite⟩,ty⟩,claim⟩,rfl,rfl,rfl⟩ := ok
  exact ⟨checked,main,f,code,index,body,args,pre,finite,optional ty,claim⟩

theorem tagOne [Meaning] {s : Store} (claim : f.ensures.any present = true)
    (post : Promises p f [] s v) : Goal.tagged byteType (Goal.image v) = 1 := by
  obtain ⟨c,mem,shape⟩ := List.any_eq_true.mp claim
  have good := post c mem
  unfold present at shape
  split at shape <;> try contradiction
  have math : Goal.isBool p .MathInt = false := by cbv
  have one : "1".toInt?.getD 0 = 1 := by cbv
  simp only [Goal.mean,Goal.meanBinary,math,one,Goal.judgedYes,
    Bool.false_eq_true,if_false] at good
  have eq := congrArg Image.num good
  simp only [Image.numInt] at eq
  unfold byteType
  omega

def Supplied (v : Value) :=
  ∃ z : Int, 0 ≤ z ∧ z < 256 ∧ v = .node .some [.node (.number z .U8) []]

theorem payload (typed : fits p false 64 byteType v = true)
    (tag : Goal.tagged byteType (Goal.image v) = 1) : Supplied v := by
  unfold byteType at typed
  cases Static.fitsHas typed with
  | gap => contradiction
  | none => exact absurd tag (by cbv)
  | some inner =>
    cases inner with
    | gap => contradiction
    | number range =>
      simp [Data.inRange,Data.signed,Data.bits] at range
      exact ⟨_,range.1,range.2,rfl⟩

theorem supplied [Meaning] (index : p.fns[i]? = some f) (ret : f.ret = byteType)
    (claim : f.ensures.any present = true)
    (post : Promises p f [] out.memory.live.store out.value)
    (safe : Calls.Ensures p i [] b n out input) : Supplied out.value := by
  obtain ⟨g,_,_,_,begins,_,_,_,_,_,fit,_⟩ := safe
  have eq := Option.some.inj (begins.2.1.symm.trans index)
  rw [eq,ret] at fit
  exact payload fit (tagOne claim post)

#print axioms entry
#print axioms tagOne
#print axioms payload
#print axioms supplied
end Makoto.S1.Raw.Full.Calls.Series.Control
