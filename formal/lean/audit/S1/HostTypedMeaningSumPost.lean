import HostTypedMeaningNeutral
import HostTypedMeaningLoans

/-! A conservation postcondition compares the actual returned words
    with the arguments passed at entry. Both domain guards follow
    from the machine's typing properties, even for a failed transfer
    that returns normally. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def Loans (p : Schema.Program) (f : Func) (t : Store) : Prop :=
  ∀ j ∈ Calls.mutsOf f, ∀ d, f.locals[j]? = some d → Static.Has p false d.ty (Goal.slot t j)

def Compared (p : Schema.Program) (m : Meaning) (r : Table) (f : Func)
    (args : List Value) (t : Store) (v : Value) (e : Spec) :=
  let view := View.mk (finals f (inputs args) t) (inputs args) (image v) (fun _ => .unit)
  @mean m p view e = @mean (interpretation p r) p view e

variable {p : Schema.Program} {f : Func} {m : Meaning} {r : Table}
  {args : List Value} {t : Store} {v : Value} {e : Spec}

theorem recovered {obs : HostLive.Machine.Obs} {a : HostBox.Request obs}
    {out : Answer Raw.Window (HostBox.Memory obs) Value}
    (idx : p.fns[a.fid]? = some f) (run : HostReserve.enter p a = .success out) :
    Loans p f out.memory.host.calls.live.store :=
  fun _ loan _ typed => HostLive.StaticFlow.ReturnSlots.Reserved.returned idx run loan typed

theorem words {s : Value} (valid : Static.Has p false (.Slice (.Int .U64)) s) :
    ∃ xs, image s = row xs ∧ WordsOK xs := by
  cases valid with
  | gap bad => contradiction
  | @slice _ values _ all =>
    have item : ∀ a ∈ values, image a = .int (image a).num ∧
        0 ≤ (image a).num ∧ (image a).num ≤ 18446744073709551615 := by
      intro a mem
      cases all a mem with
      | gap bad => contradiction
      | @number _ n ok =>
        have r : 0 ≤ n ∧ n < 18446744073709551616 := of_decide_eq_true ok
        simp [image,label,Image.num]
        omega
    refine ⟨values.map (fun a => (image a).num),?_,?_⟩
    · simp only [image,label,Option.getD_some,row]
      rw [List.map_map]
      exact congrArg (Image.node .list) (List.map_congr_left fun a mem => (item a mem).1)
    intro i lo hi
    simp only [Makoto.Seq.len,List.length_map] at hi
    have idx : i.toNat < values.length := by omega
    simpa only [Makoto.Seq.get,if_pos lo,List.getD,List.getElem?_map,List.getElem?_eq_getElem idx,
      Option.map_some,Option.getD_some] using (item _ (List.getElem_mem idx)).2

def conservation (p : Schema.Program) (f : Func) (e : Spec) : Bool :=
  decide (0 < p.specFns.length) &&
  match f.locals,f.params,e with
  | ⟨_,.Slice (.Int .U64),_,_,_⟩ :: _,⟨0,.RefMut⟩ :: _,
    ⟨.Binary .Eq
      ⟨.Call 0 [⟨.View ⟨.Local 0,_,_⟩,_,_⟩],.MathInt,_⟩
      ⟨.Call 0 [⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩],.MathInt,_⟩,_,_⟩ => true
  | _,_,_ => false

theorem conserved (defs : accepts p .sum = true) (law : Follows p m)
    (good : Static.Admissible p f args) (loans : Loans p f t)
    (ok : conservation p f e = true) : Compared p m .sum f args t v e := by
  obtain ⟨index,form⟩ := Bool.and_eq_true_iff.mp ok
  have bound := of_decide_eq_true index
  split at form <;> try contradiction
  rename_i locals params
  have pos : 0 < args.length := by rw [good.count,params]; simp
  have has : Static.Has p false (.Slice (.Int .U64)) args[0] :=
    Static.fitsHas (good.typed 0 _ _ (List.getElem?_eq_getElem pos) (by rw [locals]; rfl))
  have got : Static.Has p false (.Slice (.Int .U64)) (Goal.slot t 0) :=
    loans 0 (by simp [Calls.mutsOf,params,Calls.params]) _ (by rw [locals]; rfl)
  obtain ⟨xs,x,first⟩ := words has
  obtain ⟨ys,y,last⟩ := words got
  have old : inputs args 0 = row xs := by simp [inputs,pos,x]
  have new : finals f (inputs args) t 0 = row ys := by simp [finals,exclusive,params,y]
  have one := valueAgrees (m := m) defs law 0 [row xs] bound ⟨xs,first,rfl⟩
  have two := valueAgrees (m := m) defs law 0 [row ys] bound ⟨ys,last,rfl⟩
  have math : isBool p .MathInt = false := rfl
  simp only [Compared,mean,means,math,Bool.false_eq_true,if_false,new,old,one,two]
  rfl

#print axioms recovered
#print axioms words
#print axioms conserved
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
