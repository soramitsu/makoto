import HostHeapKeepRun
import HostHeapVecPackage

/-! Recover the source equality from the unchanged parameter in the
    initial store and the actual value returned by the machine. -/
namespace Makoto.S1.HostReserve.StaticBox.Keep
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def equality (j : Nat) (ty : IntTy) (c : Clause) : Bool :=
  match c.prop with
  | ⟨.Binary .Eq ⟨.Result,.Int t,_⟩ ⟨.Local l,.Int u,_⟩,.Bool,_⟩ =>
    decide (l = j ∧ t = ty ∧ u = ty)
  | _ => false

def checked (p : Schema.Program) (f : Func) (code : Block) : Bool :=
  Calls.declared p f && match f.ret with
    | .Int ty => (List.range f.params.length).any fun j =>
      (f.params[j]?).any (fun q => decide (q.localId = j ∧ q.mode = .Value)) &&
      (f.locals[j]?).any (fun d => decide (d.ty = .Int ty)) &&
      f.ensures.all (equality j ty) &&
      scan p f j (Static.begin f) code
    | _ => false

variable {p : Schema.Program} {f : Func} {j : Nat} {v : Int} {ty : IntTy}
  {args : List Full.Value} {s : Store} {code : Block}

theorem selected (ok : checked p f code = true) (good : Static.Admissible p f args) :
    Calls.declared p f = true ∧
    ∃ j v ty, f.params[j]? = some ⟨j,.Value⟩ ∧
      args[j]? = some (number v ty) ∧
      f.ensures.all (equality j ty) = true ∧ scan p f j (Static.begin f) code = true := by
  unfold checked at ok
  split at ok
  case h_2 => simp at ok
  rename_i ty ret
  simp only [Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq,
    Option.any_eq_true] at ok
  obtain ⟨decl,j,lt,⟨⟨⟨param,d,declared,typed⟩,claims⟩,line⟩⟩ := ok
  obtain ⟨⟨a,b⟩,param,same,mode⟩ := param
  change a = j at same
  change b = .Value at mode
  subst a b
  have bound : j < args.length := by rw [good.count]; exact lt
  have hit : args[j]? = some args[j] := List.getElem?_eq_getElem bound
  have has := Static.fitsHas (good.typed j _ _ hit declared)
  rw [typed] at has
  obtain ⟨n,value,_⟩ := Static.isNumber has
  exact ⟨decl,j,n,ty,param,hit.trans (congrArg some value),claims,line⟩

open Raw.Full.Goal in
theorem source [Meaning] (param : f.params[j]? = some ⟨j,.Value⟩)
    (input : args[j]? = some (number v ty)) (claims : f.ensures.all (equality j ty) = true) :
    Goal.Promises p f args s (number v ty) := by
  intro c mem
  have claim := List.all_eq_true.mp claims c mem
  unfold equality at claim
  split at claim <;> try contradiction
  rename_i found
  rw [found]
  simp only [decide_eq_true_eq] at claim
  have plain : exclusive f j = false := by rw [exclusive,param]; rfl
  have scalar : isBool p (.Int ty) = false := rfl
  obtain ⟨rfl,rfl,rfl⟩ := claim
  simp [mean,meanBinary,scalar,judgedYes,finals,plain,Goal.inputs,input]

variable [Raw.Full.Goal.Meaning] {obs : Obs} {a : VC.Input} {limit : Bool}

theorem generated (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (ok : checked p f code = true) (good : Static.Admissible p f a.args)
    (time : code.length ≤ a.budget.steps) (depth : 0 < a.budget.depth) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  obtain ⟨decl,k,n,ty,param,input,claims,line⟩ := selected ok good
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) empty,[],[]⟩
  let fuel := VC.Bound.threshold a.budget
  let request := VC.Bound.atFuel a fuel
  have initial : beginAt machine p a.fid = some c := by simp [beginAt,index,body,c]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl good
  obtain ⟨standing,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep a.budget a.input
  have stored : store.locals[k]? = some (number n ty) := by
    have bound := (List.getElem?_eq_some_iff.mp input).choose
    simp only [store,List.getElem?_append,bound,ite_true,input]
  refine ⟨depth,f,c,store,index,initial,prep,VC.every.mpr (fun oracle tape => ?_)⟩
  let m := VC.attach (VC.boot request f store) tape
  have stock : m.stock.length = fuel := List.length_range'
  have enough : code.length ≤ fuel := by unfold fuel VC.Bound.threshold; omega
  have room : c.ticks+code.length ≤ a.budget.steps := by simpa [c] using time
  change VC.accept limit (VC.Bound.visiblePost (VC.Package.promises a.args) p f)
    (drive machine (HostReserve.engine obs oracle) p f a.budget fuel c m)
  obtain ⟨out,ran,_,_,_,_,value,_⟩ :=
    run (s := m) (c := c) decl standing frame long rfl rfl rfl (machine.init code) line stored
      room enough (Nat.le_of_eq stock.symm) oracle
  rw [ran]
  change Goal.Promises p f a.args out.memory.host.calls.live.store out.value
  rw [value]
  exact source param input claims

#print axioms generated
end Makoto.S1.HostReserve.StaticBox.Keep
