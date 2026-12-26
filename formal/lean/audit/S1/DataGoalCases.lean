import DataGoalInstance

/-! The functions on aggregates of the package in `DataGoalInstance.lean`. All
    obligations of `fill` and `area` are valid, so every run returns the array
    or option that the contract asks for. The bounds claim of `pick` is false,
    and a run at index 4 is that fault. -/
namespace Makoto.S1.Raw.Full.Goal.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

theorem fillWalk : (walk program fill).isSome = true := by cbv
theorem areaWalk : (walk program area).isSome = true := by cbv

theorem forMath {p : Program} {P : Image → Prop} : (∀ d, Fit p false .MathInt d → P d) ↔ ∀ n : Int, P (.int n) :=
  ⟨fun h n => h _ .math,fun h d fit => by cases fit; exact h _⟩

theorem fitMath {p : Program} {d : Image} : Fit p false .MathInt d ↔ ∃ n, d = .int n := by
  constructor
  · rintro (_|_); exact ⟨_,rfl⟩
  · rintro ⟨n,rfl⟩; exact .math

theorem fitArray {p : Program} {t : Ty} {n : Nat} {d : Image} (fit : Fit p false (.Array t n) d) : ∃ xs, d = .node .list xs := by
  cases fit; exact ⟨_,rfl⟩

theorem listIs {xs ys : List Image} : Image.node .list xs = Image.node .list ys ↔ xs = ys := by simp
theorem partsOf {l : Label} {xs : List Image} : (Image.node l xs).children = xs := rfl

theorem nthReplace {d v : Image} {xs : List Image} {i k : Int} (low : 0 ≤ i) (high : i < xs.length) (pos : 0 ≤ k) :
    nth d (replace xs i v) k = if k = i then v else nth d xs k := by
  simp only [nth,replace,low,pos,if_true,List.getElem?_set]
  split <;> split <;> first | omega | rfl | (split <;> first | omega | rfl)

theorem lengthReplace {v : Image} {xs : List Image} {i : Int} : (replace xs i v).length = xs.length := by
  unfold replace; split <;> simp

theorem ofFour : Int.ofNat 4 = 4 := rfl

macro "lists" : tactic => `(tactic|
  (intro ρ fit hyps
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,fitInt,fitBool,fitMath,Var.name] at fit
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.holdsAnd,Term.holdsLe,Term.holdsEq,
     Term.holdsLt,Term.holdsNot,Term.holdsImp,Term.holdsAll,Term.valVar,Term.valInt,Term.valBin,Term.valTest,Term.valLen,
     Term.valGet,Term.valSet,Term.valFill,forMath,numeric,truth.1,truth.2,Image.numInt,Valuation.with,reduceCtorEq,
     if_true,if_false,intIs,ofFour] at hyps ⊢
   repeat (first
     | (obtain ⟨_,eq⟩ := fit; simp only [eq,Image.numInt,intIs,boolIs,judgedIs,listIs,partsOf] at hyps ⊢; clear eq)
     | (obtain ⟨⟨_,eq⟩,fit⟩ := fit; simp only [eq,Image.numInt,intIs,boolIs,judgedIs,listIs,partsOf] at hyps ⊢; clear eq)
     | (obtain ⟨list,fit⟩ := fit; obtain ⟨_,eq⟩ := fitArray list
        simp only [eq,Image.numInt,intIs,boolIs,judgedIs,listIs,partsOf] at hyps ⊢; clear eq list)
     | (obtain ⟨_,fit⟩ := fit))))

theorem fillValid : ∀ gs, walk program fill = some gs → ∀ g ∈ gs, g.Valid program := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals try subst inside
  all_goals lists
  all_goals try omega
  all_goals try grind [nthReplace,lengthReplace]

theorem areaValid : ∀ gs, walk program area = some gs → ∀ g ∈ gs, g.Valid program := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals try subst inside
  all_goals
    intro ρ fit hyps
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.holdsImp,Term.holdsNot,Term.holdsEq,
      Term.holdsAll,Var.name] at hyps ⊢
    obtain ⟨-,-,took,-,made,-,kept,-,skipped,-,left,-,joined,other⟩ := hyps
    simp only [Term.valVar,Term.valInt,Term.valTag,Term.valPayload,Term.valNode,Term.valCons,Term.valNil,partsOf,intIs,
      Valuation.with,reduceCtorEq,if_true,if_false] at *
    clear fit
    generalize ρ (.free 1 _) = w at *
    generalize ρ (.free 2 _) = a at *
    generalize ρ (.free 3 _) = b at *
    generalize ρ (.free 4 _) = c at *
    generalize ρ (.free 5 _) = d at *
    generalize ρ (.free 6 _) = e at *
  · intro k _ _ same
    simp_all [Image.tag,chosen]
  · intro no
    have no := fun same => no (congrArg Image.int same)
    exact (other no).trans ((left no).trans (skipped no))

/-! What the runs return. -/

theorem arrayHas {p : Program} {t : Ty} {n : Nat} {v : Value} (good : Static.Has p false (.Array t n) v) :
    ∃ xs, v = .node .array xs ∧ xs.length = n ∧ ∀ x ∈ xs, Static.Has p false t x := by
  cases good with
  | gap ok => contradiction
  | array all => exact ⟨_,rfl,rfl,all⟩

theorem arrayImage {xs : List Value} : image (.node .array xs) = .node .list (xs.map image) := Goal.shape rfl

theorem optionHas {p : Program} {t : Ty} {v : Value} (good : Static.Has p false (.Option t) v) :
    v = .node .none [] ∨ ∃ x, v = .node .some [x] ∧ Static.Has p false t x := by
  cases good with
  | gap ok => contradiction
  | none => exact .inl rfl
  | some inner => exact .inr ⟨_,rfl,inner⟩

theorem numberHas {p : Program} {t : IntTy} {v : Value} {k : Int} (good : Static.Has p false (.Int t) v)
    (eq : image v = .int k) : v = number k t := by
  cases good with
  | gap ok => contradiction
  | number => rw [Goal.shape rfl] at eq; simp at eq; subst eq; rfl

theorem notInt : isBool program int = false := by cbv
theorem notFigure : isBool program figure = false := by cbv
theorem notMaybe : isBool program maybe = false := by cbv

def within (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647

theorem numberAdmits {f : Func} {n : Int} (h : within n) (one : f.params = [⟨0,.Value⟩]) (ty : f.locals[0]?.map (·.ty) = some int) :
    Static.Admissible program f [number n .I32] := by
  refine ⟨by simp [one],?_,?_,?_⟩
  · intro i v d here decl
    match i,here,decl with
    | 0,here,decl =>
      cases here
      simp only [decl,Option.map_some,Option.some.injEq] at ty
      rw [ty]
      unfold within at h
      simp [fits,number,int,Data.inRange,Data.bits,Data.signed]; omega
    | i+1,here,_ => simp at here
  · simp [Value.live,Value.every,filled,number]
  · simp [Value.owners,Kind.owns,number]

/-- For every number there is a number of steps from which each run returns
    an array that contains it four times. -/
theorem fills {bytes : List UInt8} (read : decode bytes = some program) (n : Int) (h : within n) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 7 fillCode,[],0⟩ : Config Window) < fuel →
        ∃ out, entry bytes 7 [number n .I32] b fuel = .success out ∧ out.value = .node .array (List.replicate 4 (number n .I32)) := by
  obtain ⟨gs,made⟩ := Option.isSome_iff_exists.mp fillWalk
  obtain ⟨steps,all⟩ := total read accepted (fid := 7) rfl rfl (by rw [goals,made]; rfl)
    (fun g inside => fillValid gs made g ((List.mergeSort_perm _ _).mem_iff.mp inside)) rfl
    (numberAdmits h rfl rfl) ⟨.flat (by rfl),by intro c inside; cases inside⟩
  refine ⟨steps,fun b depth enough fuel more => ?_⟩
  obtain ⟨out,done,post,f,c,s,begins,_,_,_,_,live,good,_⟩ := all b depth enough fuel more
  refine ⟨out,done,?_⟩
  have index := begins.2.1
  cases (show some fill = some f from index)
  obtain ⟨xs,eq,len,parts⟩ := arrayHas (Static.fitsHas good)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  simp only [filled',plain,mean,meanBinary,spread,inputs,View.bind,judgedYes,math,notInt,parse0,parse4,eq,arrayImage,partsOf,
    if_true,Option.getD_some,Bool.false_eq_true,if_false,Image.numInt,List.getElem?_cons_zero,Option.map_some] at post
  rw [eq,List.eq_replicate_iff.mpr ⟨len,fun x inside => ?_⟩]
  obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp inside
  refine numberHas (parts _ inside) ?_
  have := post i (by omega) (by omega)
  simpa [nth,low,image,label,number] using this
/-- The variant `Line` with a number. -/
def line (n : Int) : Value := .node (.variant 3 1) [number n .I32]

theorem lineAdmits {n : Int} (h : within n) : Static.Admissible program area [line n] := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here,decl with
    | 0,here,decl =>
      cases here; cases decl
      unfold within at h
      simp [fits,line,figure,program,types,number,int,Data.inRange,Data.bits,Data.signed]; omega
    | i+1,here,_ => simp at here
  · simp [line,Value.live,Value.every,filled,number]
  · simp [line,Value.owners,Kind.owns,number]

/-- For every number there is a number of steps from which each run on `Line`
    with this number returns `Some` of it. -/
theorem takes {bytes : List UInt8} (read : decode bytes = some program) (n : Int) (h : within n) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 8 areaCode,[],0⟩ : Config Window) < fuel →
        ∃ out, entry bytes 8 [line n] b fuel = .success out ∧ out.value = .node .some [number n .I32] := by
  obtain ⟨gs,made⟩ := Option.isSome_iff_exists.mp areaWalk
  obtain ⟨steps,all⟩ := total read accepted (fid := 8) rfl rfl (by rw [goals,made]; rfl)
    (fun g inside => areaValid gs made g ((List.mergeSort_perm _ _).mem_iff.mp inside)) rfl
    (lineAdmits h) ⟨.flat (by rfl),by intro c inside; cases inside⟩
  refine ⟨steps,fun b depth enough fuel more => ?_⟩
  obtain ⟨out,done,post,f,c,s,begins,_,_,_,_,live,good,_⟩ := all b depth enough fuel more
  refine ⟨out,done,?_⟩
  have index := begins.2.1
  cases (show some area = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  simp only [plain,mean,means,meanBinary,spread,inputs,View.bind,judgedYes] at post
  have post := post (.int n) (.int fun _ => by simp [Data.inRange,Data.bits,Data.signed]; unfold within at h; omega)
  simp only [notFigure,notMaybe,Bool.false_eq_true,if_true,if_false] at post
  have post := post (by simp [line,image,label,number])
  rcases optionHas (Static.fitsHas good) with eq | ⟨x,eq,good⟩
  · rw [eq,Goal.shape rfl] at post; cases post
  · rw [eq,Goal.shape rfl] at post
    simp only [List.map_cons,List.map_nil,Image.node.injEq,true_and,List.cons.injEq,and_true] at post
    rw [eq,numberHas good post]

/-! An index that nobody checked. -/

def ones : Value := .node .array (List.replicate 4 (number 1 .I32))

/-- The bounds claim is false. -/
theorem pickFalse : ∃ gs, goals program pick = some gs ∧ ∃ g ∈ gs, g.cls = .bounds ∧ ¬g.Valid program := by
  have made : ∃ gs, walk program pick = some gs := Option.isSome_iff_exists.mp (by cbv)
  obtain ⟨gs,made⟩ := made
  refine ⟨_,by rw [goals,made]; rfl,?_⟩
  cbv at made
  cases made
  refine ⟨_,(List.mergeSort_perm _ _).mem_iff.mpr (.head _),rfl,fun all => ?_⟩
  let ρ : Valuation := fun
    | .free 0 _ => .node .list (List.replicate 4 (.int 1))
    | _ => .int 4
  have := all ρ ?_ ?_
  · simp [Term.holds,Term.sem,ρ,compared] at this
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Var.name]
    refine ⟨.list (by simp) fun x inside => ?_,.int (by simp)⟩
    rw [List.eq_of_mem_replicate inside]; exact .int (by simp)
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.holdsAnd,Term.holdsLe,Term.holdsEq,
      Term.holdsLt,Term.holdsImp,Term.holdsAll,Term.valVar,Term.valInt,Term.valLen,Term.valGet,forMath,Valuation.with,
      reduceCtorEq,if_true,if_false,ρ,Image.numInt,partsOf,intIs,ofFour]
    refine ⟨⟨rfl,fun n low high => ?_⟩,by decide⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide⟩

/-- A run at index 4 is that fault. -/
theorem pickFaults : enter program 9 [ones,number 4 .Usize] ⟨9,1⟩ 40 = .rejected .bounds 0 1 := by cbv

theorem pickUnsafe : ¬Clean (Promises program pick [ones,number 4 .Usize]) (enter program 9 [ones,number 4 .Usize] ⟨9,1⟩ 40) := by
  rw [pickFaults]; simp [Clean]

#print axioms fillValid
#print axioms areaValid
#print axioms fills
#print axioms takes
#print axioms pickFalse
#print axioms pickFaults
end Makoto.S1.Raw.Full.Goal.Example
