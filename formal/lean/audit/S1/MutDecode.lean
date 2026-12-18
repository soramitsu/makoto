import MutCore
import FlowDecode
import Schema

/-! Decode straight-line word procedures with scoped loans. Call sites
identify their roots before lowering and every loan is checked against
the signature of the actual procedure in the same table. -/
namespace Makoto.S1.Mutable
open Bridge

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def validLocal (d : Schema.LocalDecl) : Bool :=
  !d.ghost && (match d.ty with | .Int .U32 => true | _ => false) &&
    match d.origin with
    | .Source name _ => !name.isEmpty
    | .Temp _ => !d.isMutable

private def ordinary (f : Schema.Func) : Bool :=
  !f.isPublic && !f.test && !f.inlineAlways && !f.mayDiverge &&
  f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty &&
  f.intrinsic.isNone && f.effects.isEmpty &&
  !f.name.modName.isEmpty && !f.name.name.isEmpty && f.name.modName != "@builtin" &&
  f.locals.all validLocal && decide (f.locals.map sourceOrigin).Nodup &&
  f.params.zipIdx.all fun (p,i) =>
    p.localId == i && p.mode != .Ghost && match f.locals[i]? with
    | some ⟨.Source ..,_,false,false,_⟩ => true
    | _ => false

private def comparison : Schema.SpecBinOp → Option Bin
  | .Eq => some .eq | .Ne => some .ne | .Lt => some .lt
  | .Le => some .le | .Gt => some .gt | .Ge => some .ge
  | _ => none

private inductive SortOf where
  | word | math | prop

-- Only the postcondition can select an entry snapshot. Its old and
-- current locals occupy adjacent coordinates of Mutable.pair. Entering
-- old also disables result and any further switch of snapshot.
private inductive FormulaScope where
  | here
  | post (hasResult : Bool)
  | old

private def formula (live : List Nat) : Nat → FormulaScope → SortOf → Schema.Spec → Option Formula
  | 0,_,_,_ => none
  | _+1,scope,.word,⟨.Local i,.Int .U32,_⟩ => do
    guard (live.contains i)
    return .reg (match scope with | .here => i | .post _ => 2*i | .old => 2*i+1)
  | _+1,.post true,.word,⟨.Result,.Int .U32,_⟩ => some .result
  | k+1,.post _,.word,⟨.Old x,.Int .U32,_⟩ => formula live k .old .word x
  | k+1,.post _,.math,⟨.Old x,.MathInt,_⟩ => formula live k .old .math x
  | _+1,_,.word,⟨.Int s,.Int .U32,_⟩ => Formula.num <$> Owned.decimal true s
  | _+1,_,.math,⟨.Int s,.MathInt,_⟩ => Formula.num <$> Owned.decimal false s
  | k+1,scope,.math,⟨.Lift x,.MathInt,_⟩ => formula live k scope .word x
  | k+1,scope,.math,⟨.Binary op a b,.MathInt,_⟩ => do
    let o ← match op with
      | .Add => some Bin.add | .Sub => some Bin.sub | .Mul => some Bin.mul
      | _ => none
    return .binary o (← formula live k scope .math a) (← formula live k scope .math b)
  | k+1,scope,.prop,⟨.Binary .And a b,.Bool,_⟩ =>
    return .both (← formula live k scope .prop a) (← formula live k scope .prop b)
  | k+1,scope,.prop,⟨.Binary op a b,.Bool,_⟩ => do
    let o ← comparison op
    let sort := match op,a.ty with
      | .Eq,.Int .U32 | .Ne,.Int .U32 => SortOf.word
      | _,_ => .math
    return .binary o (← formula live k scope sort a) (← formula live k scope sort b)
  | _+1,_,_,_ => none

private def clause (live : List Nat) (scope : FormulaScope) (a : Schema.Clause) :
    Option Formula := do
  guard (a.origin == .Inline || a.origin == .SpecFile)
  formula live 128 scope .prop a.prop

private def actualArg (live : List Nat) (a : Schema.Arg) : Option Owned.Actual := do
  let b ← Owned.decode a
  match b.value with
  | .reg i => guard (live.contains i)
  | .num _ => pure ()
  | .flag _ => none
  return b

private def operand (live : List Nat) (x : Schema.Operand) : Option Arg :=
  (actualArg live (.Value x)).map Owned.Actual.value

private def binding (live : List Nat) (site dst : Nat) : Schema.Rvalue → Option Step
  | .Use a => return .put site dst (← operand live a)
  | .Binary op a b => do
    let o ← match op with
      | .Add => some Bin.add | .Sub => some Bin.sub | .Mul => some Bin.mul
      | _ => none
    return .binary site dst o (← operand live a) (← operand live b)
  | _ => none

private def step (f : Fn) (live : List Nat) (s : Schema.Stmt) :
    Option (Step × List Nat) :=
  match s.kind with
  | .Let dst rv => do
    guard (dst < f.base.locals.length && !live.contains dst)
    return (← binding live s.site dst rv,dst :: live)
  | .Assign ⟨dst,[]⟩ src => do
    guard (live.contains dst && f.mutable dst)
    return (.put s.site dst (← operand live src),live)
  | .Call dst (.Fn j) args [] => do
    let actuals ← args.mapM (actualArg live)
    let next ← match dst with
      | none => some live
      | some i => do
        let ⟨.temp _,false⟩ ← f.base.locals[i]? | none
        guard (!live.contains i)
        pure (i :: live)
    return (.call s.site dst j actuals,next)
  | .Ghost (.Assert a hint) => match hint with
    | .Unfold _ => none
    | _ => return (.check s.site (← formula live 128 .here .prop a),live)
  | _ => none

private def parseBody (f : Fn) (word : Bool) :
    List Nat → List Schema.Stmt → Option (List Step × Nat × Option Arg)
  | _,[] => none
  | live,[⟨.Return x,site,_⟩] => do
    guard (x.isSome == word)
    return ([],site,← x.mapM (operand live))
  | live,s :: ss => do
    let (a,next) ← step f live s
    let (as,ret) ← parseBody f word next ss
    return (a :: as,ret)

def Step.site : Step → Nat
  | .put i .. | .binary i .. | .check i .. | .call i .. => i

def Fn.sites (f : Fn) := f.steps.map Step.site ++ [f.site]

private def returnWord : Schema.Ty → Option Bool
  | .Int .U32 => some true
  | .Unit => some false
  | _ => none

private def readProc (f : Schema.Func) (ss : List Schema.Stmt) : Option Fn := do
  guard (ordinary f)
  let word ← returnWord f.ret
  let args := List.range f.params.length
  let req ← f.requires.mapM (clause args .here)
  let ens ← f.ensures.mapM (clause args (.post word))
  let base : Proc := {
    name := fullName f, locals := f.locals.map fun d => ⟨sourceOrigin d,false⟩
    arity := f.params.length, body := .skip, requires := req, ensures := ens }
  let writable := f.locals.zipIdx.filterMap fun (d,i) => if d.isMutable then some i else none
  let fn : Fn := ⟨base,f.params.map Schema.Param.mode,writable,[],0,none⟩
  let (steps,site,result) ← parseBody fn word args ss
  return {fn with steps,site,result}

def translate (p : Schema.Program) (i : Nat) (f : Schema.Func) : Option Entry :=
  if i < 5 then
    if builtin i f then some .builtin else none
  else if p.entry = some i then
    if unitEntry f then some .main else none
  else do
    let ss ← f.body
    let fn ← readProc f ss
    if ss.map Schema.Stmt.site = fn.sites ∧ fn.sites = List.range fn.sites.length then
      some (.proc fn)
    else none

private def lower (p : Schema.Program) : Nat → List Schema.Func → Option Table
  | _,[] => some []
  | i,f :: fs => return (← translate p i f) :: (← lower p (i+1) fs)

private def linked (ds : Table) (i : Nat) (f : Fn) : Step → Bool
  | .call _ dst j args =>
    level ds j < level ds i && match ds[j]? with
    | some (.proc g) => dst.isSome == g.result.isSome && Owned.legal f.mutable g.params args dst
    | _ => false
  | _ => true

private def closed (ds : Table) : Bool := ds.zipIdx.all fun
  | (.proc f,i) => f.steps.all (linked ds i f)
  | _ => true

private def header (p : Schema.Program) : Bool :=
  p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
  p.examples.isEmpty && decide (p.fns.map fullName).Nodup &&
  p.entry.any (fun i => 5 ≤ i && i < p.fns.length)

def interpret (p : Schema.Program) : Option Table :=
  if header p then do
    let ds ← lower p 0 p.fns
    if closed ds then some ds else none
  else none

def decode (j : NativeProof.CoreJson.J) : Option Table :=
  (Schema.decode j).bind interpret

variable {p : Schema.Program} {t : Table} {i : Nat} {q : Fn}

private theorem lower_at {fs : List Schema.Func} {k : Nat}
    (h : lower p k fs = some t) :
    t.length = fs.length ∧
    ∀ j f, fs[j]? = some f → ∃ item, t[j]? = some item ∧ translate p (k+j) f = some item := by
  induction fs generalizing k t with
  | nil =>
    cases h
    exact ⟨rfl,by simp⟩
  | cons a fs ih =>
    rw [lower] at h
    obtain ⟨head,seen,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,rest,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨count,all⟩ := ih rest
    refine ⟨by simp [count],?_⟩
    intro j f atFn
    cases j with
    | zero =>
      cases atFn
      exact ⟨_,rfl,seen⟩
    | succ j =>
      rw [show k + (j+1) = k + 1 + j by omega]
      exact all j f atFn

private theorem checked (h : interpret p = some t) :
    header p = true ∧ lower p 0 p.fns = some t ∧ closed t = true := by
  unfold interpret at h
  split at h
  · rename_i hdr
    obtain ⟨table,ok,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i valid
      cases h
      exact ⟨hdr,ok,valid⟩
    · contradiction
  · contradiction

theorem coverage (h : interpret p = some t) :
    t.length = p.fns.length ∧ (p.fns.map fullName).Nodup ∧
    ∀ j f, p.fns[j]? = some f → ∃ item, t[j]? = some item ∧ translate p j f = some item := by
  obtain ⟨hdr,ok,_⟩ := checked h
  obtain ⟨count,all⟩ := lower_at ok
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at hdr
  exact ⟨count,hdr.1.2,by simpa using all⟩

theorem item_at (h : interpret p = some t) {item : Entry} (atEntry : t[i]? = some item) :
    ∃ f, p.fns[i]? = some f ∧ translate p i f = some item := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atEntry
  rw [(coverage h).1] at bound
  have seen := List.getElem?_eq_getElem bound
  obtain ⟨_,eq,parsed⟩ := (coverage h).2.2 i _ seen
  cases Option.some.inj (eq.symm.trans atEntry)
  exact ⟨_,seen,parsed⟩

theorem entry (h : interpret p = some t) :
    ∃ i f, p.entry = some i ∧ 5 ≤ i ∧ p.fns[i]? = some f ∧
      unitEntry f = true ∧ t[i]? = some .main := by
  have hdr := (checked h).1
  simp only [header,Bool.and_eq_true] at hdr
  obtain ⟨i,atEntry,valid⟩ := (Option.any_eq_true _ _).mp hdr.2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  have source := List.getElem?_eq_getElem valid.2
  obtain ⟨item,target,parsed⟩ := (coverage h).2.2 i _ source
  rw [translate,if_neg (Nat.not_lt.mpr valid.1),if_pos atEntry] at parsed
  split at parsed
  · rename_i ok
    cases parsed
    exact ⟨i,_,atEntry,valid.1,source,ok,target⟩
  · contradiction

theorem externals (h : interpret p = some t) (small : i < 5) :
    ∃ f, p.fns[i]? = some f ∧ builtin i f = true ∧ t[i]? = some .builtin := by
  obtain ⟨e,_,_,after,source,_⟩ := entry h
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp source
  have seen := List.getElem?_eq_getElem (show i < p.fns.length by omega)
  obtain ⟨_,target,parsed⟩ := (coverage h).2.2 i _ seen
  rw [translate,if_pos small] at parsed
  split at parsed
  · rename_i ok
    cases parsed
    exact ⟨_,seen,ok,target⟩
  · contradiction

theorem procedure (h : interpret p = some t) (atProc : t[i]? = some (.proc q)) :
    ∃ f ss, p.fns[i]? = some f ∧ f.body = some ss ∧
      q.base.name = fullName f ∧ q.base.arity = f.params.length ∧
      q.params = f.params.map Schema.Param.mode ∧
      q.base.locals.map Slot.origin = f.locals.map sourceOrigin ∧
      ss.map Schema.Stmt.site = q.sites ∧ q.sites = List.range q.sites.length := by
  obtain ⟨f,seen,h⟩ := item_at h atProc
  unfold translate at h
  split at h
  · split at h <;> cases h
  split at h
  · split at h <;> cases h
  obtain ⟨ss,body,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fn,parsed,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i sites
    cases h
    unfold readProc at parsed
    obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨word,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨req,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨ens,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨⟨steps,site,result⟩,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases parsed
    exact ⟨_,_,seen,body,rfl,rfl,rfl,by simp [List.map_map,Function.comp_def],sites⟩
  · contradiction

theorem call_bound {site j : Nat} {dst : Option Nat} {args : List Owned.Actual}
    (h : interpret p = some t) (atProc : t[i]? = some (.proc q))
    (call : .call site dst j args ∈ q.steps) :
    level t j < level t i ∧ ∃ g, t[j]? = some (.proc g) ∧ dst.isSome = g.result.isSome ∧
      Owned.legal q.mutable g.params args dst = true := by
  have row : (Entry.proc q,i) ∈ t.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atProc
  have all := List.all_eq_true.mp (checked h).2.2 _ row
  change q.steps.all (linked t i q) = true at all
  have valid := List.all_eq_true.mp all _ call
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨lt,ok⟩ := valid
  refine ⟨lt,?_⟩
  split at ok
  · rename_i f eq
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨f,eq,ok⟩
  · contradiction

def Calls (ds : Table) (i j : Nat) :=
  ∃ f site dst args, ds[i]? = some (.proc f) ∧ .call site dst j args ∈ f.steps

theorem acyclic (read : interpret p = some t) : ¬ Relation.TransGen (Calls t) i i := by
  have lower {a b : Nat} (edge : Calls t a b) : level t b < level t a := by
    obtain ⟨_,_,_,_,atProc,site⟩ := edge
    exact (call_bound read atProc site).1
  have chain {a b : Nat} (path : Relation.TransGen (Calls t) a b) : level t b < level t a := by
    induction path with
    | single e => exact lower e
    | tail _ e ih => exact Nat.lt_trans (lower e) ih
  exact fun path => Nat.lt_irrefl _ (chain path)

theorem projected {raw : Windows.CoreBytes.Bytes}
    (h : Windows.CoreBytes.Projected raw decode t) :
    ∃ program, Windows.CoreBytes.Projected raw Schema.decode program ∧
      interpret program = some t ∧ program.fns.length = t.length := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨program,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨program,⟨depth,j,bytes,seen⟩,done,(coverage done).1.symm⟩

namespace Controls

private def fn (modes : List Schema.ParamMode) : Fn :=
  ⟨{ name := "test::copy", locals := [⟨.source "dst" 0,false⟩,⟨.source "src" 0,false⟩,
      ⟨.temp 0,false⟩,⟨.source "tmp" 0,false⟩], arity := modes.length, body := .skip,
      requires := [], ensures := [] },modes,[3],[],0,none⟩

private def caller := fn [.RefMut,.Ref]
private def exclusive (i : Nat) : Owned.Actual := ⟨.RefMut,.reg i⟩
private def shared (i : Nat) : Owned.Actual := ⟨.Ref,.reg i⟩

private def edge (j : Nat) : Entry := .proc {fn [] with steps := [.call 0 none j []]}

theorem forward :
    closed [edge 1,edge 2,.proc (fn [])] = true ∧
    closed [edge 1,edge 0] = false ∧ closed [edge 0] = false ∧ closed [edge 1] = false := by
  decide +kernel

private def loan (m : Schema.ParamMode) (x y : Owned.Actual) (callerIndex : Nat := 1) : Bool :=
  linked [.proc (fn [.RefMut,m])] callerIndex caller (.call 0 none 0 [x,y])

theorem loans :
    loan .Ref (exclusive 0) (shared 1) = true ∧
    loan .Ref (exclusive 0) (shared 0) = false ∧
    loan .RefMut (exclusive 0) (exclusive 0) = false ∧
    loan .Value (exclusive 0) ⟨.Value,.reg 0⟩ = false ∧
    loan .Ref (exclusive 1) (shared 0) = false ∧
    loan .Ref (exclusive 0) (exclusive 3) = false ∧
    loan .Ref (exclusive 0) (shared 1) 0 = false ∧
    Owned.legal caller.mutable [.Ref,.Ref] [shared 1,shared 1] none = true ∧
    Owned.legal caller.mutable [.RefMut] [exclusive 0] (some 0) = false ∧
    (Owned.prepare [exclusive 0] (initial [])).isSome = false ∧
    (Owned.prepare [exclusive 0,shared 0] (initial [7])).isSome = false ∧
    (Owned.finish [exclusive 0] none (initial [7]) (initial [8]) 0).isSome = false ∧
    (Owned.finish [exclusive 0] none (initial []) (initial []) 0).isSome = false ∧
    Owned.decode (.Mut ⟨1,[.Deref]⟩) = none ∧
    Owned.decode (.Value (.Move 0)) = none ∧
    Owned.decode (.Value (.Const (.Int "01" .U32))) = none ∧
    Owned.decode (.Value (.Const (.Int "4294967296" .U32))) = none := by
  decide +kernel

private def span : Schema.Span := ⟨0,0,1⟩
private def word (kind : Schema.SpecKind) : Schema.Spec := ⟨kind,.Int .U32,span⟩
private def old (kind : Schema.SpecKind) := word (.Old (word kind))

theorem snapshots :
    formula [0,1] 8 .here .word (word (.Local 1)) = some (.reg 1) ∧
    formula [0,1] 8 (.post false) .word (word (.Local 1)) = some (.reg 2) ∧
    formula [0,1] 8 (.post false) .word (old (.Local 1)) = some (.reg 3) ∧
    formula [0,1] 8 (.post true) .word (word .Result) = some .result ∧
    formula [0,1] 8 (.post false) .word (word .Result) = none ∧
    formula [0,1] 8 .here .word (old (.Local 0)) = none ∧
    formula [0,1] 8 (.post true) .word (old (.Local 2)) = none ∧
    formula [0,1] 8 (.post true) .word (old .Result) = none ∧
    formula [0,1] 8 (.post true) .word (old (.Old (word (.Local 0)))) = none := by
  decide +kernel

private def runStep (k : Schema.StmtKind) :=
  (step caller [0,1] ⟨k,0,span⟩).isSome

theorem stores :
    runStep (.Assign ⟨0,[]⟩ (.Copy 1)) = true ∧
    runStep (.Assign ⟨1,[]⟩ (.Copy 0)) = false ∧
    runStep (.Assign ⟨0,[]⟩ (.Copy 2)) = false ∧
    runStep (.Let 0 (.Use (.Copy 1))) = false ∧
    runStep (.Let 2 (.Binary .AddWrap (.Copy 0) (.Copy 1))) = false ∧
    runStep (.Call (some 2) (.Fn 5) [.Mut ⟨0,[]⟩] []) = true ∧
    runStep (.Call (some 2) (.Fn 5) [.Mut ⟨3,[]⟩] []) = false ∧
    runStep (.Call (some 0) (.Fn 5) [.Mut ⟨0,[]⟩] []) = false ∧
    parseBody caller true [0,1] [⟨.Return none,0,span⟩] = none ∧
    parseBody caller false [0,1] [⟨.Return none,0,span⟩,⟨.Return none,1,span⟩] = none := by
  decide +kernel

end Controls

end Makoto.S1.Mutable
