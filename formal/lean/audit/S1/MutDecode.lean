import MutCore
import FlowDecode
import Schema

/-! Decode word procedures with scoped loans and explicit exits. Call sites
identify their roots before lowering and every loan is checked against
the signature of the actual procedure in the same table. -/
namespace Makoto.S1.Mutable
open Bridge

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def sourceName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun x => x.isAlphanum || x == '_'

private def validLocal (d : Schema.LocalDecl) : Bool :=
  !d.ghost && match d.origin,d.ty with
    | .Source name _,.Int .U32 => sourceName name
    | .Temp _,.Int .U32 | .Temp _,.Bool => !d.isMutable
    | _,_ => false

private def ordinary (f : Schema.Func) : Bool :=
  !f.isPublic && !f.test && !f.inlineAlways && !f.mayDiverge &&
  f.contractCases.isEmpty && f.traitContract.isNone &&
  f.intrinsic.isNone && f.effects.isEmpty &&
  !f.name.modName.isEmpty && !f.name.name.isEmpty && f.name.modName != "@builtin" &&
  f.locals.all validLocal && decide (f.locals.map sourceOrigin).Nodup &&
  f.params.zipIdx.all fun (p,i) =>
    p.localId == i && p.mode != .Ghost && match f.locals[i]? with
    | some ⟨.Source ..,.Int .U32,false,false,_⟩ => true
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

-- A comparison result may only be read as a condition. In particular
-- its slot cannot be passed to a procedure expecting a word.
private def wordSlots (f : Fn) (live : List Nat) : List Nat :=
  live.filter fun i => kind f.base i == some false

private def condition (f : Fn) (live : List Nat) : Schema.Operand → Option Arg
  | .Const (.Bool b) => some (.flag b)
  | .Copy i => if live.contains i && kind f.base i == some true then some (.reg i) else none
  | _ => none

private def binding (words : List Nat) (site dst : Nat) (flag : Bool) :
    Schema.Rvalue → Option Step
  | .Use a => do
    guard (!flag)
    return .put site dst (← operand words a)
  | .Binary op a b => do
    let o ← match op with
      | .Add => some Bin.add | .Sub => some Bin.sub | .Mul => some Bin.mul
      | .Eq => some .eq | .Ne => some .ne | .Lt => some .lt | .Le => some .le
      | .Gt => some .gt | .Ge => some .ge
      | _ => none
    guard (outputKind o == flag)
    let x ← operand words a
    let y ← operand words b
    return if flag then .cmp site dst o x y else .binary site dst o x y
  | _ => none

private def step (f : Fn) (live : List Nat) (s : Schema.Stmt) :
    Option (Step × List Nat) :=
  let words := wordSlots f live
  match s.kind with
  | .Let dst rv => do
    let flag ← kind f.base dst
    guard (!live.contains dst)
    return (← binding words s.site dst flag rv,dst :: live)
  | .Assign ⟨dst,[]⟩ src => do
    guard (words.contains dst && f.mutable dst)
    return (.put s.site dst (← operand words src),live)
  | .Call dst (.Fn j) args [] => do
    let actuals ← args.mapM (actualArg words)
    let next ← match dst with
      | none => some live
      | some i => do
        let ⟨.temp _,false⟩ ← f.base.locals[i]? | none
        guard (!live.contains i)
        pure (i :: live)
    return (.call s.site dst j actuals,next)
  | .Ghost (.Assert a hint) => match hint with
    | .Unfold _ => none
    | _ => return (.check s.site (← formula words 128 .here .prop a),live)
  | _ => none

-- Only paths that can reach a following statement contribute to its
-- definitely initialized locals. None denotes an edge that ends here.
private def joinLive : Option (List Nat) → Option (List Nat) → Option (List Nat)
  | none,b => b
  | a,none => a
  | some a,some b => some (a.filter b.contains)

-- Loop depths count both heads and bodies. Only bodies can be targets.
private def parseBlock (f : Fn) :
    Nat → List Bool → List Nat → List Schema.Stmt → Option (Cmd × Option (List Nat))
  | _,_,live,[] => some (.skip,some live)
  | 0,_,_,_ :: _ => none
  | fuel+1,loops,live,s :: ss => do
    let first : Option (Cmd × Option (List Nat)) := match s.kind with
      | .If test yes no => do
        let arg ← condition f live test
        let (a,ls) ← parseBlock f fuel loops live yes
        let (b,rs) ← parseBlock f fuel loops live no
        return (.branch s.site arg a b,joinLive ls rs)
      | .While head test invs rank body false => do
        -- Calls restore their loans. With no move or drop every live
        -- entry slot survives, and the body can run zero times.
        let words := wordSlots f live
        let qs ← invs.mapM (clause words .here)
        guard (!rank.isEmpty)
        let ms ← rank.mapM (formula words 128 .here .math)
        let (h,next) ← parseBlock f fuel (false :: loops) live head
        -- Even a terminating head must have a well-formed test and body.
        let ready := next.getD live
        let arg ← condition f ready test
        let (b,_) ← parseBlock f fuel (true :: loops) ready body
        return (.loop s.site h arg qs ms b,next)
      | .Break depth =>
        if loops[depth]? == some true then some (.brk s.site depth,none) else none
      | .Continue depth =>
        if loops[depth]? == some true then some (.cont s.site depth,none) else none
      | .Return x => do
        guard (x.isSome == f.returnsWord)
        return (.ret s.site (← x.mapM (operand (wordSlots f live))),none)
      | _ => do
        let (a,next) ← step f live s
        return (.atom a,some next)
    let (cmd,next) ← first
    if ss.isEmpty then return (cmd,next)
    let live' ← next
    let (tail,final) ← parseBlock f fuel loops live' ss
    return (.seq cmd tail,final)

private def parseBody (f : Fn) (args : List Nat) (ss : List Schema.Stmt) : Option Cmd := do
  let (body,next) ← parseBlock f (sourceSites ss).length [] args ss
  guard next.isNone
  return body

def Step.site : Step → Nat
  | .put i .. | .binary i .. | .cmp i .. | .check i .. | .call i .. => i

def Cmd.sites : Cmd → List Nat
  | .skip => []
  | .atom s => [s.site]
  | .ret i _ | .brk i _ | .cont i _ => [i]
  | .seq a b => a.sites ++ b.sites
  | .branch i _ a b | .loop i a _ _ _ b => i :: (a.sites ++ b.sites)

def Fn.sites (f : Fn) := f.body.sites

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
  let rank ← f.decreases.mapM (formula args 128 .here .math)
  let base : Proc := {
    name := fullName f
    locals := f.locals.map fun d => ⟨sourceOrigin d,match d.ty with | .Bool => true | _ => false⟩
    arity := f.params.length, body := .skip, requires := req, ensures := ens
    rank := if rank.isEmpty then none else some rank }
  let writable := f.locals.zipIdx.filterMap fun (d,i) => if d.isMutable then some i else none
  let fn : Fn := ⟨base,f.params.map Schema.Param.mode,writable,.skip,word⟩
  return {fn with body := ← parseBody fn args ss}

private def destination : Step → Option Nat
  | .put _ i _ | .binary _ i .. | .cmp _ i .. => some i
  | .call _ dst .. => dst
  | .check .. => none

-- The validator counts initializers across both arms, including arms
-- that cannot run. Only a call destination must have a unique writer.
def callSites (i : Nat) (f : Fn) : Bool :=
  let steps := f.steps
  let recursive := steps.any fun
    | .call _ _ j _ => j == i
    | _ => false
  let writes := steps.filterMap destination
  f.base.rank.isSome == recursive && steps.all fun
    | .call _ (some d) .. => writes.count d == 1
    | _ => true

def translate (p : Schema.Program) (i : Nat) (f : Schema.Func) : Option Entry :=
  if i < 5 then
    if builtin i f then some .builtin else none
  else if p.entry = some i then
    if unitEntry f then some .main else none
  else do
    let ss ← f.body
    let fn ← readProc f ss
    if callSites i fn ∧ sourceSites ss = fn.sites ∧ fn.sites = List.range fn.sites.length then
      some (.proc fn)
    else none

private def lower (p : Schema.Program) : Nat → List Schema.Func → Option Table
  | _,[] => some []
  | i,f :: fs => return (← translate p i f) :: (← lower p (i+1) fs)

private def linked (ds : Table) (i : Nat) (f : Fn) : Step → Bool
  | .call _ dst j args =>
    decide (level ds j < level ds i ∨ (j = i ∧ f.base.rank.isSome = true)) &&
    match ds[j]? with
    | some (.proc g) => dst.isSome == g.returnsWord && Owned.legal f.mutable g.params args dst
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
      callSites i q ∧ sourceSites ss = q.sites ∧ q.sites = List.range q.sites.length := by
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
    obtain ⟨rank,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨cmd,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases parsed
    exact ⟨_,_,seen,body,rfl,rfl,rfl,by simp [List.map_map,Function.comp_def],sites⟩
  · contradiction

theorem call_bound {site j : Nat} {dst : Option Nat} {args : List Owned.Actual}
    (h : interpret p = some t) (atProc : t[i]? = some (.proc q))
    (call : .call site dst j args ∈ q.steps) :
    (level t j < level t i ∨ (j = i ∧ q.base.rank.isSome = true)) ∧
    ∃ g, t[j]? = some (.proc g) ∧ dst.isSome = g.returnsWord ∧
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
  i ≠ j ∧ ∃ f site dst args, ds[i]? = some (.proc f) ∧ .call site dst j args ∈ f.steps

theorem acyclic (read : interpret p = some t) : ¬ Relation.TransGen (Calls t) i i := by
  have lower {a b : Nat} (edge : Calls t a b) : level t b < level t a := by
    obtain ⟨ne,_,_,_,_,atProc,site⟩ := edge
    exact (call_bound read atProc site).1.resolve_right (fun h => ne h.1.symm)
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
      requires := [], ensures := [] },modes,[3],.skip,false⟩

private def caller := fn [.RefMut,.Ref]
private def exclusive (i : Nat) : Owned.Actual := ⟨.RefMut,.reg i⟩
private def shared (i : Nat) : Owned.Actual := ⟨.Ref,.reg i⟩

private def edge (j : Nat) : Entry := .proc {fn [] with body := .atom (.call 0 none j [])}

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
private def named (s : String) := validLocal ⟨.Source s 0,.Int .U32,false,false,span⟩

theorem names :
    named "_x9" = true ∧ named "A_0" = true ∧ named "_" = true ∧
    named "" = false ∧ named "9x" = false ∧ named "x.y" = false ∧
    named "x$1" = false ∧ named "xé" = false := by
  decide +kernel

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
    parseBody {caller with returnsWord := true} [0,1] [⟨.Return none,0,span⟩] = none ∧
    parseBody caller [0,1] [⟨.Return none,0,span⟩,⟨.Return none,1,span⟩] = none := by
  decide +kernel

private def line (i : Nat) (kind : Schema.StmtKind) : Schema.Stmt := ⟨kind,i,span⟩
private def positive (site : Nat) :=
  line site (.Let 2 (.Binary .Gt (.Copy 0) (.Const (.Int "0" .U32))))
private def bind (site : Nat) := line site (.Let 3 (.Use (.Copy 0)))
private def ret (site i : Nat) := line site (.Return (some (.Copy i)))
private def rank (i : Nat) : Schema.Spec := ⟨.Lift (word (.Local i)),.MathInt,span⟩

-- Decode a procedure with one mutable and one shared parameter. Apply
-- exactly the same statement numbering and call checks as a full table.
private def accepts (ss : List Schema.Stmt) (decreases : List Schema.Spec := []) : Bool :=
  let p : Schema.Program := ⟨"pkg",[],[],[],[],[],[],[],none⟩
  let proc : Schema.Func := {
    name := ⟨"test","drain"⟩, isPublic := false, test := false, inlineAlways := false
    contractCases := [], params := [⟨0,.RefMut⟩,⟨1,.Ref⟩], ret := .Int .U32
    locals := [⟨.Source "x" 0,.Int .U32,false,false,span⟩,⟨.Source "y" 0,.Int .U32,false,false,span⟩,
               ⟨.Temp 0,.Bool,false,false,span⟩,⟨.Temp 1,.Int .U32,false,false,span⟩]
    requires := [], ensures := [], traitContract := none, decreases, effects := []
    body := some ss, intrinsic := none, mayDiverge := false, span }
  match translate p 5 proc with
  | some (.proc f) => closed (List.replicate 5 .builtin ++ [.proc f])
  | _ => false

private def branch (ys ns : List Schema.Stmt) := line 1 (.If (.Copy 2) ys ns)

theorem returns :
    accepts [positive 0,branch [ret 2 0] [ret 3 1]] = true ∧
    accepts [positive 0,branch [ret 2 0] [bind 3],ret 4 3] = true ∧
    accepts [positive 0,branch [bind 2] [ret 3 1],ret 4 3] = true ∧
    accepts [positive 0,branch [bind 2,ret 3 3] [],ret 4 3] = false ∧
    accepts [positive 0,branch [ret 2 0] [ret 3 1],ret 4 0] = false ∧
    accepts [positive 0,branch [ret 2 0] []] = false ∧
    accepts [positive 0,branch [line 2 (.Return none)] [ret 3 1]] = false ∧
    accepts [positive 0,branch [ret 2 2] [ret 3 1]] = false ∧
    accepts [positive 0,branch [ret 2 0] [ret 2 1]] = false ∧
    accepts [] = false ∧
    parseBody caller [0,1] [line 0 (.Return none)] = some (.ret 0 none) ∧
    parseBody caller [0,1] [ret 0 0] = none := by
  decide +kernel

theorem branches :
    accepts [positive 0,branch [bind 2] [bind 3],ret 4 3] = true ∧
    accepts [positive 0,branch [bind 2] [],ret 3 3] = false ∧
    accepts [positive 0,branch [] [bind 2],ret 3 3] = false ∧
    accepts [positive 0,branch [bind 2] [bind 2],ret 4 3] = false ∧
    accepts [positive 0,branch [bind 3] [bind 2],ret 4 3] = false ∧
    accepts [line 0 (.If (.Copy 0) [] []),ret 1 0] = false ∧
    accepts [line 0 (.If (.Copy 2) [] []),ret 1 0] = false ∧
    accepts [positive 0,ret 1 2] = false ∧
    accepts [positive 0,line 1 (.Assign ⟨0,[]⟩ (.Copy 2)),ret 2 0] = false := by
  decide +kernel

private def loopAt (measures : List Schema.Spec) (body : List Schema.Stmt) :=
  line 0 (.While [positive 1] (.Copy 2) [] measures body false)

private def loopWith (site : Nat) (head body : List Schema.Stmt) :=
  line site (.While head (.Const (.Bool true)) [] [rank 0] body false)

theorem jumps :
    accepts [loopWith 0 [] [loopWith 1 [] [line 2 (.Break 1)]],ret 3 0] = true ∧
    accepts [loopWith 0 [] [loopWith 1 [] [line 2 (.Continue 1)]],ret 3 0] = true ∧
    accepts [loopWith 0 [] [loopWith 1 [line 2 (.Continue 1)] []],ret 3 0] = true ∧
    accepts [loopWith 0 [ret 1 0] []] = true ∧
    accepts [loopWith 0 [ret 1 0] [],ret 2 0] = false ∧
    accepts [loopWith 0 [ret 1 0] [ret 2 3]] = false ∧
    accepts [loopWith 0 [line 1 (.Break 0)] []] = false ∧
    accepts [loopWith 0 [loopWith 1 [] [line 2 (.Continue 1)]] [],ret 3 0] = false ∧
    accepts [loopWith 0 [] [loopWith 1 [] [line 2 (.Break 2)]],ret 3 0] = false ∧
    accepts [loopWith 0 [] [line 1 (.Continue 0),bind 2],ret 3 0] = false ∧
    accepts [loopWith 0 [] [bind 1,line 2 (.Break 0)],ret 3 3] = false ∧
    accepts [line 0 (.Break 0)] = false ∧ accepts [line 0 (.Continue 0)] = false := by
  decide +kernel

theorem loops :
    accepts [loopAt [rank 0,rank 1] [bind 2],ret 3 0] = true ∧
    accepts [loopAt [] [],ret 2 0] = false ∧
    accepts [loopAt [rank 0,rank 3] [bind 2],ret 3 0] = false ∧
    accepts [loopAt [rank 0,rank 2] [],ret 2 0] = false ∧
    accepts [loopAt [rank 0] [bind 2],ret 3 3] = false ∧
    accepts [loopAt [rank 0] [line 2 (.Assign ⟨1,[]⟩ (.Copy 0))],ret 3 0] = false ∧
    accepts [loopAt [rank 0] [line 2 (.Break 0)],ret 3 0] = true := by
  decide +kernel

private def recur (sharedSlot : Nat) :=
  line 2 (.Call (some 3) (.Fn 5) [.Mut ⟨0,[]⟩,.Shared ⟨sharedSlot,[]⟩] [])

theorem recursion :
    accepts [positive 0,branch [recur 1,ret 3 3] [],ret 4 0] [rank 0] = true ∧
    accepts [positive 0,branch [recur 1,ret 3 3] [bind 4],ret 5 3] [rank 0] = false ∧
    accepts [positive 0,branch [recur 1] [],ret 3 0] [rank 0,rank 1] = true ∧
    accepts [ret 0 0] [rank 0] = false ∧
    accepts [positive 0,branch [recur 1] [bind 3],ret 4 3] [rank 0] = false ∧
    accepts [positive 0,branch [recur 1] [],ret 3 0] = false ∧
    accepts [positive 0,branch [recur 1] [],ret 3 0] [rank 0,rank 3] = false ∧
    accepts [positive 0,branch [recur 0] [],ret 3 0] [rank 0] = false ∧
    accepts [positive 0,branch [recur 2] [],ret 3 0] [rank 0] = false ∧
    accepts [loopAt [rank 0] [recur 1],ret 3 0] [rank 0] = true ∧
    accepts [loopAt [rank 0] [recur 0],ret 3 0] [rank 0] = false := by
  decide +kernel

end Controls

end Makoto.S1.Mutable
