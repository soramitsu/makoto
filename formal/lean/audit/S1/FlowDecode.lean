import FlowCore
import Schema

/-! Checked lowering of the private scalar fragment. Function, argument
    and statement order are those of the decoded tables. Source spans
    remain attached to the full Schema program through Schema.roundtrip. -/
namespace Makoto.S1.Bridge

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def fullName (f : Schema.Func) := f.name.modName ++ "::" ++ f.name.name

private def literal (bounded : Bool) (s : String) : Option Nat := do
  let digits := s.toList
  guard (s == "0" || (!digits.isEmpty && digits.head? != some '0' && digits.all Char.isDigit))
  let n := digits.foldl (fun x c => 10 * x + (c.toNat - 48)) 0
  guard (!bounded || n < 2^32)
  return n

def sourceOrigin (d : Schema.LocalDecl) : Origin :=
  match d.origin with
  | .Source s n => .source s n
  | .Temp n => .temp n

private def slot (d : Schema.LocalDecl) : Option Slot := do
  let origin := sourceOrigin d
  guard (!d.ghost && match origin with
    | .source name _ => !name.isEmpty
    | .temp _ => !d.isMutable)
  match d.ty with
  | .Bool => some ⟨origin,true⟩
  | .Int .U32 => some ⟨origin,false⟩
  | _ => none

private def params (f : Schema.Func) (locals : List Slot) : Bool :=
  f.params.zipIdx.all fun (p,i) =>
    p.localId == i && p.mode == .Value &&
    match locals[i]?, f.locals[i]? with
    | some ⟨.source ..,false⟩,some d => !d.isMutable
    | _,_ => false

private structure Context where
  program : Schema.Program
  index : Nat
  fn : Schema.Func
  locals : List Slot

private def Context.has (c : Context) (i : Nat) (flag : Bool) : Bool :=
  (c.locals[i]?.map Slot.isBool) == some flag

private def argument (c : Context) (live : List Nat) (flag : Bool) :
    Schema.Operand → Option Arg
  | .Copy i => if c.has i flag && live.contains i then some (.reg i) else none
  | .Const (.Int n .U32) => if flag then none else Arg.num <$> literal true n
  | .Const (.Bool b) => if flag then some (.flag b) else none
  | _ => none

private def valueArg (c : Context) (live : List Nat) : Schema.Arg → Option Arg
  | .Value x => argument c live false x
  | _ => none

private def binary : Schema.BinOp → Option Bin
  | .Add => some .add | .Sub => some .sub | .Mul => some .mul
  | .Eq => some .eq | .Ne => some .ne | .Lt => some .lt | .Le => some .le
  | .Gt => some .gt | .Ge => some .ge
  | _ => none

private def specOp : Schema.SpecBinOp → Option Bin
  | .Add => some .add | .Sub => some .sub | .Mul => some .mul
  | .Eq => some .eq | .Ne => some .ne | .Lt => some .lt | .Le => some .le
  | .Gt => some .gt | .Ge => some .ge
  | _ => none

private def comparison : Bin → Bool
  | .add | .sub | .mul => false
  | _ => true

private inductive SortOf where
  | word | math | prop
  deriving DecidableEq

-- Only the operands of a checked mathematical lift lose their machine
-- type. A result is legal solely in a procedure postcondition.
private def formula (c : Context) (live : List Nat) (post : Bool) :
    Nat → SortOf → Schema.Spec → Option Formula
  | 0,_,_ => none
  | _+1,.word,⟨.Local i,.Int .U32,_⟩ =>
    if live.contains i && c.has i false then some (.reg i) else none
  | _+1,.word,⟨.Result,.Int .U32,_⟩ => if post then some .result else none
  | _+1,.word,⟨.Int s,.Int .U32,_⟩ => Formula.num <$> literal true s
  | _+1,.math,⟨.Int s,.MathInt,_⟩ => Formula.num <$> literal false s
  | k+1,.math,⟨.Lift x,.MathInt,_⟩ => formula c live post k .word x
  | k+1,.math,⟨.Binary op a b,.MathInt,_⟩ => do
    let o ← specOp op
    guard (!comparison o)
    return .binary o (← formula c live post k .math a) (← formula c live post k .math b)
  | k+1,.prop,⟨.Binary .And a b,.Bool,_⟩ =>
    return .both (← formula c live post k .prop a) (← formula c live post k .prop b)
  | k+1,.prop,⟨.Binary op a b,.Bool,_⟩ => do
    let o ← specOp op
    guard (comparison o)
    let sort := match op,a.ty with
      | .Eq,.Int .U32 | .Ne,.Int .U32 => SortOf.word
      | _,_ => .math
    return .binary o (← formula c live post k sort a) (← formula c live post k sort b)
  | _+1,_,_ => none

private def clause (c : Context) (live : List Nat) (post : Bool) (a : Schema.Clause) :
    Option Formula := do
  guard (a.origin == .Inline || a.origin == .SpecFile)
  formula c live post 128 .prop a.prop

-- A terminating edge has no subsequent statement. Otherwise the list
-- contains every local definitely available after the statement.
private structure Block where
  code : Stmt
  next : Option (List Nat)

private def joinLive : Option (List Nat) → Option (List Nat) → Option (List Nat)
  | none,b => b
  | a,none => a
  | some a,some b => some (a.filter b.contains)

private def letBinding (c : Context) (live : List Nat) (site dst : Nat)
    (rv : Schema.Rvalue) : Option Stmt := do
  guard (!live.contains dst)
  let d ← c.locals[dst]?
  match rv with
  | .Use x => return .put site dst (← argument c live d.isBool x)
  | .Binary op x y => do
    let o ← binary op
    guard (d.isBool == comparison o)
    return .binary site dst o (← argument c live false x) (← argument c live false y)
  | _ => none

-- A true depth marker denotes a loop body. An exit can target an
-- enclosing body across nested loops but cannot target a loop head.
private def block (c : Context) : Nat → List Bool → List Nat → List Schema.Stmt → Option Block
  | 0,_,_,_ => none
  | _+1,_,live,[] => some ⟨.skip,some live⟩
  | k+1,loops,live,s :: rest => do
    let i := s.site
    let step : Option Block := match s.kind with
      | .Let dst rv => return ⟨← letBinding c live i dst rv,some (dst :: live)⟩
      | .Assign ⟨dst,[]⟩ src => do
        let d ← c.fn.locals[dst]?
        guard (d.isMutable && c.fn.params.length ≤ dst)
        let dest ← c.locals[dst]?
        return ⟨.put i dst (← argument c live dest.isBool src),some (dst :: live)⟩
      | .Call (some dst) (.Fn fn) args [] => do
        let target ← c.program.fns[fn]?
        guard ((fn != c.index || !c.fn.decreases.isEmpty) && 5 ≤ fn && c.program.entry != some fn &&
          args.length == target.params.length && !live.contains dst)
        let ⟨.temp _,false⟩ ← c.locals[dst]? | none
        return ⟨.call i dst fn (← args.mapM (valueArg c live)),some (dst :: live)⟩
      | .Ghost (.Assert a hint) => do
        match hint with
        | .Unfold _ => none
        | _ => return ⟨.check i (← formula c live false 128 .prop a),some live⟩
      | .If test yes no => do
        let arg ← argument c live true test
        let a ← block c k loops live yes
        let b ← block c k loops live no
        return ⟨.branch i arg a.code b.code,joinLive a.next b.next⟩
      | .While head cond invs rank body false => do
        -- This fragment has no moves or drops. Every incoming back edge
        -- retains all initialized entry slots, so entry is the intersection.
        let assertions ← invs.mapM (clause c live false)
        guard (!rank.isEmpty)
        let m ← rank.mapM (formula c live false 128 .math)
        let h ← block c k (false :: loops) live head
        -- Still check the dead condition and body when the head cannot
        -- finish. In that case no false edge reaches the next statement.
        let ready := h.next.getD live
        let arg ← argument c ready true cond
        let b ← block c k (true :: loops) ready body
        return ⟨.loop i h.code arg assertions m b.code,h.next⟩
      | .Break depth =>
        if loops[depth]? == some true then some ⟨.brk i depth,none⟩ else none
      | .Continue depth =>
        if loops[depth]? == some true then some ⟨.cont i depth,none⟩ else none
      | .Return (some x) => return ⟨.ret i (← argument c live false x),none⟩
      | _ => none
    let first ← step
    if rest.isEmpty then return first
    let live' ← first.next
    let tail ← block c k loops live' rest
    return ⟨.seq first.code tail.code,tail.next⟩

-- Two independent pre-order walks. Only If and While have nested Core
-- blocks in the accepted syntax. No site is assigned to sequence nodes.
mutual
  def sourceSites : List Schema.Stmt → List Nat
    | [] => []
    | s :: ss => stmtSites s ++ sourceSites ss
  termination_by structural xs => xs

  private def stmtSites : Schema.Stmt → List Nat
    | ⟨kind,i,_⟩ => i :: nestedSites kind
  termination_by structural s => s

  private def nestedSites : Schema.StmtKind → List Nat
    | .If _ y n => sourceSites y ++ sourceSites n
    | .While h _ _ _ b _ => sourceSites h ++ sourceSites b
    | _ => []
  termination_by structural k => k
end

def flowSites : Stmt → List Nat
  | .skip => []
  | .seq a b => flowSites a ++ flowSites b
  | .branch i _ y n | .loop i y _ _ _ n => i :: (flowSites y ++ flowSites n)
  | .put i .. | .binary i .. | .call i .. | .check i ..
  | .brk i .. | .cont i .. | .ret i .. => [i]

private def attrs (f : Schema.Func) : Bool :=
  !f.test && !f.inlineAlways && !f.clearRegisters && f.contractCases.isEmpty && f.traitContract.isNone &&
    !f.mayDiverge

private def builtinLocal (i : Nat) (d : Schema.LocalDecl) : Bool :=
  !d.ghost && !d.isMutable &&
  match d.origin,i,d.ty with
  | .Source "x" 0,0,.Int .I64 | .Source "x" 0,1,.Int .U64 | .Source "x" 0,2,.Bool => true
  | _,_,_ => false

-- All five standard declarations are accounted for, with no procedure
-- body or contract clauses hidden behind an external marker.
def builtin (i : Nat) (f : Schema.Func) : Bool :=
  attrs f && f.decreases.isEmpty && f.isPublic && f.name.modName == "@builtin" && f.body.isNone &&
  f.requires.isEmpty && f.ensures.isEmpty && f.effects == [.Io] &&
  (match f.ret with | .Unit => true | _ => false) &&
  (match i,f.intrinsic,f.name.name with
   | 0,some .PrintInt,"print_int" | 1,some .PrintUint,"print_uint"
   | 2,some .PrintBool,"print_bool" | 3,some .PrintStr,"print_str"
   | 4,some .Println,"println" => true
   | _,_,_ => false) &&
  match f.params,f.locals with
  | [⟨0,.Value⟩],[d] => builtinLocal i d
  | [],[] => 3 ≤ i
  | _,_ => false

private def ordinary (f : Schema.Func) : Bool :=
  attrs f && !f.isPublic && f.intrinsic.isNone && f.effects.isEmpty &&
  !f.name.modName.isEmpty && !f.name.name.isEmpty && f.name.modName != "@builtin"

def unitEntry (f : Schema.Func) : Bool :=
  ordinary f && f.decreases.isEmpty && f.name.modName == "main" && f.name.name == "main" &&
  f.params.isEmpty && f.locals.isEmpty && f.requires.isEmpty && f.ensures.isEmpty &&
  match f.ret,f.body with
  | .Unit,some [⟨.Return none,0,_⟩] => true
  | _,_ => false

private structure Contents where
  pre : List Formula
  post : List Formula
  code : Stmt
  rank : Option (List Formula)

-- Decode the measure against the entry parameters only. Its mathematical
-- arithmetic is interpreted at both the caller and the callee snapshots.
private def ranking (c : Context) (args : List Nat) : List Schema.Spec → Option (Option (List Formula))
  | [] => some none
  | q :: rest => some <$> (q :: rest).mapM (formula c args false 128 .math)

private def contents (c : Context) (body : List Schema.Stmt) : Option Contents := do
  guard (ordinary c.fn && params c.fn c.locals &&
    decide (c.locals.map Slot.origin).Nodup)
  let .Int .U32 := c.fn.ret | none
  let args := List.range c.fn.params.length
  let pre ← c.fn.requires.mapM (clause c args false)
  let post ← c.fn.ensures.mapM (clause c args true)
  let result ← block c 128 [] args body
  guard result.next.isNone
  return ⟨pre,post,result.code,← ranking c args c.fn.decreases⟩

def translate (p : Schema.Program) (i : Nat) (f : Schema.Func) : Option Item :=
  if i < 5 then
    if builtin i f then some .external else none
  else if p.entry = some i then
    if unitEntry f then some .entry else none
  else do
    let raw ← f.body
    let locals ← f.locals.mapM slot
    let a ← contents ⟨p,i,f,locals⟩ raw
    let sites := flowSites a.code
    if sourceSites raw = sites ∧ sites = List.range sites.length then
      some (.proc ⟨fullName f,locals,f.params.length,a.pre,a.post,a.code,a.rank⟩)
    else none

private def lower (p : Schema.Program) : Nat → List Schema.Func → Option Table
  | _,[] => some []
  | i,f :: fs => return (← translate p i f) :: (← lower p (i+1) fs)

private def linked (table : Table) (i : Nat) (caller : Proc) (ref : Nat × Nat) : Bool :=
  decide (priority table ref.1 < priority table i ∨
    (ref.1 = i ∧ caller.rank.isSome = true)) && match table[ref.1]? with
  | some (.proc f) => f.arity == ref.2
  | _ => false

private def closed (table : Table) : Bool := table.zipIdx.all fun
  | (.proc f,i) => (callSites f.body).all (linked table i f)
  | _ => true

private def header (p : Schema.Program) : Bool :=
  p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
  p.examples.isEmpty && decide (p.fns.map fullName).Nodup &&
  p.entry.any (fun i => 5 ≤ i && i < p.fns.length)

def interpret (p : Schema.Program) : Option Table :=
  if header p then do
    let table ← lower p 0 p.fns
    if closed table then some table else none
  else none

def decodeFlow (j : NativeProof.CoreJson.J) : Option Table :=
  (Schema.decode j).bind interpret

variable {p : Schema.Program} {t : Table} {i : Nat} {f : Schema.Func} {q : Proc}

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

theorem item_at (h : interpret p = some t) {item : Item} (atItem : t[i]? = some item) :
    ∃ f, p.fns[i]? = some f ∧ translate p i f = some item := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atItem
  rw [(coverage h).1] at bound
  have seen := List.getElem?_eq_getElem bound
  obtain ⟨_,eq,parsed⟩ := (coverage h).2.2 i _ seen
  cases Option.some.inj (eq.symm.trans atItem)
  exact ⟨_,seen,parsed⟩

theorem entry (h : interpret p = some t) :
    ∃ i f, p.entry = some i ∧ 5 ≤ i ∧ p.fns[i]? = some f ∧
      unitEntry f = true ∧ t[i]? = some .entry := by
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
    ∃ f, p.fns[i]? = some f ∧ builtin i f = true ∧ t[i]? = some .external := by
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

private theorem slot_origin {d : Schema.LocalDecl} {l : Slot} (h : slot d = some l) :
    l.origin = sourceOrigin d := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> cases h <;> rfl

private theorem origins {ds : List Schema.LocalDecl} {ls : List Slot}
    (h : ds.mapM slot = some ls) : ls.map Slot.origin = ds.map sourceOrigin := by
  induction ds generalizing ls with
  | nil => cases h; rfl
  | cons a ds ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs,rest,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [List.map_cons,slot_origin ok,ih rest]

theorem procedure (h : interpret p = some t) (atProc : t[i]? = some (.proc q)) :
    ∃ f ss, p.fns[i]? = some f ∧ f.body = some ss ∧
      q.name = fullName f ∧ q.arity = f.params.length ∧
      q.locals.map Slot.origin = f.locals.map sourceOrigin ∧
      sourceSites ss = flowSites q.body ∧ flowSites q.body = List.range (flowSites q.body).length := by
  obtain ⟨f,seen,h⟩ := item_at h atProc
  unfold translate at h
  split at h
  · split at h <;> cases h
  split at h
  · split at h <;> cases h
  obtain ⟨ss,body,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ls,locals,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i eq
    cases h
    exact ⟨_,_,seen,body,rfl,rfl,origins locals,eq⟩
  · contradiction

theorem call_bound {target argc : Nat} (h : interpret p = some t)
    (atProc : t[i]? = some (.proc q)) (call : (target,argc) ∈ callSites q.body) :
    (priority t target < priority t i ∨ (target = i ∧ q.rank.isSome = true)) ∧
    ∃ callee, t[target]? = some (.proc callee) ∧ callee.arity = argc := by
  have inTable : (Item.proc q,i) ∈ t.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atProc
  have all := List.all_eq_true.mp (checked h).2.2 _ inTable
  change (callSites q.body).all (linked t i q) = true at all
  have valid := List.all_eq_true.mp all _ call
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨lt,ok⟩ := valid
  refine ⟨lt,?_⟩
  split at ok
  · rename_i f eq
    exact ⟨f,eq,eq_of_beq ok⟩
  · contradiction

theorem projected {raw : Windows.CoreBytes.Bytes}
    (h : Windows.CoreBytes.Projected raw decodeFlow t) :
    ∃ program, Windows.CoreBytes.Projected raw Schema.decode program ∧
      interpret program = some t ∧ program.fns.length = t.length := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨program,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨program,⟨depth,j,bytes,seen⟩,done,(coverage done).1.symm⟩

namespace Controls

private def span : Schema.Span := ⟨0,0,1⟩
private def word := Schema.Ty.Int .U32
private def wordLit (s : String) := Schema.Spec.mk (.Int s) word span
private def eqZero (x : Schema.Spec) := Schema.Spec.mk (.Binary .Eq x (wordLit "0")) .Bool span
private def u32 (s : String) := Schema.Operand.Const (.Int s .U32)
private def line (i : Nat) (k : Schema.StmtKind) := Schema.Stmt.mk k i span
private def ret (i r : Nat) := line i (.Return (some (.Copy r)))
private def tmp (i : Nat) : Schema.LocalDecl := ⟨.Temp i,word,false,false,span⟩

private def proc (ss : List Schema.Stmt) : Schema.Func where
  name := ⟨"test","copy"⟩
  isPublic := false
  test := false
  inlineAlways := false
  clearRegisters := false
  contractCases := []
  params := [⟨0,.Value⟩]
  ret := word
  locals := [⟨.Source "input" 1,word,false,false,span⟩,tmp 0]
  requires := []
  ensures := []
  traitContract := none
  decreases := []
  effects := []
  body := some ss
  intrinsic := none
  mayDiverge := false
  span := span

private def context : Schema.Program := ⟨"pkg",[],[],[],[],[],[],[],none⟩
private def test (ss : List Schema.Stmt) := translate context 5 (proc ss)
private def bind := line 0 (.Let 1 (.Use (.Copy 0)))

private def external (name : String) (k : Schema.Intrinsic) (arg : Option Schema.Ty := none) :
    Schema.Func :=
  { proc [] with
    name := ⟨"@builtin",name⟩, isPublic := true, intrinsic := some k,
    params := arg.toList.map (fun _ => ⟨0,.Value⟩), ret := .Unit,
    locals := arg.toList.map (fun t => ⟨.Source "x" 0,t,false,false,span⟩),
    effects := [.Io], body := none }

-- Slot 5 calls 7, then 7 calls 6. The only change in the cycle case
-- is a call from 6 back to 5, with the same arity and result type.
private def graph (cycle : Bool) : Schema.Program :=
  let call := fun j => [line 0 (.Call (some 1) (.Fn j) [.Value (.Copy 0)] []),ret 1 1]
  let leaf := {proc (if cycle then call 5 else [ret 0 0]) with name := ⟨"test","leaf"⟩}
  let middle := {proc (call 6) with name := ⟨"test","middle"⟩}
  let entry := {proc [line 0 (.Return none)] with
    name := ⟨"main","main"⟩, params := [], locals := [], ret := .Unit}
  { context with entry := some 8, fns := [
    external "print_int" .PrintInt (some (.Int .I64)),
    external "print_uint" .PrintUint (some (.Int .U64)),
    external "print_bool" .PrintBool (some .Bool),
    external "print_str" .PrintStr, external "println" .Println,
    proc (call 7),leaf,middle,entry] }

theorem forward_call :
    (interpret (graph false)).map (fun t => [priority t 5, priority t 7, priority t 6]) =
      some [2,1,0] := by core_refl

theorem cyclic_calls : interpret (graph true) = none := by core_refl

example : test [bind,ret 1 1] = some (.proc
    ⟨"test::copy",[⟨.source "input" 1,false⟩,⟨.temp 0,false⟩],1,[],[],
      .seq (.put 0 1 (.reg 0)) (.ret 1 (.reg 1)),none⟩) := by core_refl

-- A duplicate site, skipped site, dead suffix or uninitialized read fails.
example : test [bind,ret 0 1] = none := by core_refl
example : test [bind,ret 2 1] = none := by core_refl
example : test [ret 0 0,ret 1 0] = none := by core_refl
example : test [ret 0 1] = none := by core_refl
example : test [ret 0 2] = none := by core_refl
example : test [line 0 (.If (.Copy 0) [] []),ret 1 0] = none := by core_refl
example : test [line 0 (.If (.Const (.Bool true)) [{bind with site := 1}] []),ret 2 1] =
    none := by core_refl
example : test [line 0 (.Assign ⟨0,[]⟩ (u32 "0")),ret 1 0] = none := by core_refl
example : test [line 0 (.Return (some (u32 "4294967296")))] = none := by core_refl
example : test [line 0 (.Let 1 (.Binary .AddWrap (.Copy 0) (u32 "1"))),ret 1 1] =
    none := by core_refl

private def rank : Schema.Spec := ⟨.Lift ⟨.Local 0,word,span⟩,.MathInt,span⟩
private def loopAt (k : Schema.StmtKind) : Schema.Stmt :=
  line 0 (.While [] (.Const (.Bool true)) [] [rank] [line 1 k] false)

private def ranked (xs : List Schema.Spec) : Option (List Formula) := do
  let .proc f ← translate context 5 {proc [ret 0 0] with decreases := xs} | none
  f.rank

private def loopWith (xs : List Schema.Spec) :=
  test [line 0 (.While [] (.Const (.Bool true)) [] xs [line 1 (.Break 0)] false),ret 2 0]

-- Later components have to be well sorted and defined even when the
-- body can only break, so there is no back-edge check to catch them.
theorem tuple_ranks :
    ranked [rank,⟨.Int "2",.MathInt,span⟩] = some [.reg 0,.num 2] ∧
    ranked [rank,wordLit "2"] = none ∧
    ranked [rank,⟨.Lift ⟨.Local 1,word,span⟩,.MathInt,span⟩] = none ∧
    (loopWith [rank,rank]).isSome = true ∧ loopWith [] = none ∧
    loopWith [rank,wordLit "0"] = none ∧
    loopWith [rank,⟨.Lift ⟨.Local 1,word,span⟩,.MathInt,span⟩] = none := by
  decide +kernel

example : (test [loopAt (.Break 0),ret 2 0]).isSome = true := by core_refl
example : (test [loopAt (.Continue 0),ret 2 0]).isSome = true := by core_refl
example : test [loopAt (.Continue 1),ret 2 0] = none := by core_refl
example : test [line 0 (.Break 0)] = none := by core_refl

private def headAt (k : Schema.StmtKind) : Schema.Stmt :=
  line 0 (.While [line 1 k] (.Const (.Bool true)) [] [rank] [ret 2 0] false)

theorem stopped_head :
    (test [headAt (.Return (some (.Copy 0)))]).isSome = true ∧
    test [headAt (.Return (some (.Copy 0))),ret 3 0] = none ∧
    test [headAt (.Break 0)] = none ∧ test [headAt (.Continue 0)] = none := by
  decide +kernel

private def check (kind : Schema.SpecKind) :=
  line 0 (.Ghost (.Assert (eqZero ⟨kind,word,span⟩) .Auto))

example : (test [check (.Local 0),ret 1 0]).isSome = true := by core_refl
example : test [check .Result,ret 1 0] = none := by core_refl
example : test [line 0 (.Ghost (.Assume (eqZero (wordLit "0")))),ret 1 0] =
    none := by core_refl
example : test [line 0 (.Call (some 1) (.Fn 5) [.Value (.Copy 0)] []),ret 1 1] =
    none := by core_refl

end Controls

end Makoto.S1.Bridge
