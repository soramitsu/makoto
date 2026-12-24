import BoxAgreement

/-! A single lowering for loans and boxes. A call may move owners into
    the positions of boxed arguments and borrow separate U32 roots in
    the other positions. The source types are consulted before erasure.
    Both control projections retain the drops, as a payload skip and a
    real owner action. -/
namespace Makoto.S1.Linear.Combined
open Bridge Mutable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def boxAt (f : Schema.Func) (i : Nat) : Bool :=
  f.locals[i]?.any (isBox ·.ty)

private def erased (f : Schema.Func) : Schema.Func :=
  { f with
    ret := if isBox f.ret then .Int .U32 else f.ret
    locals := f.locals.map fun d => if isBox d.ty then {d with ty := .Int .U32} else d }

def passing (f g : Schema.Func) : Schema.Arg × Nat → Option (Schema.Arg × List Nat)
  | (.Mut ⟨i,[]⟩,k) =>
    if boxAt f i || boxAt g k then none else some (.Mut ⟨i,[]⟩,[])
  | (.Shared ⟨i,[]⟩,k) =>
    if boxAt f i || boxAt g k then none else some (.Shared ⟨i,[]⟩,[])
  | a => Linear.actual f g a

private def primitive (f : Schema.Func) (q : Fn) (live : List Nat) (s : Schema.Stmt)
    (kind : Schema.StmtKind) (a : Action) (allSlots := false) :
    Option (Pair × Option Live) := do
  let inputs := if allSlots then live else scalarSlots f live
  let (op,next) ← step q inputs {s with kind}
  let next := if allSlots then next else match kind with
    | .Let i _ => i :: live
    | _ => live
  return (⟨.atom op,.atom a⟩,some next)

private def leaf (p : Schema.Program) (f : Schema.Func) (q : Fn)
    (live : List Nat) (s : Schema.Stmt) : Option (Pair × Option Live) :=
  match s.kind with
  | .Drop ⟨i,[]⟩ => do
    guard (boxAt f i && live.contains i)
    return (⟨.skip,.atom (.drop i)⟩,some live)
  | .Let i (.Use (.Move j)) => do
    guard (boxAt f i && boxAt f j)
    primitive f q live s (.Let i (.Use (.Copy j))) (.move j i) true
  | .Assign ⟨i,[]⟩ (.Move j) => do
    guard (boxAt f i && boxAt f j && i != j)
    primitive f q live s (.Assign ⟨i,[]⟩ (.Copy j)) (.move j i) true
  | .Let i (.Unbox (.Move j)) => do
    guard (!boxAt f i && boxAt f j)
    primitive f q live s (.Let i (.Use (.Copy j))) (.send [j] none) true
  | .Let i _ | .Assign ⟨i,[]⟩ _ => do
    guard (!boxAt f i)
    primitive f q live s s.kind (.send [] none)
  | .Ghost (.Assert ..) => primitive f q live s s.kind (.send [] none)
  | .Call dst (.Fn j) args [] => do
    let g ← p.fns[j]?
    guard (args.length == g.params.length && dst.any (boxAt f) == isBox g.ret)
    let xs ← args.zipIdx.mapM (passing f g)
    let dest := if isBox g.ret then dst else none
    primitive f q live s (.Call dst (.Fn j) (xs.map Prod.fst) [])
      (.send (xs.flatMap Prod.snd) dest) true
  | .Return none => do
    guard (!q.returnsWord)
    return (⟨.ret s.site none,.finish⟩,none)
  | .Return (some a) => do
    guard q.returnsWord
    let (v,taken) ← moveArg f (isBox f.ret) a
    let arg ← (Owned.decode (.Value v)).map Owned.Actual.value
    let ok : Bool := match arg with
      | .reg i => (wordSlots q live).contains i
      | .num _ => true
      | .flag _ => false
    guard ok
    return (⟨.ret s.site (some arg),.seq (.atom (.send taken none)) .finish⟩,none)
  | _ => none

private def parse (p : Schema.Program) (f : Schema.Func) (q : Fn) :
    Nat → List Bool → Live → List Schema.Stmt → Option (Pair × Option Live)
  | _,_,live,[] => some (⟨.skip,idle⟩,some live)
  | 0,_,_,_ :: _ => none
  | fuel+1,loops,live,s :: ss => do
    let first : Option (Pair × Option Live) := match s.kind with
      | .If test yes no => do
        let arg ← condition q live test
        let (a,ls) ← parse p f q fuel loops live yes
        let (b,rs) ← parse p f q fuel loops live no
        return (⟨.branch s.site arg a.code b.code,.either a.plan b.plan⟩,joinLive ls rs)
      | .While head test invs rank body false => do
        let words := scalarSlots f (wordSlots q live)
        let qs ← invs.mapM (clause words .here)
        guard (!rank.isEmpty)
        let ms ← rank.mapM (formula words 128 .here .math)
        let (h,next) ← parse p f q fuel (false :: loops) live head
        let ready := next.getD live
        let arg ← condition q ready test
        let (b,_) ← parse p f q fuel (true :: loops) ready body
        return (⟨.loop s.site h.code arg qs ms b.code,
          .loop (.seq h.plan (.either b.plan (.brk 0)))⟩,next)
      | .Break d =>
        if loops[d]? == some true then some (⟨.brk s.site d,.brk d⟩,none) else none
      | .Continue d =>
        if loops[d]? == some true then some (⟨.cont s.site d,.cont d⟩,none) else none
      | _ => leaf p f q live s
    let (a,state) ← first
    if ss.isEmpty then return (a,state)
    let (b,final) ← parse p f q fuel loops (← state) ss
    return (⟨.seq a.code b.code,.seq a.plan b.plan⟩,final)

def procedure (p : Schema.Program) (id : Nat) (f : Schema.Func) : Option Routine := do
  let e := erased f
  guard (ordinary e && f.params.all fun param => !boxAt f param.localId || param.mode == .Value)
  let ss ← f.body
  guard (sourceSites ss == List.range (sourceSites ss).length)
  let word ← returnWord e.ret
  let args := List.range f.params.length
  let scalar := scalarSlots f args
  let req ← f.requires.mapM (clause scalar .here)
  let ens ← f.ensures.mapM (clause scalar (.post (word && !isBox f.ret)))
  let rank ← f.decreases.mapM (formula scalar 128 .here .math)
  let base : Proc := {
    name := fullName f
    locals := e.locals.map fun d => ⟨sourceOrigin d,match d.ty with | .Bool => true | _ => false⟩
    arity := f.params.length, body := .skip, requires := req, ensures := ens
    rank := if rank.isEmpty then none else some rank }
  let writable := f.locals.zipIdx.filterMap fun (d,i) => if d.isMutable then some i else none
  let q : Fn := ⟨base,f.params.map Schema.Param.mode,writable,.skip,word⟩
  let (b,next) ← parse p f q (sourceSites ss).length [] args ss
  let funDef := {q with body := b.code}
  guard (next.isNone && Mutable.callSites id funDef)
  return ⟨funDef,ownerArgs f,b.plan⟩

def route (bs : Live) (args : List Owned.Actual) : List (Nat × Nat) :=
  args.zipIdx.filterMap fun
    | (⟨.Value,.reg i⟩,k) => if bs.contains i then some (k,i) else none
    | _ => none


def moved (args : List Schema.Arg) : List (Nat × Nat) :=
  args.zipIdx.filterMap fun
    | (.Value (.Move i),k) => some (k,i)
    | _ => none

theorem moved_iff {args : List Schema.Arg} {k i : Nat} :
    (k,i) ∈ moved args ↔ args[k]? = some (.Value (.Move i)) := by
  rw [moved,List.mem_filterMap]
  constructor
  · rintro ⟨⟨arg,n⟩,m,eq⟩
    cases arg <;> try contradiction
    rename_i a
    cases a <;> cases eq
    exact List.mem_zipIdx_iff_getElem?.mp m
  · exact fun atK => ⟨(.Value (.Move i),k),List.mem_zipIdx_iff_getElem?.mpr atK,rfl⟩

def projected : Schema.Arg → Schema.Arg
  | .Value (.Move i) => .Value (.Copy i)
  | a => a

def original (bs : Live) (ss : List Schema.Stmt) (i : Nat) : Option OpenLoans.Site := do
  let ⟨.Call d (.Fn j) args [],s,_⟩ ← ss[i]? | none
  let xs ← (args.map projected).mapM Owned.decode
  guard (moved args == route bs xs)
  return ⟨s,d,j,xs⟩

def matchesStep (bs : Live) (ss : List Schema.Stmt) : Step → Bool
  | .call i d j args => decide (original bs ss i = some ⟨i,d,j,args⟩)
  | _ => true

def aligned (bs : Live) (raw : Schema.Func) (f : Fn) :=
  decide (f.params = raw.params.map Schema.Param.mode) &&
    f.steps.all (matchesStep bs (OpenLoans.lines (raw.body.getD [])))

def decodeAt (p : Schema.Program) (i : Nat) (f : Schema.Func) : Option Item := do
  if i < 5 then
    if builtin i f then return .builtin else none
  else
    let r ← procedure p i f
    guard (aligned (Agreement.mask r) f r.fn)
    return .routine r

def lower (p : Schema.Program) : Nat → List Schema.Func → Option Linear.Table
  | _,[] => some []
  | i,f :: fs => return (← decodeAt p i f) :: (← lower p (i+1) fs)

/-- Relate exclusive transfer positions back to unaltered source loans. -/
def Original (bs : Live) (raw : Schema.Func) (c : OpenLoans.Site) :=
  ∃ ss args span, raw.body = some ss ∧
    (OpenLoans.lines ss)[c.site]? = some ⟨.Call c.dst (.Fn c.callee) args [],c.site,span⟩ ∧
    (args.map projected).mapM Owned.decode = some c.args ∧ args.length = c.args.length ∧
    (∀ k i, (k,i) ∈ Owned.edits c.args ↔ args[k]? = some (.Mut ⟨i,[]⟩)) ∧
    ∀ k i, (k,i) ∈ route bs c.args ↔ args[k]? = some (.Value (.Move i))

theorem unchanged (x : Schema.Arg) (i : Nat) :
    projected x = .Mut ⟨i,[]⟩ ↔ x = .Mut ⟨i,[]⟩ := by
  unfold projected
  split <;> simp

theorem roots {bs : Live} {raw : Schema.Func} {c : OpenLoans.Site}
    (ok : original bs (OpenLoans.lines (raw.body.getD [])) c.site = some c) : Original bs raw c := by
  obtain ⟨s,hit,h⟩ := Option.bind_eq_some_iff.mp ok
  cases body : raw.body with
  | none => simp [body,OpenLoans.lines] at hit
  | some ss =>
    simp only [body,Option.getD_some] at hit
    split at h
    · rename_i dst j args index span
      obtain ⟨xs,eq,next⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,bound,out⟩ := Option.bind_eq_some_iff.mp next
      have same : moved args = route bs xs := by simpa [guard] using bound
      cases out
      obtain ⟨len,edits⟩ := OpenLoans.argument_roots eq
      refine ⟨_,_,_,body,hit,eq,by simpa using len,?_,?_⟩
      · intro k i
        rw [edits,List.getElem?_map]
        cases args[k]? <;> simp [unchanged]
      · intro k i
        rw [← moved_iff,same]
    · contradiction

#print axioms unchanged
#print axioms roots
end Makoto.S1.Linear.Combined
