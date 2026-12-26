import DataStaticRun

/-! The largest length that Ukehi assumes of a slice. It depends on whether the
    package uses a construct of version 0.2, as in ukehi/src/profile.rs. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false

def wideInt : IntTy → Bool
  | .U128 | .I128 => true
  | _ => false

/-- A type constructor of version 0.2. -/
def newTy : Ty → Bool
  | .Int t => wideInt t
  | .Box _ | .Vec _ | .Shared _ | .Mutex _ | .Atomic _ | .Task _ | .MathMap .. | .MathSet _ => true
  | .Array t _ | .Slice t | .Option t | .Seq t => newTy t
  | _ => false

/-- The head of a contract expression. -/
def newKind : SpecKind → Bool
  | .Variant _ _ xs => !xs.isEmpty
  | .MapEmpty | .MapInsert .. | .MapRemove .. | .MapGet .. | .MapDom _ | .SetEmpty | .SetInsert .. | .SetRemove ..
  | .SetContains .. | .SetLen _ | .Tag _ | .Capacity _ => true
  | .IntMin t | .IntMax t | .Machine _ t _ => wideInt t
  | .Forall bs _ | .Exists bs _ => bs.any fun b => newTy b.ty
  | .Let b _ _ => newTy b.ty
  | .Match _ arms => arms.any fun a => match a.pattern with | .Bind .. => true | _ => false
  | _ => false

/-- What version 0.1 has no place for in the predicate of a refinement. -/
def newPred : SpecKind → Bool
  | .Call .. | .Forall .. | .Exists .. => true
  | _ => false

mutual
/-- Whether a part of the expression has the property `P`. -/
def some' (P : SpecKind → Ty → Bool) : Spec → Bool
  | ⟨k,ty,_⟩ => P k ty || match k with
    | .Local _ | .Bound _ | .SelfValue | .Result | .Int _ | .Bool _ | .Unit | .IntMin _ | .IntMax _ | .SeqEmpty
    | .None | .MapEmpty | .SetEmpty => false
    | .Old a | .Lift a | .Coerce a | .Not a | .Neg a | .Field a _ | .View a | .SeqLen a | .Repeat a _ | .Some a
    | .MapDom a | .SetLen a | .Tag a | .Capacity a => some' P a
    | .Binary _ a b | .SeqIndex a b | .SeqPush a b | .SeqConcat a b | .MapRemove a b | .MapGet a b
    | .SetInsert a b | .SetRemove a b | .SetContains a b => some' P a || some' P b
    | .SeqUpdate a b c | .SeqSubrange a b c | .If a b c | .MapInsert a b c => some' P a || some' P b || some' P c
    | .Machine _ _ xs | .SeqLit xs | .Call _ xs | .Struct _ xs | .Array xs | .Variant _ _ xs => somes P xs
    | .Match a xs => some' P a || someArms P xs
    | .Let b x a => someBinder P b || some' P x || some' P a
    | .Forall bs a | .Exists bs a => someBinders P bs || some' P a
def somes (P : SpecKind → Ty → Bool) : List Spec → Bool
  | [] => false
  | x::xs => some' P x || somes P xs
def someArms (P : SpecKind → Ty → Bool) : List SpecArm → Bool
  | [] => false
  | ⟨_,a⟩::xs => some' P a || someArms P xs
def someBinder (P : SpecKind → Ty → Bool) : Binder → Bool
  | ⟨_,_,_,r⟩ => match r with | none => false | some (a,b) => some' P a || some' P b
def someBinders (P : SpecKind → Ty → Bool) : List Binder → Bool
  | [] => false
  | x::xs => someBinder P x || someBinders P xs
end

def newSpec : Spec → Bool := some' fun k ty => newKind k || newTy ty
def newClause (c : Clause) : Bool := decide (c.origin = .Intrinsic) || newSpec c.prop

def newOperand : Operand → Bool
  | .Const (.Int _ t) => wideInt t
  | _ => false

def newPlace (q : Place) : Bool := q.proj.any fun
  | .Deref | .Variant _ | .Range .. => true
  | _ => false

def newArg : Arg → Bool
  | .Value o => newOperand o
  | .Shared q | .Mut q => newPlace q
  | .Scratch _ => false
  | .Const _ => true

def newRvalue : Rvalue → Bool
  | .Tag _ | .Unbox _ | .Unpack _ => true
  | .Variant _ _ xs => !xs.isEmpty
  | .Use o | .Coerce o | .Some o | .Unary _ o | .Repeat o _ => newOperand o
  | .Cast o t _ => newOperand o || wideInt t
  | .Binary _ a b => newOperand a || newOperand b
  | .Struct _ xs | .Array xs => xs.any newOperand
  | .Load q | .Len q => newPlace q
  | .None => false

mutual
def newGhost : GhostKind → Bool
  | .Assert a _ | .Assume a | .Let _ a => newSpec a
  | .AssertBy a xs => newSpec a || newGhosts xs
  | .AssertForall bs g a xs => bs.any (fun b => newTy b.ty) || someBinders (fun k ty => newKind k || newTy ty) bs ||
      g.any newSpec || newSpec a || newGhosts xs
  | .LemmaCall _ xs => xs.any newSpec
  | .If a xs ys => newSpec a || newGhosts xs || newGhosts ys
  | .Match a xs => newSpec a || newGhostArms xs
def newGhosts : List GhostStmt → Bool
  | [] => false
  | ⟨k,_,_⟩::xs => newGhost k || newGhosts xs
def newGhostArms : List GhostArm → Bool
  | [] => false
  | ⟨pat,body⟩::xs => (match pat with | .Bind .. => true | _ => false) || newGhosts body || newGhostArms xs
end

mutual
def newStmt : StmtKind → Bool
  | .Let _ rv => newRvalue rv
  | .BoundsCheck _ o q | .Assign q o => newOperand o || newPlace q
  | .Call _ _ args ghosts => args.any newArg || ghosts.any newSpec
  | .If c yes no => newOperand c || newBlock yes || newBlock no
  | .Switch o arms => newOperand o || newArms arms
  | .While head c invs dec body _ => newBlock head || newOperand c || invs.any newClause || dec.any newSpec || newBlock body
  | .Return o => o.any newOperand
  | .Unreachable => false
  | .Ghost k => newGhost k
  | _ => true
def newBlock : List Stmt → Bool
  | [] => false
  | ⟨k,_,_⟩::xs => newStmt k || newBlock xs
def newArms : List SwitchArm → Bool
  | [] => false
  | ⟨pat,body⟩::xs => (match pat with | .Bind .. => true | _ => false) || newBlock body || newArms xs
end

def scalar' (p : Program) : Nat → Ty → Bool
  | _,.Bool | _,.Int _ | _,.Enum _ => true
  | n+1,.Refined i => match p.types[i]? with | some (.Refine d) => scalar' p n d.base | _ => false
  | _,_ => false

def newType (p : Program) : TypeDef → Bool
  | .Struct d => d.linear || d.origin.isSome || d.name.name.startsWith "{fields#" ||
      d.fields.head?.any (fun x => x.name == "0") || d.fields.any fun x => newTy x.ty
  | .Enum d => d.payloads.any (fun xs => !xs.isEmpty) || d.origin.isSome
  | .Refine d => !scalar' p 64 d.base || newTy d.base || some' (fun k _ => newPred k) d.pred || newSpec d.pred

def newIntrinsic : Intrinsic → Bool
  | .Heap _ | .Sync _ | .PrintBytes | .EprintBytes => true
  | .Host o => decide (HostOp.EnvGet.ctorIdx ≤ o.ctorIdx)
  | _ => false

def newFunc (f : Func) : Bool :=
  f.traitContract.isSome || f.mayDiverge || f.intrinsic.any newIntrinsic || f.effects.any (· != .Io) ||
  f.locals.any (fun d => newTy d.ty) || newTy f.ret || f.requires.any newClause || f.ensures.any newClause ||
  f.decreases.any newSpec || f.body.any newBlock

/-- Whether the package uses a construct of version 0.2. -/
def wide (p : Program) : Bool :=
  p.types.any (newType p) || p.consts.any (fun c => newTy c.ty || newSpec c.value) ||
  p.specFns.any (fun s => s.locals.any (fun d => newTy d.ty) || newTy s.ret || s.requires.any newClause ||
    s.decreases.any newSpec || newSpec s.body) ||
  p.lemmas.any (fun l => l.locals.any (fun d => newTy d.ty) || l.requires.any newClause || l.ensures.any newClause ||
    l.decreases.any newSpec || l.body.any newGhosts) ||
  p.fns.any newFunc ||
  p.examples.any fun x => x.args.any (fun a => newSpec a.before || a.after.any newSpec) || x.outcome.any newSpec

/-- The largest length of a slice with these elements. -/
def most (p : Program) (ty : Ty) : Nat :=
  if wide p then 2^64-1 else match ty with | .Int .U8 => 64*1024*1024 | _ => 65535

theorem mostFits {p : Program} {ty : Ty} : most p ty < 2^64 := by
  unfold most; split
  · decide
  · split <;> decide

#print axioms mostFits
end Makoto.S1.Raw.Full.Goal
