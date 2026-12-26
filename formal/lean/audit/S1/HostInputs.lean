import HostLiveInputs
import DataBytes
import DataConst
import HostDispatch
import HostSignatures

/-! Compare the typed host call sites in canonical release Core with the
    independently observed inventory. This checks operand shapes and
    signature types. It makes no claim about the values of range bounds
    or validity of a loan at the time of execution. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false

private def localTy (f : Func) (i : Nat) : Option Schema.Ty := do
  let d ← f.locals[i]?
  guard (!d.ghost)
  return d.ty

private def bytePlace (f : Func) (q : Schema.Place) : Bool :=
  match localTy f q.localId with
  | some (.Array (.Int .U8) _) | some (.Slice (.Int .U8)) =>
    match q.proj with
    | [] => true
    | [.Range lo hi] => decide (localTy f lo = some (.Int .Usize) ∧
                               localTy f hi = some (.Int .Usize))
    | _ => false
  | _ => false

private def argument (p : Program) (f : Func) : (ParamMode × Schema.Ty) → Arg → Bool
  | (.Value,t), .Value (.Copy i) => decide (localTy f i = some t)
  | (.Value,.Int t), .Value (.Const (.Int _ u)) => decide (t = u)
  | (.Ref,.Slice (.Int .U8)), .Const i => (Constant.bytes p i).isSome
  | (.Ref,.Slice (.Int .U8)), .Shared q => bytePlace f q
  | (.RefMut,.Slice (.Int .U8)), .Mut q => bytePlace f q
  | _,_ => false

private def fitsCall (p : Program) (f : Func) (op : HostOp) (dst : Option Nat)
    (args : List Arg) (ghosts : List Spec) : Bool :=
  let ps := HostSignatures.params op
  ghosts.isEmpty && (HostDispatch.effects op).all (fun e => f.effects.contains e) &&
    decide (dst.bind (localTy f) = some (HostDispatch.result op)) &&
    ps.length == args.length && (ps.zip args).all (fun (q,a) => argument p f q a)

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

/-- Each step visits a single Core statement, including the statements in
    both branches, all arms and both blocks of a loop. -/
private def sites (p : Program) (i : Nat) (f : Func) :
    Nat → List Stmt → IO Unit
  | _,[] => pure ()
  | 0,_::_ => failed "insufficient traversal fuel"
  | n+1,stmt::rest => do
    let mut todo := rest
    match stmt.kind with
    | .Call dst (.Fn j) args ghosts =>
      let some g := p.fns[j]? | failed "unknown callee"
      if let some (.Host op) := g.intrinsic then
        unless fitsCall p f op dst args ghosts do failed s!"invalid call {p.package} {i} {stmt.site}"
        if fitsCall p f op none args ghosts || fitsCall p f op dst (.Const 0 :: args) ghosts then
          failed "accepted missing result or extra argument"
        IO.println s!"{p.package} call {i} {stmt.site} {j} {HostSignatures.name op}"
        HostLive.Trial.checkSite p i f stmt
    | .If _ left right => todo := left ++ right ++ rest
    | .While head _ _ _ body _ => todo := head ++ body ++ rest
    | .Switch _ arms => todo := arms.flatMap (·.body) ++ rest
    | _ => pure ()
    sites p i f n todo

private def fixture (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packQuick bytes))
  Schema.decode tree

private theorem canonical (bytes : List UInt8) : fixture bytes = decodeAll bytes := by
  simp only [fixture,decodeAll,decodeAt,packQuickEq]

def main (args : List String) : IO Unit := do
  for file in args do
    let bytes := (← IO.FS.readBinFile file).data.toList
    let some p := fixture bytes | failed file
    for (f,i) in p.fns.zipIdx do
      if let some (.Host op) := f.intrinsic then
        unless HostSignatures.accepts op f do failed s!"host declaration {p.package} {i}"
        if HostSignatures.accepts op {f with ret := .Bool} ||
            HostSignatures.accepts op {f with intrinsic := none} then
          failed "accepted changed host declaration"
        IO.println s!"{p.package} host {i} {HostSignatures.name op}"
      if let some body := f.body then sites p i f (bytes.length+1) body
