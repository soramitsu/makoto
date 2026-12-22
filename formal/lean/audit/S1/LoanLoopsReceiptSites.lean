import LoanLoopsControls
import LoanRecognizeReleaseEarlier

/-! Read the scalar obligation names from the actual statement sites.
The first sixteen names are fixed by the admitted borrower family. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure Need where
  owner : String
  site : Nat
  reason : String
  ordinal : Nat
  deriving DecidableEq

def Need.id (row : Need) :=
  "main::" ++ row.owner ++ "#s" ++ toString row.site ++ "." ++ row.reason ++ "." ++
    toString row.ordinal

def borrower : List Need :=
  [⟨"put",0,"bounds",1⟩,⟨"put",1,"bounds",1⟩,
   ⟨"fan",0,"bounds",1⟩,⟨"fan",0,"bounds",2⟩,⟨"fan",1,"bounds",1⟩,
   ⟨"fan",2,"bounds",1⟩,⟨"fan",2,"bounds",2⟩,⟨"fan",3,"disjoint",1⟩,
   ⟨"fan",3,"precondition",1⟩,⟨"fan",3,"precondition",2⟩,
   ⟨"relay",3,"bounds",1⟩,⟨"relay",7,"bounds",1⟩,⟨"relay",8,"bounds",1⟩,
   ⟨"dispatch",0,"bounds",1⟩,⟨"dispatch",1,"bounds",1⟩,⟨"dispatch",2,"disjoint",1⟩]

def one (j : Nat) (tag : String) : Need := ⟨"count",j,tag,1⟩

def restartAt (j : Nat) : List Need :=
  [one j "invariant_preserved",one j "termination"]

def checkpoint (d : Entry) : List Need :=
  one d.site "invariant_entry" :: (if d.slot = 4 then restartAt d.site else [])

def scalar : Nat → Raw → Option (List Need)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,x :: xs => do
    let rest ← scalar n xs
    match form x with
    | .reject => none
    | .loop d body => return checkpoint d ++ (← scalar n body) ++ rest
    | .branch left right => return (← scalar n left) ++ (← scalar n right) ++ rest
    | .plain =>
      match x.kind with
      | .Call _ (.Fn 10) _ _ => return one x.site "precondition" :: rest
      | .Let _ (.Binary .Add ..) => return one x.site "overflow" :: rest
      | .Continue _ => return restartAt x.site ++ rest
      | .Return (some _) => return one x.site "postcondition" :: rest
      | _ => return rest

structure Plan where
  rows : List Need
  call : Nat
  add : Nat
  done : Nat
  sub : Nat
  stepDone : Nat

def compile (p : Schema.Program) (a : Recognize.Shape) : Option Plan := do
  let f ← p.fns[9]?
  let g ← p.fns[10]?
  guard (f.name.modName == "main" && f.name.name == "count" &&
         g.name.modName == "main" && g.name.name == "step")
  let body ← f.body
  let [_,_,_,⟨.While _ _ _ _ (invoke :: _ :: add :: _) _,_,_⟩,_,
      ⟨.Return (some (.Copy 3)),done,_⟩] := body | none
  let .Call _ (.Fn 10) _ _ := invoke.kind | none
  let .Let _ (.Binary .Add ..) := add.kind | none
  let [_,⟨.Let _ (.Binary .Sub ..),sub,_⟩,
      ⟨.Return (some (.Copy 2)),stop,_⟩] := (← g.body) | none
  let tail := [Need.mk "step" sub "overflow" 1,Need.mk "step" stop "postcondition" 1]
  return ⟨borrower ++ (← scalar (a.fuel+1) body) ++ tail,invoke.site,add.site,done,sub,stop⟩

def classes (doc : J) : Option (List String) := do
  (← Link.array doc "obligations").mapM fun row => Link.text row "class"

def Plan.extra (plan : Plan) : List Need :=
  [one plan.call "precondition",one plan.add "overflow",one plan.done "postcondition",
   ⟨"step",plan.sub,"overflow",1⟩,⟨"step",plan.stepDone,"postcondition",1⟩]

abbrev Aligned (doc : J) (m : Identity.Manifest) (r : Report) (plan : Plan) :=
  names m = plan.rows.map Need.id ∧ classes doc = some (plan.rows.map Need.reason) ∧
    (r.entries.flatMap checkpoint ++ plan.extra).all (fun v => decide (v ∈ plan.rows)) = true

def inspect (label : String) (x : Stream) (doc tree : J) : Option Report := do
  let m ← authenticate label x doc
  let r ← LoopCheck.checkTree (Identity.pack x.input.core) tree
  let p ← Schema.decode tree
  let plan ← compile p r.shape
  if Aligned doc m r plan then some r else none

def read (label : String) (x : Stream) : Option Report := do
  let doc ← CoreVC.Native.Verify.parse 64 x.ofuda
  let tree ← CoreVC.Native.Verify.parse 256 x.input.core
  inspect label x doc tree

variable {label : String} {x : Stream} {doc tree : J} {r : Report}

theorem inspect_iff : inspect label x doc tree = some r ↔
    ∃ m p plan, authenticate label x doc = some m ∧
      LoopCheck.checkTree (Identity.pack x.input.core) tree = some r ∧
      Schema.decode tree = some p ∧ compile p r.shape = some plan ∧ Aligned doc m r plan := by
  simp only [inspect,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨m,issued,s,checked,p,decoded,plan,built,ok⟩
    split at ok
    next h =>
      cases Option.some.inj ok
      exact ⟨m,p,plan,issued,checked,decoded,built,h⟩
    next => contradiction
  · rintro ⟨m,p,plan,issued,checked,decoded,built,h⟩
    exact ⟨m,issued,_,checked,p,decoded,_,built,if_pos h⟩

theorem read_iff : read label x = some r ↔
    ∃ doc tree, CoreVC.Native.Verify.parse 64 x.ofuda = some doc ∧
      CoreVC.Native.Verify.parse 256 x.input.core = some tree ∧ inspect label x doc tree = some r := by
  simp [read,Option.bind_eq_some_iff]

#print axioms inspect_iff
#print axioms read_iff
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
