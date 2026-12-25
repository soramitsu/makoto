import DataCallTrace
import DataCallPlaces
import HeapRecords

/-! Loans of checked places, against the recorded observations. The runs that
    reach a call with a broken obligation are counted. Before that, the
    obligations of every call are compared with the goals that Ukehi emitted.
    A published operation has the record of `HeapRecords.lean`, and a call of
    it needs each precondition of this record. -/
open Makoto.S1.Raw Full Calls NativeProof CoreJson

/-- Two locals are two indices, three are an index and a range, and four are
    two ranges. -/
def spelled : Claim → List Nat
  | .differ i j => [i,j]
  | .outside i lo hi => [i,lo,hi]
  | .between lo hi lo' hi' => [lo,hi,lo',hi']

mutual
  /-- Every call in a block, also inside nested blocks, with its statement. -/
  def callsIn : List Makoto.S1.Schema.Stmt → List (Nat × Makoto.S1.Schema.Callee × List Makoto.S1.Schema.Arg)
    | [] => []
    | x::xs => callsOf x ++ callsIn xs
  termination_by structural xs => xs

  def callsOf : Makoto.S1.Schema.Stmt → List (Nat × Makoto.S1.Schema.Callee × List Makoto.S1.Schema.Arg)
    | ⟨kind,site,_⟩ => callsAt site kind
  termination_by structural x => x

  def callsAt (site : Nat) : Makoto.S1.Schema.StmtKind → List (Nat × Makoto.S1.Schema.Callee × List Makoto.S1.Schema.Arg)
    | .Call _ callee args _ => [(site,callee,args)]
    | .If _ a b => callsIn a ++ callsIn b
    | .Switch _ arms => callsArms arms
    | .While head _ _ _ body _ => callsIn head ++ callsIn body
    | _ => []
  termination_by structural k => k

  def callsArms : List Makoto.S1.Schema.SwitchArm → List (Nat × Makoto.S1.Schema.Callee × List Makoto.S1.Schema.Arg)
    | [] => []
    | ⟨_,body⟩::rest => callsIn body ++ callsArms rest
  termination_by structural xs => xs
end

/-- The locals of each obligation, with the function and the statement. -/
def owedAt (fid : Nat) (code : Block) : List (Nat × Nat × List Nat) :=
  (callsIn code).flatMap fun (site,_,args) => (duties args).map fun c => (fid,site,spelled c)

/-- The preconditions of each call, by the number of the clause. -/
def neededAt (p : Makoto.S1.Schema.Program) (fid : Nat) (code : Block) : List (Nat × Nat × List Nat) :=
  (callsIn code).flatMap fun (site,callee,_) => match callee with
    | .Fn i => (List.range ((p.fns[i]?).elim 0 (·.requires.length))).map fun k => (fid,site,[k])

/-- The function is the published record of an operation at some type. The
    canonical bytes are compared. -/
def published (p : Makoto.S1.Schema.Program) (f : Makoto.S1.Schema.Func) : Bool := match f.intrinsic with
  | some (.Heap op) =>
    let name := f.name.name
    let spelling := (((name.dropWhile (· != '<')).drop 1).dropEnd 1).toString
    let types := (f.ret :: f.locals.map (·.ty)).flatMap fun
      | .Vec t => [t,.Vec t] | .Slice t => [t] | .Option t => [t,.Option t] | t => [t]
    let bytes := fun g => Windows.CoreBytes.encode 1000 (Makoto.S1.Schema.encode {p with fns := [g]})
    (bytes f).isSome && types.any fun t =>
      match Makoto.S1.Heap.Contracts.record t spelling op with
      | some g => bytes g == bytes f
      | none => false
  | _ => false

def recorded : J → Option (Nat × Nat × List Nat)
  | .arr [.nat fid,.nat site,.arr ls] => do
    let ls ← ls.mapM fun | .nat l => some l | _ => none
    return (fid,site,ls)
  | _ => none

def goals (folder : System.FilePath) : IO Unit := do
  let mut files := 0
  let mut amount := 0
  let mut without := 0
  let mut records := 0
  for file in ((← folder.readDir).toList.map (·.fileName)).mergeSort do
    unless file.endsWith ".duty" do continue
    let name := (file.dropEnd 5).toString
    let some p := decode (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList | throw (IO.userError name)
    let some (tree,[]) := read 100000 (← IO.FS.readFile (folder/file)).toList | throw (IO.userError file)
    match tree with
    | .str code =>
      IO.println s!"{name} refused by Ukehi: {code}"
      without := without+1
    | .arr xs =>
      let some seen := xs.mapM recorded | throw (IO.userError file)
      let each := fun (find : Nat → Block → List (Nat × Nat × List Nat)) =>
        p.fns.zipIdx.flatMap fun (f,k) => (f.body.map (find k)).getD []
      let mine := each owedAt ++ each (neededAt p)
      let heap := p.fns.filter fun f => f.intrinsic matches some (.Heap _)
      unless heap.all (published p) do throw (IO.userError s!"{name} has another record")
      records := records+heap.length
      unless mine == seen do throw (IO.userError s!"{name} Ukehi emits {seen}, Lean needs {mine}")
      files := files+1
      amount := amount+seen.length
    | _ => throw (IO.userError file)
  IO.println s!"The {amount} goals of {files} programs agree, and Ukehi refuses {without}."
  if records != 0 then IO.println s!"The {records} records of heap operations are the published ones."

def main (args : List String) : IO Unit := do
  for folder in args do
    if folder != "verdicts" then IO.ofExcept (← IO.wait (← IO.asTask (goals folder) .dedicated))
  Trace.compare places (some due) args
