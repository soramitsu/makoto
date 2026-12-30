import HostMixedReceiptServices
import HostMixedReceiptByLabel
import HostMixedReceiptListener
import Lean.Data.Json

open Makoto.S1
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open NativeProof EvidenceReplay

/-! Exercise the independent path on matching published Windows Ofuda.
    The caller supplies one directory per package in the same build, each
    containing ofuda and ordinally named certificates. The matching build
    must still verify the archive and its signed release separately. -/

open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows

private def serviceRoute : String → Option WindowsContracts.Route
  | "files" => some .files
  | "tls" => some .tls
  | "gate" => some .gate
  | "crypto" => some .crypto
  | _ => none

private def verifyService (pack : String) (bs obs : Bytes) (profile : String)
    (base : Bytes) (rows : List Bytes) :=
  match serviceRoute pack with
  | some r => Receipts.Services.verify bs obs profile base rows r
  | none => if pack == "echo" then Receipts.Listener.verify bs obs profile base rows else none

private def sameGoal (a b : Raw.Full.Goal.Obligation) : Bool :=
  letI : Decidable (a = b) := by
    cases a
    cases b
    rw [Raw.Full.Goal.Obligation.mk.injEq]
    infer_instance
  decide (a = b)

private def checkService (pack : String) (d : Document)
    (p : Schema.Program) (t : Packet) (ls : List Ukehi.Line) (rows : List Bytes) : IO Unit := do
  let mut n := (t.specs.flatMap id).length
  let mut empty := 0
  let start := n
  unless d.rules == 2 && p.package == pack && (bodies p).length == t.functions.length &&
      d.bodies.length == t.functions.length do
    throw (IO.userError s!"{pack} service body count")
  if pack == "echo" && Receipts.Listener.permits {d with rules := 1} p then
    throw (IO.userError "Echo rules version")
  if let some r := serviceRoute pack then
    let other : WindowsContracts.Route := match r with | .gate => .tls | _ => .gate
    if Receipts.Services.permits .heap d p || Receipts.Services.permits other d p ||
        Receipts.Services.permits r {d with rules := 1} p then
      throw (IO.userError s!"{pack} service controls")
  for ((f,i),k) in (bodies p).zipIdx do
    let some qs := Ukehi.tags p f | throw (IO.userError s!"{pack} function tags")
    let some (slot,gs) := t.functions[k]? | throw (IO.userError s!"{pack} missing body")
    unless i == slot && gs.length == qs.length && d.bodies[k]? == some (i,Ukehi.name f.name) &&
        Receipts.PublicBodies.offset t k == n do
      throw (IO.userError s!"{pack} slot or offset")
    if gs.isEmpty then empty := empty + 1
    for (q,j) in qs.zipIdx do
      let (expected,_) := Receipts.PublicBodies.entry f qs j q
      let some (key,.obligation g) := ls[n]? | throw (IO.userError s!"{pack} service line")
      let some o := d.goals[n]? | throw (IO.userError s!"{pack} service key")
      let some raw := rows[n]? | throw (IO.userError s!"{pack} service wire")
      let some cert := EvidenceRead.read raw | throw (IO.userError s!"{pack} service receipt")
      let some src := gs[j]? | throw (IO.userError s!"{pack} service obligation")
      unless key == expected && o.key == expected && cert.id == expected.id &&
          sameGoal src q.obligation && sameGoal g q.obligation &&
          render p (expected,.obligation q.obligation) == some o.text do
        throw (IO.userError s!"{pack} changed goal or ordinal")
      n := n + 1
  unless n + (t.examples.flatMap id).length == d.goals.length do
    throw (IO.userError s!"{pack} service suffix")
  let expected := match pack with
    | "files" => (3,0,12,0)
    | "tls" => (5,0,99,0)
    | "gate" => (4,1,4,0)
    | "crypto" => (4,1,26,3)
    | "echo" => (16,1,189,4)
    | _ => (0,0,0,0)
  unless (t.functions.length,empty,n-start,start) == expected do
    throw (IO.userError s!"{pack} service counts")

private def checkSelection : IO Unit := do
  let xs : List Raw.Full.Goal.Var := [⟨0,.Slice .MathInt,.result⟩,⟨1,.Slice .MathInt,.result⟩]
  let eq : Raw.Full.Goal.Term := .bin .eq (.var (.free 0 (.Slice .MathInt)))
      (.var (.free 1 (.Slice .MathInt)))
  let some h := Receipts.Lengths.choosePremise xs eq | throw (IO.userError "length consequence")
  unless (Receipts.Lengths.usable xs eq).isNone &&
      (Receipts.Lengths.choosePremise xs (.not eq)).isNone &&
      (Receipts.Lengths.choosePremise xs (.bin .imp (.prop true) eq)).isNone &&
      (Receipts.Lengths.choosePremise xs (.bin .or (.prop false) eq)).isNone &&
      (Raw.Full.Goal.Cert.formula (xs.zipIdx.map Receipts.Lengths.shift) id 32 h).isSome do
    throw (IO.userError "changed polarity or unsupported length claim")

open Receipts.Sequences in
private def checkSequences : IO Unit := do
  let lit : Raw.Full.Goal.Term := .node (.Slice .MathInt) .list (.cons (.int 7) (.cons (.int 8) .nil))
  let var : Raw.Full.Goal.Term := .var (.free 3 (.Slice .MathInt))
  let other : Raw.Full.Goal.Term := .fill 2 (.int 5)
  let eq : Raw.Full.Goal.Term := .bin .eq var lit
  unless measure lit = .int 2 ∧ measure other = .int 2 ∧
      measure (.set false lit (.int (-1)) (.int 0)) = .int 2 ∧
      measure (.set true lit (.int 2) (.int 0)) = .int 2 ∧
      measure (.set false var (.int 0) (.int 0)) = .len var ∧
      premise eq = .bin .eq (.len var) (.int 2) ∧
      simplify eq = eq ∧ premise (.not eq) = .not eq ∧
      premise (.bin .imp (.prop true) eq) = .bin .imp (.prop true) eq ∧
      simplify (.bin .eq lit other) = .bin .eq lit other do
    throw (IO.userError "sequence polarity or length")

open Makoto.S1.Raw.Full.Goal Receipts.Consequences in
private def checkLogic : IO Unit := do
  let q : Term := .var (.bound 3)
  let bound (j : Nat) (n : Int) (body : Term) : Term :=
    .all 3 .MathInt (.bin .imp (.bin .le (.int 0) q)
      (.bin .imp (.bin .lt (.var (.bound j)) (.int n)) body))
  let body : Term := .bin .lt q (.int 3)
  let lit : Term := .node (.Slice .MathInt) .list (.cons (.int 8) .nil)
  let value : Term := .node (.Option .MathInt) .some (.cons (.int 2) .nil)
  let probe (i : Int) : Term := .bin .eq (.get .MathInt lit (.int i)) (.int 8)
  let guard (j : Nat) (n : Int) : Term := .all 3 .MathInt (.bin .imp
    (.bin .eq value (.node (.Option .MathInt) .some (.cons (.var (.bound j)) .nil)))
    (.bin .lt q (.int n)))
  let arm (j : Nat) : Term := .pick (.Option .MathInt) (some 1) (some j) value body (.prop false)
  let premise : Term := .bin .eq q (.int 2)
  let s := extend blank premise
  unless close blank (bound 3 3 body) && !(close blank (bound 3 4 body)) &&
      !(close blank (bound 9 3 body)) && !(close s (bound 3 4 body)) &&
      !(close blank (bound 3 65 (.bin .lt q (.int 65)))) &&
      close blank (probe 0) && !(close blank (probe 1)) && !(close blank (.not (probe (-1)))) &&
      close blank (arm 3) && !(close blank (arm 4)) &&
      close blank (guard 3 3) && !(close blank (guard 3 2)) && !(close blank (guard 4 3)) &&
      close s body && !(close blank body) && !(close blank (.not body)) &&
      !(close (extend blank (.not premise)) body) &&
      !(close blank (.bin .imp (.prop true) (.prop false))) do
    throw (IO.userError "unjustified alias, payload, loop bound or polarity")

open Makoto.S1.Raw.Full.Goal Receipts.Consequences in
private def checkConjunct : IO Unit := do
  let a : Term := .bin .lt (.var (.free 0 .MathInt)) (.int 1)
  let b : Term := .bin .lt (.var (.free 1 .MathInt)) (.int 2)
  let c : Term := .bin .lt (.var (.free 2 .MathInt)) (.int 3)
  let both := Term.bin .and a (.bin .and b c)
  let test := fun (t : Term) => prove ⟨none,.assertion,[],[t],b⟩
  unless test both && prove ⟨none,.assertion,[],[both],both⟩ &&
      !(test (.not both)) && !(test (.bin .or a both)) &&
      !(test (.bin .imp a both)) && !(test (.bin .iff a both)) do
    throw (IO.userError "invalid conjunct extraction")
  let left := Term.field 0 0 (.var (.free 0 (.Struct 0)))
  let right := Term.field 0 1 (.var (.free 0 (.Struct 0)))
  let one := Term.bin .eq left (.int 1)
  let two := Term.bin .eq right (.int 2)
  let observations := Term.bin .and one two
  let testPair := fun (h x y : Term) => prove ⟨none,.assertion,[],[h],.bin .lt x y⟩
  unless testPair observations left right && !(testPair observations right left) &&
      !(testPair (.bin .or one two) left right) && !(testPair (.bin .imp one two) left right) &&
      !(testPair (.not observations) left right) do
    throw (IO.userError "unjustified field comparison")

open Makoto.S1.Raw.Full.Goal Receipts.Operands in
private def checkOperands : IO Unit := do
  let vars : List Var := (List.range 14).map fun i => ⟨i,.MathInt,.result⟩
  let v := fun i => Term.var (.free i .MathInt)
  let start := Term.bin .le (.int 0) (v 0)
  let upper := Term.bin .le (v 0) (.int 255)
  let path := (List.range 12).map fun i => Term.bin .eq (v (i+1)) (v i)
  let linked := fun (n : Int) => Term.bin .eq (v 13) (.bin .mul (v 12) (.int n))
  let target := fun (n : Int) => Term.bin .le (v 13) (.int n)
  let probe := fun (limit : Nat) (assumptions : List Term) (goal : Term) =>
    (projected limit ⟨none,.assertion,vars,assumptions,goal⟩).any fun h =>
      (Raw.Full.Goal.Cert.question id (fun _ => true) 8 h).any fun q => Saved.establish q 7
  let chain := [start,upper] ++ path
  let good := chain ++ [linked 1000]
  let correct := target 255000
  unless probe 64 good correct && !(probe 64 good (target 254999)) &&
      !(probe 64 (chain ++ [linked 1001]) correct) &&
      !(probe 64 ([start] ++ path ++ [linked 1000]) correct) &&
      !(probe 64 ([start,upper] ++ path.tail ++ [linked 1000]) correct) &&
      !(probe 64 ([start,.not upper] ++ path ++ [linked 1000]) correct) &&
      !(probe 64 ([start,.bin .or upper (.prop true)] ++ path ++ [linked 1000]) correct) &&
      !(probe 8 good correct) do
    throw (IO.userError "missing operand or incorrect interval at a bounds check")

open Makoto.S1.Raw.Full.Goal in
private def checkLimits : IO Unit := do
  let v := fun i => Term.var (.free i .MathInt)
  let test := fun hs goal => Receipts.Limits.prove ⟨none,.assertion,[],hs,goal⟩
  let bounded := fun (a : Term) (hi : Int) =>
    Term.bin .and (.bin .le (.int 0) a) (.bin .le a (.int hi))
  let xor := fun w sg => Term.word .bxor w sg (v 0) (v 1)
  let mask := fun k => Term.bin .eq (v 2) (.word .band 12 false (v 0) (.int k))
  let readAt := fun (i : Int) (r : Term) =>
    Term.bin .eq (.get .MathInt (.fill 3 (v 0)) (.int i)) r
  unless test [] (bounded (xor 8 false) 255) && !(test [] (bounded (xor 9 false) 255)) &&
      !(test [] (bounded (xor 8 true) 255)) && !(test [] (bounded (xor 8 false) 254)) &&
      test [mask 31] (bounded (v 2) 31) && !(test [mask 63] (bounded (v 2) 31)) &&
      !(test [.not (mask 31)] (bounded (v 2) 31)) &&
      test [] (readAt 2 (v 0)) && !(test [] (readAt 2 (v 1))) &&
      !(test [] (readAt 3 (v 0))) && !(test [] (readAt (-1) (v 0))) do
    throw (IO.userError "changed word bound, mask or repeated-value read")
  let start := Term.bin .le (.int 0) (v 0)
  let order := Term.bin .le (v 0) (v 1)
  let top := Term.bin .le (v 1) (.int 100)
  let diff := Term.bin .eq (v 2) (.bin .sub (v 1) (v 0))
  let halve := fun k => Term.bin .eq (v 3) (.bin .div (v 2) (.int k))
  let path := [start,order,top,diff]
  let goal := fun i => bounded (.bin .add (v i) (v 3)) 100
  unless test (path ++ [halve 2]) (goal 0) && !(test (path ++ [halve 2]) (goal 1)) &&
      !(test (path ++ [halve 0]) (goal 0)) && !(test [start,top,diff,halve 2] (goal 0)) &&
      !(test [start,order,diff,halve 2] (goal 0)) &&
      !(test [start,order,top,.bin .eq (v 2) (.bin .sub (v 0) (v 1)),halve 2] (goal 0)) do
    throw (IO.userError "changed midpoint operands or absent order premise")

open Makoto.S1.Raw.Full.Goal Receipts.Agreement in
private def checkAgreement : IO Unit := do
  let run := fun hs goal => discharge ⟨none,.assertion,[],hs,goal⟩
  let v := fun i => Term.var (.free i .MathInt)
  let alias := Term.bin .eq (v 2) (v 0)
  let call := fun f x => Term.app f (.cons x .nil)
  let goal := fun f x => Term.bin .eq (call 3 (v 2)) (call f x)
  let field := fun i => Term.bin .eq (.field 1 2 (v 2)) (.field 1 i (v 0))
  let read := fun i => Term.bin .eq (.get .MathInt (v 2) (.int 1)) (.get .MathInt (v 0) (.int i))
  let captures := Term.bin .eq (.var (.bound 1)) (v 0)
  unless run [alias] (goal 3 (v 0)) && !(run [] (goal 3 (v 0))) &&
      !(run [alias] (goal 4 (v 0))) && !(run [alias] (goal 3 (v 1))) &&
      !(run [.not alias] (goal 3 (v 0))) && !(run [.bin .or alias (.prop true)] (goal 3 (v 0))) &&
      run [alias] (field 2) && !(run [alias] (field 1)) &&
      run [alias] (read 1) && !(run [alias] (read 0)) &&
      !(run [captures] (.all 1 .MathInt captures)) &&
      !(run [.bin .eq (call 3 (v 2)) (call 3 (v 0)),call 3 (v 0)] (call 3 (v 2))) do
    throw (IO.userError "invalid alias, application, field, read or binder")
  let a := Term.bin .lt (v 0) (.int 9)
  let observed := Term.bin .eq (.test false a) Term.no
  let b := Term.bin .eq (v 1) (.int 4)
  let c := Term.bin .gt (v 1) (.int 0)
  let split := Term.bin .or a b
  unless run [observed] (.not a) && !(run [observed] a) &&
      !(run [split] c) && run [split,observed] c &&
      !(run [split,.bin .eq (.test false a) Term.yes] c) &&
      !(run [.bin .imp b a] a) && run [b,.bin .imp b a] a do
    throw (IO.userError "invalid branch, decision or implication")

open Makoto.S1.Raw.Full.Goal Receipts.Agreement in
private def checkSplice : IO Unit := do
  let x := fun i => Term.var (.free i (.Slice .MathInt))
  let cond := fun n => Term.bin .ge (.len (x 0)) (.int n)
  let ok := cond 11
  let block := Term.bin .imp ok (.bin .eq (x 1) (.splice (x 0) (.int 0) (.int 11) (x 2)))
  let size := sized ok (x 2) 11
  let keep := fun g => Term.bin .imp (.not g) (.bin .eq (x 1) (x 0))
  let facts := [size,block,keep ok]
  let test := fun hs i j ty =>
    inspect ⟨none,.assertion,[],hs,.bin .eq (.get .MathInt (x 1) (.int i)) (.get ty (x 0) (.int j))⟩
  unless test facts 11 11 .MathInt && test facts 12 12 .MathInt &&
      !(test facts 10 10 .MathInt) && !(test facts 11 12 .MathInt) &&
      !(test facts 11 11 .Bool) && !(test [block,keep ok] 11 11 .MathInt) &&
      !(test [size,block] 11 11 .MathInt) && !(test [size,block,keep (cond 12)] 11 11 .MathInt) &&
      !(test [sized ok (x 3) 11,block,keep ok] 11 11 .MathInt) &&
      !(test [sized ok (x 2) 10,block,keep ok] 11 11 .MathInt) do
    throw (IO.userError "changed suffix read, length, guard or branch")

open Makoto.S1.Raw.Full.Goal Receipts.Order in
private def checkOrder : IO Unit := do
  let vars : List Var := [⟨0,.Slice .MathInt,.result⟩,⟨1,.Seq .MathInt,.result⟩]
  let x := Term.var (.free 0 (.Slice .MathInt))
  let y := Term.var (.free 1 (.Seq .MathInt))
  let sign := fun i => Term.bin .le (.int 0) (.var (.free i .MathInt))
  let question := fun a b => rank ⟨none,.assertion,vars,[.bin .eq b a],.bin .le (.int 0) (.len a)⟩
  let rem := Term.bin .eq (.len y) (.bin .mod (.int 1) (.int 3))
  let fill := Term.bin .eq x (.fill 8 (.int 0))
  let some goal := ranked ⟨none,.assertion,vars,[rem,fill],.bin .lt (.len y) (.len x)⟩ |
    throw (IO.userError "missing projected length question")
  unless question y x = [sign 1,sign 3] ∧ question x y = [sign 3,sign 1] ∧
      goal.hyps = [sign 1,sign 3] ∧
      goal.claim = .bin .lt (.var (.free 3 .MathInt)) (.var (.free 1 .MathInt)) do
    throw (IO.userError "changed declaration order, projection or unsupported premise")
  let row := fun (k a b : Int) (i : Nat) => if i == 0 then k else if i == 1 then a else b
  let a := row 0 1 0
  let b := row 0 (-1) 1
  let c := row (-1) 0 (-1)
  let ms : Prefix.Marks := [(a,true),(b,true),(c,true)]
  unless opposite 2 [(a,true),(a,false)] && !(opposite 2 [(a,true),(a,true)]) &&
      !(opposite 2 ms) && conflicts 2 ms && !(conflicts 2 [(a,true),(b,true),(c,false)]) &&
      !(conflicts 2 [(a,true),(row 0 (-2) 1,true),(c,true)]) &&
      !(conflicts 2 [(a,true),(b,true),(row 0 0 (-1),true)]) &&
      !(hints 2 [[1,1]]).difference 1 ms && (hints 2 [[1,1,1]]).difference 1 ms do
    throw (IO.userError "changed prefix sign, coefficient, bound or witness width")

open Makoto.S1.Raw.Full.Goal Receipts.Grounded in
private def checkModel (p : Schema.Program) : IO Unit := do
  if Search.recognized p then
    let test := fun (q : Schema.Program) i (xs : List Int) =>
      statement q (.example (.app i (.cons (Search.literal xs) .nil)))
    let missing := {p with specFns := []}
    let changed := {p with specFns := p.specFns.map fun f => {f with params := []}}
    unless test p 0 [3,3,7,11] && test p 0 [] && !(test p 0 [3,7,4,11]) &&
        !(test p 1 [3,3,7,11]) && !(test missing 0 [3,3,7,11]) &&
        !(test changed 0 [3,3,7,11]) && !(issued p (.prop false)) do
      throw (IO.userError "changed order, application identity or specification definition")

open Makoto.S1.Raw.Full.Goal Receipts.Focus in
private def checkBatches : IO Unit := do
  let name (i : Nat) : Makoto.S1.Raw.Full.Goal.Name := .free i .MathInt
  let link (i : Nat) := Term.bin .eq (.var (name i)) (.var (name (i+1)))
  let terms := (List.range 48).map link
  let rows := terms.zipIdx.map (fact (.prop true))
  let selected := batches rows 40 [name 0] []
  unless selected == List.range 40 && batches rows 40 [] [] == [] &&
      batches rows 40 [name 39] (List.range 39) == List.range 40 do
    throw (IO.userError "incomplete dependency chain or excessive premise budget")

private def modeled : Receipts.Modeled := Receipts.Subgoals.total

private def checkMutation (p : Schema.Program) (c : Cert) (g : Ukehi.Claim)
    (raw : Bytes) : IO Unit := do
  let changed := { c with weights := c.weights.map (·.map (fun _ => 0)) }
  let some altered := EvidenceWire.canonical changed | throw (IO.userError "changed wire")
  let some unhandled := EvidenceWire.canonical {c with translation := .thin, steps := [], parts := []} |
    throw (IO.userError "changed selector")
  if modeled.check p unhandled g || modeled.check p altered g ||
      modeled.check p raw (.example (.prop false)) ||
      Receipts.Order.direct unhandled (Receipts.dutyOf g) ||
      Receipts.Order.direct altered (Receipts.dutyOf g) ||
      Receipts.Order.direct raw (Receipts.dutyOf (.example (.prop false))) ||
      Receipts.Agreement.extra unhandled g || Receipts.Agreement.extra altered g ||
      Receipts.Agreement.extra raw (.example (.prop false)) ||
      Receipts.Limits.extra unhandled g || Receipts.Limits.extra altered g ||
      Receipts.Limits.extra raw (.example (.prop false)) ||
      Receipts.Operands.extra unhandled g || Receipts.Operands.extra altered g ||
      Receipts.Operands.extra raw (.example (.prop false)) ||
      Receipts.Consequences.replay unhandled g || Receipts.Consequences.replay altered g ||
      Receipts.Consequences.replay raw (.example (.prop false)) || altered == raw || (EvidenceRead.read altered).isNone || (EvidenceRead.read (raw ++ [10])).isSome ||
      Receipts.Combined.checked altered g ||
      Receipts.assess raw (.example (.prop false)) then
    throw (IO.userError s!"accepted control for {c.id}")

private def readOfuda (dir : System.FilePath) : IO (String × Bytes) := do
  let file ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (file.getObjVal? "base")) |
    throw (IO.userError "invalid base")
  let profile ← IO.ofExcept (do (← (← file.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  return (profile,base)

def main (paths : List String) : IO Unit := do
  checkBatches
  let inputs::receipts::packs := paths | throw (IO.userError "inputs receipts packages")
  checkSelection
  checkSequences
  checkLogic
  checkConjunct
  checkOperands
  checkLimits
  checkAgreement
  checkSplice
  checkOrder
  let mut total := 0
  let mut passed := 0
  let mut checked := 0
  for pack in packs do
    let obs := (← IO.FS.readBinFile (inputs ++ "/" ++ pack ++ ".ukehi")).data.toList
    let core := (← IO.FS.readBinFile (inputs ++ "/" ++ pack ++ ".json")).data.toList
    let some inventory := decode obs | throw (IO.userError (pack ++ " document"))
    let dir := System.FilePath.mk receipts / pack
    let (profile,base) ← readOfuda dir
    let mut rows := []
    for i in [:inventory.goals.length] do
      rows := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rows
    rows := rows.reverse
    let ordinary := ["transfer","octet","mask","codec","divrem","ledger","search","workspace",
      "pair","fill"].contains pack
    let verify := if ordinary then Receipts.Regular.verify else verifyService pack
    let some (d,p,t,ls) := verify core obs profile base rows | do
      let some (d,p,t,ls) := Receipts.audit core obs | throw (IO.userError (pack ++ " observation"))
      let some cs := Receipts.receive d profile base rows | throw (IO.userError (pack ++ " mismatch"))
      unless Receipts.Table.localChecks p t do throw (IO.userError (pack ++ " model or local laws"))
      for (c,i) in cs.zipIdx do
        unless modeled.accepts p rows ls i do
          throw (IO.userError s!"open receipt {pack} {i} {c.id}")
      throw (IO.userError (pack ++ " static checks"))
    if !ordinary then checkService pack d p t ls rows
    checkModel p
    if Receipts.Regular.permits p != ordinary then
      throw (IO.userError (pack ++ " incorrect call route"))
    let privateRows := Discharged.extra t
    for law in privateRows do
      if Raw.Full.Goal.Laws.accepts p { law with claim := .prop false } then
        throw (IO.userError (pack ++ " false internal law"))
    let expected := if pack == "codec" then 1 else if ["mask","ledger"].contains pack then 2 else 0
    unless privateRows.length == expected do throw (IO.userError (pack ++ " internal law count"))
    let some cs := Receipts.receive d profile base rows | throw (IO.userError (pack ++ " mismatch"))
    if cs.length != d.goals.length || (Receipts.receive d profile base rows.reverse).isSome ||
        (Receipts.receive d profile base rows.tail).isSome ||
        (Receipts.receive d profile [] rows).isSome ||
        (Receipts.receive d "" base rows).isSome then throw (IO.userError (pack ++ " controls"))
    let mut ids := []
    let mut considered := 0
    for (c,i) in cs.zipIdx do
      let possible := [.direct,.bounds,.congruence,.contextual,.expanded,.computed,.tree,.focused,
        .integerRelations,.grounded,.sliced,.arithmeticClasses,.frames,.copyStep,.guardedCalculation,
        .components].contains c.translation
      if possible then considered := considered + 1
      let some raw := rows[i]? | throw (IO.userError "missing evidence")
      let some (k,g) := ls[i]? | throw (IO.userError "missing statement")
      unless possible do throw (IO.userError s!"unexpected selector {c.id}")
      unless k.id == c.id do throw (IO.userError "mismatched goal")
      checkMutation p c g raw
      ids := c.id :: ids
      IO.println s!"accepted {pack} {i} {c.id}"
      (← IO.getStdout).flush
    total := total + cs.length
    passed := passed + ids.length
    checked := checked + considered
    IO.println s!"total {pack} {ids.length} of {considered} among {cs.length}"
    (← IO.getStdout).flush
  IO.println s!"Replayed {passed} of {checked} receipts across sixteen selectors among {total} canonical receipts. Rejected zero weights and false conclusions for each success."
