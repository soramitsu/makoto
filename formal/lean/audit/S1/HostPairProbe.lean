import HostPair

/-! Test the source and the proof table independently. This probe consumes
    Core bytes only. It makes no claim about a serialized receipt. -/
open Makoto.S1 Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def require (b : Bool) (what : String) : IO Unit :=
  unless b do throw (IO.userError what)

private def examples (p : Schema.Program) (signs : List Bool) (count : Nat) : IO Unit := do
  require (p.examples.map (·.positive) == signs && ArrayExamples.declarations p) "declarations"
  let mut n := 0
  for e in p.examples do
    let some qs := ExampleGoals.questions p e | throw (IO.userError "questions")
    n := n + qs.length
    require (!(ArrayExamples.check p {e with positive := !e.positive})) "reversed polarity"
    require (!(ArrayExamples.check p {e with args := []})) "missing arguments"
  require (n == count) s!"expected {count} questions, got {n}"

private def edits (p : Schema.Program) : IO Unit := do
  let mut changed := 0
  let mut weakened := 0
  for (f,i) in p.fns.zipIdx do
    if f.body.isNone then continue
    let some gs := goals p f | throw (IO.userError "goals")
    let some rs := PairRows.rows[i]? | throw (IO.userError "absent row")
    require (rs.length == gs.length) "count"
    for (g,r) in gs.zip rs do
      require (ArrayRecipe.replay.check r g) "original"
      require (!(ArrayRecipe.replay.check r {g with claim := .prop false})) "changed formula"
      changed := changed + 1
      for h in r.hyps do
        let less := g.hyps.filter fun t => decide (t ≠ h)
        require (!(ArrayRecipe.replay.check r {g with hyps := less})) "missing premise"
        weakened := weakened + 1
  require (changed == 12 && weakened == 27) s!"tested {changed} rows and {weakened} premises"
  require (!(Package.table ArrayRecipe.replay p PairRows.rows.dropLast)) "truncated table"
  require (!(Package.table ArrayRecipe.replay p (PairRows.rows.reverse))) "reversed rows"

private def controls : IO Unit := do
  let b : Term := .var (.bound 0)
  let quant := fun t => Term.all 0 .MathInt (.bin .imp
    (.bin .and (.bin .le (.int 0) b) (.bin .lt b t)) (.bin .lt b (.int 3)))
  let eval := fun t => (ArrayExamples.evaluate 128 none t).map Subtype.val
  require (eval (quant (.int 3)) == some true) "finite universal"
  require (eval (quant (.int 4)) == some false) "last counterexample"
  require (eval (quant b) == none) "index-dependent upper bound"
  require (eval (.not (quant (.int 65))) == none) "over limit under negation"
  require (eval (.not (.all 0 .MathInt (.bin .lt b (.int 2)))) == none) "unguarded negation"

def main (paths : List String) : IO Unit := do
  let [pair,fill] := paths | throw (IO.userError "expected pair/core.json fill/core.json")
  let bs := (← IO.FS.readBinFile pair).data.toList
  let some p := PairRows.verify bs | throw (IO.userError "pair")
  require (PairRows.verify (bs ++ [32])).isNone "noncanonical Core"
  examples p [true,false] 8
  edits p
  let fs := (← IO.FS.readBinFile fill).data.toList
  let some tree := jsonAt (fs.length+1) fs | throw (IO.userError "fill syntax")
  require (Windows.CoreBytes.encode (fs.length+1) tree == some (packQuick fs)) "fill bytes"
  let some q := Schema.decode tree | throw (IO.userError "fill")
  examples q [true,true,false,false] 12
  controls
  IO.println "Pair checked 12 body goals and rejected 12 formula, 27 premise, 2 table and 1 Core edits."
  IO.println "Pair and Fill checked 20 example questions, 12 example edits and 5 quantifier controls."
