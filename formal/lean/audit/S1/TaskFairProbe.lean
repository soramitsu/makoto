import TaskFairStarvation

/-! Compare the ticket rule against independent finite rounds, including late IDs. -/
open Makoto.S1.Tasks.Fair

def main : IO Unit := do
  let expected := (List.range 50).flatMap fun d => (List.range (d+1)).reverse.map (·,d)
  let actual := (List.range expected.length).map ticket
  unless actual == expected do throw (IO.userError "ticket order")
  for i in [1:50] do
    let late := actual.filter fun t => t.2 ≥ i && t.1 == i
    unless late.length == 50 - i do throw (IO.userError "missed turn")
    let changed := actual.map fun t => if t.1 == i then (0,t.2) else t
    if changed == expected then throw (IO.userError "lost ID undetected")
  IO.println "50 rounds, 1275 tickets, 49 dropped-ID controls"
