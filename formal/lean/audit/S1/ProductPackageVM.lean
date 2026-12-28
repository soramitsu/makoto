import ProductPackage

/-! Run the same verifier as the package theorem. In addition, compare the
    complete unfiltered questions to the archived Ukehi questions. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Product
open Schema NativeProof
deriving instance BEq for RawGround.Form, RawGround.Raw, Cert.Question

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def run (bytes : List UInt8) (rows : List (List Input)) (questions : List Cert.Question) : IO Unit := do
  let some p := verify combined bytes rows | fail "package refused"
  let some i := p.fns.findIdx? (·.name.name = "product") | fail "missing product"
  let some f := p.fns[i]? | fail "missing function"
  let some gs := goals p f | fail "no obligations"
  let some inputs := rows[i]? | fail "missing row"
  unless gs.length == 18 && inputs.length == gs.length && questions.length == gs.length do
    fail "wrong number of certificates or goals"
  for ((a,g),expected) in (inputs.zip gs).zip questions do
    let some q := Cert.question (a.ids g) (fun _ => true) 32 g | fail "no question"
    unless q == expected do fail s!"different Ukehi question for {a.expected.id}"

  let x::y::_ := inputs | fail "too few receipts"
  let g::h::_ := gs | fail "too few obligations"
  if (verify combined (bytes ++ [0]) rows).isSome then fail "trailing Core byte"
  if table combined p rows.tail then fail "missing function"
  if table combined p ([x]::rows.tail) then fail "proof for signature"
  if table combined p (rows.set i []) then fail "missing product proofs"
  if row combined [x] [g,h] then fail "missing final receipt"
  if row combined [x,y] [g] then fail "extra receipt"
  if row combined [{x with bytes := y.bytes}] [g] then fail "swapped bytes"
  if row combined [{x with expected := {x.expected with id := "other"}}] [g] then fail "wrong identity"
  if row combined [{x with route := .bounds}] [g] then fail "wrong selector"
  IO.println s!"{p.fns.length} function rows, {gs.length} obligations and Ukehi questions, 9 controls refused"

end Makoto.S1.Raw.Full.Goal.Package.Product
