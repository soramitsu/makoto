import HostStaticWP
import HostStaticSequence
import HostReadyInputs

/-! Exercise the static prefix checker and symbolic walk on the same
    repeated host statement with the caller's actual shared views. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192

private def inputs (f : Func) (s : Store) (args : List Arg) : Static.St × Sym := Id.run do
  let mut st := ScalarReady.snapshot s
  let terms := f.locals.zipIdx.map fun (d,j) =>
    if (s.locals[j]?).any (·.live) then some (Term.var (.free j d.ty)) else none
  let mut facts := []
  for arg in args do
    if let .Shared ⟨j,[.Range lo hi]⟩ := arg then
      let some d := f.locals[j]? | continue
      let read := fun (k : Nat) => (terms[k]?.join).getD (Term.int 0)
      st := {st with index := (.Range lo hi,⟨j,[]⟩,RangeReady.extent d.ty) :: st.index}
      facts := facts ++ [(read lo).range .Usize,(read lo).le (read hi),(read hi).le (read j).len]
  return (st,{cur := terms,facts})

private def inspect (path name : String) (count outputs : Nat) : IO Unit := do
  let p ← program path
  unless p.package == name do failCase s!"expected {name}"
  let mut accepted := 0
  let mut protectedSlots := 0
  for (f,i) in p.fns.zipIdx do
    let some code := f.body | continue
    for stmt in gather code do
      unless Machine.marked p stmt.kind do continue
      let label := s!"{name} {f.name.name} {stmt.site}"
      let .Call (some dst) (.Fn _) args [] := stmt.kind | failCase s!"unsupported {label}"
      let s := Trial.initial f dst args
      let (st,σ) := inputs f s args
      let views := Calls.viewsOf f
      let m : Calls.State := {live := {fid := i,store := s,views},input := Calls.noInput}
      unless Calls.shape p m && s.tickets.all (fun t =>
          f.locals[t.dst]?.any fun d => decide (d.ty = .Int .Usize)) do failCase s!"types {label}"
      let some (_,a) := Machine.check p m stmt.kind | failCase s!"dispatch {label}"
      let xs := [stmt,stmt]
      let some after := HostQuestions.staticBlock p f views xs st | failCase s!"static {label}"
      unless decide (StaticSite.sequence p f views xs st = some after) do
        failCase s!"different instruction check {label}"
      let afterOne := StaticWrite.after st dst a.slot
      unless decide (after = afterOne) do failCase s!"changed second output {label}"
      let n := f.locals.length
      let some o := HostQuestions.block p f [] none xs n (List.replicate n 0) σ |
        failCase s!"generation {label}"
      let some τ := o.next | failCase s!"no successor {label}"
      unless o.used == (if a.slot.isSome then 10 else 4) && τ.cur.length == n &&
          τ.low (n+o.used) && o.exits.isEmpty do failCase s!"successor {label}"
      for j in dst :: a.slot.toList do
        let changed := {m with live := {m.live with views := j :: views}}
        if (HostQuestions.staticBlock p f (j :: views) xs st).isSome ||
            (Machine.check p changed stmt.kind).isSome then failCase s!"unprotected {label}"
        protectedSlots := protectedSlots + 1
      accepted := accepted + 1
  unless accepted == count && protectedSlots == count + outputs do
    failCase s!"coverage {name} {accepted} {protectedSlots}"
  IO.println s!"{name} {accepted} two-call blocks, {protectedSlots} protected destinations"

def main (args : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := args | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 1 1
  inspect files "files" 10 3
  inspect echo "echo" 9 3
  inspect tls "tls" 34 11
  inspect crypto "crypto" 3 3
