import HostHeapHandoffEntry

/-! Observe every owner table in the compiled wrappers. The same
    recipient runs with zero, one or two retained caller aliases.
    Its local 2 collides with the unshifted caller's item slot. -/
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def iface : Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩

private def childPath (saved : List Nat) : List (Bool × List Nat) :=
  let parked := saved.map (3+·)
  ([[0],[1,0],[2,0],[0],[]].map fun xs => (true,xs ++ parked)) ++ [(false,saved)]

private def caller (roots : List (List Nat)) := roots.map fun xs => (false,xs)

private def path : Nat → List (Bool × List Nat)
  | 6 => caller [[1],[2],[3,2],[4,2]] ++ childPath [2] ++ caller [[],[],[]]
  | 7 => caller [[1],[2]] ++ childPath [] ++ caller [[],[]]
  | _ => caller [[1],[2],[3,2],[4,2],[5,4,2],[6,4,2]] ++ childPath [6,2] ++ childPath [2] ++
      childPath [] ++ caller [[],[]]

private def exercise (p : Schema.Program) (fid count : Nat) : IO Unit := do
  let x := boxed 57 (number (-(2^63 : Int)) .I64)
  for grant in [false,true] do
    let expected := if grant then path fid else caller [[1],[],[],[]]
    let required := expected.length-1
    unless required == ticks count grant do failCase "cost"
    let o : Heap.Oracle := fun i => if i == 41 then grant else !grant
    for depth in [0,1,2,4] do
      for steps in [0,1,required-1,required,required+4] do
        for fuel in [0,1,required,required+1,required+4] do
          let q : HostReserve.VC.Input :=
            ⟨fid,[x],⟨steps,depth⟩,fuel,41,Effects.World.finite [],Calls.noInput⟩
          let enough := depth ≥ 2 && steps ≥ required && fuel > required
          match enter p iface q o with
          | .rejected .limit .. => if enough then failCase "unexpected cutoff"
          | .rejected .. => failCase "invalid handoff"
          | .success out =>
            let fresh := List.range' 58 fuel
            let paid := if grant then [58,57] else [57]
            let actual := out.history.map fun s => (s.child.isSome,s.mem.roots)
            unless enough && out.state.ticks == required && actual == expected &&
                out.state.saved.isEmpty && out.state.live.fid == fid &&
                out.value == Full.unit && out.memory.child.isNone &&
                out.memory.mem.cells.isEmpty && out.memory.mem.data.store.retired == paid do
              failCase s!"execution {fid} {grant} {steps} {fuel}"
            for s in out.history do
              let t := s.mem
              let active := grant && !t.roots.isEmpty
              unless t.data.next == 42 && t.data.store.ids.isEmpty &&
                  t.data.stock == (if grant then fresh.tail else fresh) &&
                  t.data.store.retired == (if active then [] else paid) &&
                  t.cells.flatMap Entry.ids == (if active then paid else []) &&
                  t.books.mergeSort == 57::fresh do
                failCase s!"lifetime {fid} {grant} {steps} {fuel}"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected handoff Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  for i in [6,7,8] do
    let some (p,f,r,count) := verify bs iface i | failCase s!"entry {i}"
    if (HostReserve.Shared.Alias.acceptsBody p f iface).isSome then failCase "local alias"
    exercise p i count
    let some g := p.fns[5]? | failCase "callee"
    let some [clone,move,drop,finish,ret] := g.body | failCase "callee body"
    let some alloc := p.fns[r.callee]? | failCase "allocator"
    let edits := [{g with body := some [clone,move,drop,ret]},
      {g with body := some [clone,move,finish,finish,ret]},
      {g with body := some [finish,clone,move,drop,ret]},
      {g with body := some [clone,move,drop,finish]},
      {g with body := some [{clone with kind := pass 5 0},ret]},
      {g with body := some [clone,move,{drop with kind := .Drop ⟨5,[]⟩},finish,ret]},
      {g with params := []},{g with ret := .Int .U8},{g with effects := [.Alloc]},
      {g with ensures := alloc.ensures},{g with locals := f.locals}]
    for edit in edits do
      if (check {p with fns := p.fns.set 5 edit} f iface).isSome then failCase s!"callee {i}"
    let some call := r.arm.find? fun stmt => (user stmt.kind).isSome | failCase "call"
    let some (_,src) := user call.kind | failCase "slot"
    let wrong := [pass 5 0,pass 5 99,pass 9 src,pass 999 src,
      .Call none (.Fn 5) [.Value (.Copy src)] [],.Call (some 1) (.Fn 5) [.Value (.Move src)] []]
    for bad in wrong do
      let arm := r.arm.map fun s => if s.site == call.site then {s with kind := bad} else s
      let alt := {f with body := some ({r with arm := arm} : HostReserve.Shared.Alias.Body).code}
      if (check p alt iface).isSome then failCase s!"caller {i}"
    let arm := r.arm.flatMap fun s => if s.site == call.site then [s,s] else [s]
    let alt := {f with body := some ({r with arm := arm} : HostReserve.Shared.Alias.Body).code}
    if (check p alt iface).isSome then failCase "double handoff"
  if (verify (bs ++ [0]) iface 6).isSome || (verify bs iface 5).isSome ||
      (verify bs {iface with spelling := "Box<u64>"} 6).isSome then failCase "closure"
  IO.println "Shared handoffs, 3 callers, 5 direct sites, 600 budgets and 57 edits rejected"
