import HostHeapVecFresh

/-! Read the real declaration and run the constructor, move, and initial
    reserve with both allocation outcomes. -/
open Makoto.S1 Schema Raw Full HostBox HostReserve.StaticVec
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []
private def tape : HostLive.Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected vector Core"
  let some p := decodeAll (← IO.FS.readBinFile path).data.toList | failCase "canonical Core"
  let some f := p.fns[6]? | failCase "caller"
  let some (first::second::third::_) := f.body | failCase "body"
  let .Call (some src) (.Fn maker) [] [] := first.kind | failCase "constructor"
  let .Let dst (.Use (.Move tmp)) := second.kind | failCase "move"
  let .Call (some l) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] := third.kind | failCase "reserve"
  unless src == tmp && dst == j && Calls.gentle f third.kind do failCase "path"
  let st := Static.begin f
  let some u := build p f st src maker | failCase "static construction"
  let some v := relocate p f u src j | failCase "static move"
  let some z := check p f v l i j o | failCase "static reserve"
  unless z.ready ⟨l,[]⟩ && z.ready ⟨j,[]⟩ && !z.ready ⟨src,[]⟩ do failCase "destination flags"
  if (build p f st src i).isSome || (build p f st j maker).isSome ||
      (relocate p f st src j).isSome || (check p f u l i j o).isSome then
    failCase "static control"
  let some initialStore := Calls.prepare p f [number 17 .Usize] | failCase "caller argument"
  let calls := Calls.boot f 6 initialStore ⟨20,2⟩
  let mem : Memory obs := ⟨⟨calls,Effects.World.finite [],tape⟩,7,[75,76]⟩
  for granted in [false,true] do
    let run := HostReserve.perform (obs := obs) (fun _ => granted) p
    let .ok one := run mem first.kind | failCase "construction"
    let r := one.data.host.calls.live.store
    unless r.locals[src]? == some emptyVec && one.data.next == 7 &&
        one.data.stock == [75,76] && r.ids.isEmpty do failCase "new allocation"
    let .ok two := run one.data second.kind | failCase "relocation"
    let q := two.data.host.calls.live.store
    unless q.locals[src]? == some Full.empty && q.locals[j]? == some emptyVec &&
        two.data.next == 7 && two.data.stock == [75,76] && storage q j do failCase "relocation result"
    let .ok three := run two.data third.kind | failCase "growth"
    let t := three.data.host.calls.live.store
    let expected := if granted then Value.node (.vec (some 75) 2) [] else emptyVec
    unless t.locals[j]? == some expected && t.locals[l]? == some (Full.bit granted) &&
        storage t j && three.data.next == 8 && three.data.stock == (if granted then [76] else [75,76]) &&
        t.retired.isEmpty && Calls.shape p three.data.host.calls do failCase "reserve result"
  IO.println "Static vector creation, 2 constructor and move traces, 2 reserve answers, 4 edits rejected"
