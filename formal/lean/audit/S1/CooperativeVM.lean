import RawPackage
import CooperativeCore
import CooperativeSchedule
import CooperativeCells
import CooperativeLife

open Makoto.S1 Makoto.S1.Cooperative

private def codes : Codes Int := ⟨0,-3,-2⟩

private def initial (id k : Nat) : Meta Int :=
  let m : Meta Int := {id}
  match k with
  | 1 => m.woken 71
  | 2 => {m with wait := .park none}
  | 3 => {m with wait := .park (some 5)}
  | 4 => {m with wait := .sleep 5}
  | 5 => {m with wait := .sleep 1}
  | 6 => {m with wait := .join 7}
  | 7 => {m with result := some 73}
  | 8 => {m with wait := .sleep never}
  | 9 => {m with wait := .park (some 0)}
  | _ => m

private def dispatchRow (s n : Nat) : String :=
  let pool : Queue Int Int := (List.range 3).map fun i => ⟨initial (i+1) ((n / 10^i) % 10),93⟩
  let now := s % 9
  let seed := BitVec.ofNat 64 s
  match pick seed pool with
  | none => s!"s {s} {n} 0 -1 {now} {s}"
  | some p =>
    let x := running codes (fun _ y => y) p
    s!"s {s} {n} {x.status.id} {x.continuation} {clock now p} {p.seed.toNat}"

private def row (m : Meta Int) (v : Option Int) : String :=
  let (k,d) := match m.wait with
    | .ready => (0,0)
    | .park d => (1,d.getD never)
    | .sleep d => (2,d)
    | .join i => (3,i)
  s!"{k} {d} {m.permit.toNat} {m.cancelled.toNat} {v.getD (-1)}"

private def signals (m : Meta Int) : Nat → Nat → Meta Int
  | 0,_ => m
  | f+1,x =>
    if x ≤ 1 then m
    else signals (if x % 2 = 0 then cancel codes m else unpark codes m) f (x / 2)

private def atomicRow (k a b u : Nat) : String :=
  let w := BitVec.ofNat 8
  let x := w a
  let op : Tasks.Atomic Int (BitVec 8) := match k with
    | 0 => .load (fun z => z.toNat)
    | 1 => .store (w b) (-4)
    | 2 => .swap (w b) (fun z => z.toNat)
    | 3 => .compareExchange (w b) (w u) (fun z => z.toNat)
    | _ => .fetchAddWrap (w b) (fun z => z.toNat)
  let h : Cells.Store (BitVec 8) := Cells.write (fun _ => none) 1 (some (some x))
  match Cells.atomic (· + ·) h 1 op with
  | none => "err"
  | some (r,h') =>
    match Cells.take h' 1 with
    | none => "err"
    | some (val,after) => if (after 1).isSome then "err" else s!"a {k} {a} {b} {u} {val.toNat} {r}"

private def lockRow (x : Nat) : Option String := do
  let h : Cells.Store Nat := Cells.write (fun _ => none) 1 (some (some x))
  let (a,held) ← Cells.lock h 1
  guard (Cells.lock held 1).isNone
  let released ← Cells.unlock held 1 (255 - x)
  guard (Cells.unlock released 1 0).isNone
  let (b,t) ← Cells.take released 1
  guard (t 1).isNone
  return s!"k {x} {a} {b}"

private def life (seq ret : Nat) : Option String := do
  let right : Lifecycle.Command Nat := if seq < 2 then .join 1 else .detach 1
  let endWorker := Lifecycle.Command.finish ret
  let first := if seq % 2 = 0 then right else endWorker
  let last := if seq % 2 = 0 then endWorker else right
  let (mid,_) ← Lifecycle.process (Lifecycle.fields (.live 1)) first
  let (after,obs) ← Lifecycle.process mid last
  guard (!after.existsNow && (Lifecycle.process after (.join 1)).isNone)
  let n : Int := match obs with | .returned _ x => x | _ => -1
  return s!"l {seq} {ret} {mid.result.isSome.toNat} {n}"

/-- In the test program the parent joins the first worker immediately.
    The first worker to finish leaves exactly one printing worker. Further
    scheduling of the parent cannot change the order of the digits. -/
private def pair (s : Nat) : String :=
  let (u,x) := draw (BitVec.ofNat 64 s)
  let (v,y) := draw u
  let a := x.toNat % 2 + 1
  let b := y.toNat % 2 + 1
  let c := if a = b then 3 - a else (draw v).2.toNat % 2 + 1
  let d := 6 - a - b - c
  s!"r {s} {a}{b}{c}{d}6"


/-- The compiled Core fixture has two workers. Dynamic integer values are
    supplied by the fixture oracle, while PCs, switches, spawn, result
    delivery and all scheduler choices run through Network.tick. -/
private def fixture {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (seed : Nat) : Option String := do
  let mut s : Network.System C Int := Network.initial cur p (← p.entry) (BitVec.ofNat 64 seed)
  let mut target := 2
  let mut digits := ""
  for _ in [:64] do
    match s.pool.stop with
    | .returned _ => return s!"r {seed} {digits}"
    | .live => pure ()
    | _ => return ← none
    let i := s.pool.current.id
    let cfg ← s.stack i
    let vals := s.pool.log.filterMap fun
      | (1,.data v) => some v
      | _ => none
    let answer : Network.Answer Int := ⟨{},true,target,2 * ((i: Int)-1),0,(·+·)⟩
    if let .block code :: _ := cfg.live.stack then
      if let some (stmt,_) := cur.fetch code then
        if let .Call _ (.Fn fid) _ _ := stmt.kind then
          match (← p.fns[fid]?).intrinsic with
          | some .PrintUint =>
            digits := digits ++ toString (if i = 1 then vals.sum else (i:Int)-1)
          | some (.Sync .TaskJoin) => target := target + 1
          | _ => pure ()
    s := Network.tick cur p ⟨512,64⟩ codes s answer
  none

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected Core")
  let some prog := Raw.decode (← IO.FS.readBinFile file).data.toList | throw (IO.userError "decode")
  for s in [0,1,462,2^63,never] do
    for n in [:1000] do IO.println (dispatchRow s n)
  for k in [:3] do
    for now in [0,1,5,never-1,never] do
      for d in [0,1,4,5,6,never-1,never] do
        for f in [:4] do
          let m : Meta Int := {id := 1,permit := f%2 == 1,cancelled := f ≥ 2}
          let (t,v) := if k = 0 then park codes now d m else sleep codes now d (k == 2) m
          IO.println s!"p {k} {now} {d} {f} {row t v}"
  for k in [:10] do
    for n in [1:256] do
      let t := signals (initial 2 k) 8 n
      IO.println s!"h {k} {n} {row t t.wake}"
  let xs := [0,1,127,128,255]
  for k in [:5] do
    for a in xs do
      for b in xs do
        for u in xs do IO.println (atomicRow k a b u)
  for i in [:256] do IO.println ((lockRow i).getD "err")
  for seq in [:4] do
    for ret in [:64] do IO.println ((life seq ret).getD "err")
  for s in [:256] do
    let expected := pair s
    unless fixture Raw.machine prog s == some expected && fixture Raw.source prog s == some expected do
      throw (IO.userError s!"seed {s} mismatch {fixture Raw.machine prog s}")
    IO.println expected
