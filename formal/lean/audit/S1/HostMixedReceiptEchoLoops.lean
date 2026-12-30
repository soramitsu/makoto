import HostMixedReceiptEchoCalls

/-! Preserve the read at the opened invariant index. The shift also
    needs the updated byte and the read at the offset. The digit loop
    uses a separate decimal result, index and two selected bytes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.EchoPlan
open ContextPlan

def low := Term.int 0
def unit := Term.int 1
def bounded (t : Term) (limit : Int) := [low.le t,t.le (.int limit)]
def digit (x : Term) := ((Term.int 48).le x).and (x.le (.int 57))

def unaffected (g : Obligation) : Obligation :=
  let v := Named.arg g
  let s := Named.symbol g
  let k := v 1
  let used := v 2
  let n := (v 0).len
  let size := (v 7).len
  let i := v 8
  let j := s 0
  let moved := s 1
  let before := s 2
  let after := s 3
  let original := s 4
  let line := s 5
  let count := minus used k
  let next := plus i unit
  let fromIndex := plus i k
  let offset := plus j k
  let test := Term.test false (i.lt count)
  let same := i.eq j
  let hs := Named.limited n ++ Named.limited k ++ Named.limited used ++
    [k.le used,used.le n,(v 3).eq low,.prop true,.prop true,(v 4).eq count] ++ Named.limited count ++
    [(v 5).eq count] ++ Named.limited count ++ [(v 6).eq low,.prop true,.prop true] ++
    Named.limited size ++ Named.limited i ++ [size.eq n,low.le i,i.le count,
    (v 9).eq test,test.eq .yes,(v 10).eq i] ++ Named.limited i ++
    [(v 11).eq next] ++ Named.limited next ++ [(v 12).eq next] ++ Named.limited next ++
    [(v 13).eq i] ++ Named.limited i ++ [i.lt size,(v 14).eq fromIndex] ++
    Named.limited fromIndex ++ [(v 15).eq fromIndex] ++ Named.limited fromIndex ++
    [fromIndex.lt size,(v 16).eq moved] ++ bounded moved 255 ++
    [(v 17).len.eq size] ++ Named.limited size ++
    [low.le next,next.le count,(plus next k).le j,j.lt used,
     (inside j i).imp (before.eq line),((fromIndex.le j).and (j.lt used)).imp (before.eq original),
     (inside j next).imp (after.eq line),(j.eq fromIndex).imp (before.eq moved),
     either (inside j size) (before.eq low),
     either (same.and (after.eq moved)) (same.not.and (after.eq before)),
     either (inside j n) (original.eq low),(offset.eq j).imp (line.eq original),
     either (inside offset n) (line.eq low)]
  { g with binders := Named.extend g 6, hyps := hs, claim := after.eq original }

def decimalBounds (i value : Term) : List Term :=
  [(i.eq low).imp (value.eq low)] ++
  (List.range' 1 4).map (fun k => (i.le (.int (Int.ofNat k))).imp (value.le (.int (10^k - 1)))) ++
  [value.le (.int 99999)]

/-- The parser leaves gaps in the original variable identifiers.
    Read the declared name at each slot without renumbering it. -/
def slot (g : Obligation) (i : Nat) : Term :=
  .var ((g.binders[i]?.map Var.name).getD (.free i .MathInt))

def parser (g : Obligation) : Obligation :=
  let v := slot g
  let s := Named.symbol g
  let n := (v 0).len
  let i := v 14
  let value := s 0
  let j := s 1
  let observed := s 2
  let current := s 3
  let empty := Term.test false (n.eq low)
  let short := empty.eq .yes
  let longer := empty.eq .no
  let limit := Term.test false (.bin .gt (v 4) (.int 5))
  let test := Term.test false (i.lt n)
  let next := plus i unit
  let below := Term.test false (current.lt (.int 48))
  let above := Term.test false (.bin .gt current (.int 57))
  let small := below.eq .yes
  let large := below.eq .no
  let ten := Term.bin .mul value (.int 10)
  let diff := minus current (.int 48)
  let updated := plus ten diff
  let word := fun t => bounded t 4294967295
  let byte := fun t => bounded t 255
  let hs := Named.limited n ++ [(v 1).eq n] ++ Named.limited n ++
    [(v 2).eq empty,either short longer,short.imp ((v 3).eq .yes),longer.imp ((v 4).eq n),
     longer.imp (Named.bounded (v 4)),longer.imp ((v 5).eq limit),longer.imp ((v 6).eq (v 5)),
     short.imp ((v 7).eq (v 3)),longer.imp ((v 7).eq (v 6)),(v 7).eq .no,
     (v 8).eq low,.prop true,.prop true,(v 9).eq low,.prop true,.prop true,(v 10).eq n] ++
    Named.limited n ++ [(v 11).eq n] ++ Named.limited n ++ [(v 12).eq low,.prop true,.prop true] ++
    word (v 13) ++ Named.limited i ++ [low.le i,i.le n,(v 13).eq value] ++ decimalBounds i value ++
    [(v 15).eq test,test.eq .yes,(v 16).eq i] ++ Named.limited i ++
    [(v 17).eq next] ++ Named.limited next ++ [(v 18).eq next] ++ Named.limited next ++
    [(v 19).eq i] ++ Named.limited i ++ [i.lt n,(v 20).eq current] ++ byte current ++
    [(v 21).eq below,either small large,small.imp ((v 22).eq .yes),large.imp ((v 23).eq above),
     large.imp ((v 24).eq (v 23)),small.imp ((v 25).eq (v 22)),large.imp ((v 25).eq (v 24)),
     (v 25).eq .no,(v 26).eq ten] ++ word ten ++ [(v 27).eq diff] ++ byte diff ++
    [(v 28).eq diff] ++ word diff ++ [(v 29).eq updated] ++ word updated ++
    [(v 30).eq updated] ++ word updated ++
    [low.le next,next.le n,low.le j,j.lt next,(inside j i).imp (digit observed),
     defaultAt j n observed,(i.eq j).imp (current.eq observed)]
  { g with binders := Named.extend g 4, hyps := hs, claim := digit observed }

def loops (g : Obligation) : Option Obligation := do
  let .all j .MathInt body := g.claim | none
  let v := slot g
  let index := Term.var (.bound j)
  let get := fun i => Term.get (.Int .U8) (v i) index
  let later := ((plus (v 12) (v 1)).le index).and (index.lt (v 2))
  if body = later.imp ((get 17).eq (get 0)) then some (unaffected g)
  else if body = (inside index (v 18)).imp (digit (get 0)) then some (parser g)
  else none

theorem outsideWrite {i j k : Int} (nonnegative : 0 ≤ k) (later : i+1+k ≤ j) :
    i ≠ j ∧ i+k ≤ j := by
  omega

theorem digitStep {i j b c : Int} (lo : 0 ≤ j) (hi : j < i+1)
    (old : 0 ≤ j ∧ j < i → 48 ≤ b ∧ b ≤ 57)
    (same : i = j → c = b) (fresh : 48 ≤ c ∧ c ≤ 57) : 48 ≤ b ∧ b ≤ 57 := by
  by_cases h : i = j
  · rw [← same h]
    exact fresh
  exact old ⟨lo,by omega⟩

end Receipts.EchoPlan

#print axioms Receipts.EchoPlan.outsideWrite
#print axioms Receipts.EchoPlan.digitStep
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
