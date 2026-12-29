import HostCellMinimumGuard

/-! Frame must enter the body at least once. Its nonempty input
    comes from the same read that established a complete line. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

namespace Frame

def Shape.outer (h : Shape) : Tail := [.block ⟨h.code,2⟩]
def Shape.guardAt (h : Shape) : Tail := .loop h.loop .head false :: h.outer
def Shape.visit (h : Shape) : Tail :=
  .block ⟨h.body,0⟩ :: .loop h.loop .body false :: h.outer

def here (c : Config Raw.Window) (n : Nat) (stack : Tail) : Config Raw.Window :=
  ⟨⟨20,stack,false,false⟩,c.saved,c.ticks+n⟩

variable {p : Schema.Program} {f : Func} {m u : Mem} {xs : List Int} {h : Shape}
    {c z : Config Raw.Window}

theorem enters (ok : Initial p f m xs) (start : c.live = Raw.start Raw.machine 20 h.code)
    (run : Ran p f c m z u) :
    Ran p f (here c 8 h.visit) (valid m xs) z u := by
  let x := here c 1 [.block ⟨h.code,1⟩]
  let y := here c 2 (.loop h.loop .top true :: h.outer)
  let j := here c 3 (.block ⟨h.head,0⟩ :: h.guardAt)
  let k := here c 4 (.block ⟨h.head,1⟩ :: h.guardAt)
  let l := here c 5 (.block ⟨h.head,2⟩ :: h.guardAt)
  let back : Tail := .block ⟨h.head,3⟩ :: h.guardAt
  let a := here c 6 (.block ⟨h.yes,0⟩ :: back)
  let b := here c 7 (.block ⟨h.yes,1⟩ :: back)
  let d := here c 8 (.block ⟨h.yes,2⟩ :: back)
  let e := here c 8 back
  let g := here c 8 h.guardAt
  have runx : Ran p f x (zeros m) z u := by
    apply run.next (a := {})
    · rw [start]; exact initial ok
    · intro live
      simp only [start,Raw.start,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.code,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have runy : Ran p f y (zeros m) z u := by
    apply runx.next (a := {})
    · exact beginLoop ok h
    · intro live
      simp only [x,here,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.code,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have runj : Ran p f j (zeros m) z u := by
    apply runy.next (a := {})
    · rfl
    · intro live
      simp only [y,here,Raw.step,Raw.dispatch,Raw.phaseStep] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have runk : Ran p f k (length m xs) z u := by
    apply runj.next (a := {})
    · exact bytes ok
    · intro live
      simp only [j,here,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.head,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have runl : Ran p f l (first m xs) z u := by
    apply runk.next (a := {})
    · exact nonempty ok
    · intro live
      simp only [k,here,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.head,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have runa : Ran p f a (first m xs) z u := by
    apply runl.next (a := {condition := true})
    · exact branch ok h
    · intro live
      simp only [l,here,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.head,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have runb : Ran p f b (second m xs) z u := by
    apply runa.next (a := {})
    · exact within ok
    · intro live
      simp only [a,here,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.yes,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have rund : Ran p f d (valid m xs) z u := by
    apply runb.next (a := {})
    · exact guardValue ok
    · intro live
      simp only [b,here,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Shape.yes,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have pop : Ran p f e (valid m xs) z u := rund.next (a := {}) rfl (fun _ => rfl) rfl
  have left : Ran p f g (valid m xs) z u := pop.next (a := {}) rfl (fun _ => rfl) rfl
  exact left.next (a := {condition := true}) (taken ok) (fun _ => rfl) rfl

theorem frameCost (ok : Initial p f m xs) (start : c.live = Raw.start Raw.machine 20 h.code)
    (bound : cert p 24 6 h.visit = true) (run : Ran p f c m z u) :
    c.ticks + 14 ≤ z.ticks := by
  obtain ⟨_,path⟩ := enters ok start run
  exact lower (c := here c 8 h.visit) (need := 6) bound path

#print axioms enters
#print axioms frameCost
end Frame
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
