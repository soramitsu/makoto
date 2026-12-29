import HostCellMinimumData

/-! Count the sender's mandatory prefix from the real nested
    activation. No send reply is inspected by this lower bound. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {c d z : Config Raw.Window} {a : Advice} {m v u : Mem}
    {k : Nat} {f : Func} {h : Header}

theorem Ran.next (run : Ran p f c m z u)
    (eff : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m c.live.stack =
      .ok ⟨v,a,none⟩)
    (control : (Raw.step Raw.machine p root.budget a c).status = .running →
      (Raw.step Raw.machine p root.budget a c).state = d)
    (same : d.saved = c.saved) :
    Ran p f d v z u := by
  obtain ⟨_|n,ran⟩ := run
  · contradiction
  obtain ⟨v',a',at',live,rest⟩ := unfoldRun ran
  rw [eff] at at'
  cases at'
  rw [control live] at rest
  rcases rest with ⟨fewer,_⟩|done
  · rw [same] at fewer; exact (Nat.lt_irrefl _ fewer).elim
  · exact ⟨_,done⟩

def Header.outer (h : Header) : Tail := [.block ⟨h.code,2⟩]
def Header.guardAt (h : Header) : Tail := .loop h.loop .head false :: h.outer
def Header.sent (h : Header) : Tail :=
  .block ⟨h.body,0⟩ :: .loop h.loop .body false :: h.outer

def atSender (c : Config Raw.Window) (n : Nat) (stack : Tail) : Config Raw.Window :=
  ⟨⟨5,stack,false,false⟩,c.saved,c.ticks+n⟩

theorem enters (ok : Input p f m k) (start : c.live = Raw.start Raw.machine 5 h.code)
    (run : Ran p f c m z u) :
    Ran p f (atSender c 4 h.sent) (enabled m) z u := by
  let x := atSender c 1 [.block ⟨h.code,1⟩]
  let y := atSender c 2 (.loop h.loop .top true :: h.outer)
  let s := atSender c 3 (.block ⟨h.head,0⟩ :: h.guardAt)
  let t := atSender c 4 (.block ⟨h.head,1⟩ :: h.guardAt)
  let g := atSender c 4 h.guardAt
  have a : Ran p f x (cleared m) z u := by
    apply run.next (a := {})
    · rw [start]; exact setup ok
    · intro live
      simp only [Raw.step,start,Raw.start,Raw.dispatch,Raw.machine,Raw.advance,
        Header.code,List.getElem?_cons_zero,Option.map_some,Raw.fetch,Bool.and_false,
        Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have b : Ran p f y (cleared m) z u := by
    apply a.next (a := {})
    · exact loop ok h
    · intro live
      simp only [x,atSender,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Header.code,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
        Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have middle : Ran p f s (cleared m) z u := by
    apply b.next (a := {})
    · rfl
    · intro live
      simp only [y,atSender,Raw.step,Raw.dispatch,Raw.phaseStep] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have e : Ran p f t (enabled m) z u := by
    apply middle.next (a := {})
    · exact compare ok
    · intro live
      simp only [s,atSender,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,
        Header.head,List.getElem?_cons_zero,Option.map_some,Raw.fetch,Bool.and_false,
        Bool.false_eq_true,if_false] at live ⊢
      split
      · rename_i over; rw [if_pos over] at live; contradiction
      · rfl
    · rfl
  have left : Ran p f g (enabled m) z u := e.next (a := {}) rfl (fun _ => rfl) rfl
  exact left.next (a := {condition := true}) (taken ok) (fun _ => rfl) rfl

theorem sendCost (ok : Input p f m k) (start : c.live = Raw.start Raw.machine 5 h.code)
    (bound : cert p 24 10 h.sent = true) (run : Ran p f c m z u) :
    c.ticks + 14 ≤ z.ticks := by
  obtain ⟨_,path⟩ := enters ok start run
  exact lower (c := atSender c 4 h.sent) (need := 10) bound path

#print axioms enters
#print axioms sendCost
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
