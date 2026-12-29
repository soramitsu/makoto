import HostCellPrefixVisit

/-! The short-circuit guard consumes six ticks to enter another
    nonempty visit and five ticks to leave on an exhausted slice.
    Popping completed blocks uses no extra clock allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {o : Parser.Result}
    {lower : List (Raw.Frame Raw.Window)} {n t i : Nat} {m v : Mem}
    {h : Layout} {xs : List Int} {k j : Tail}

variable {first : Bool}

def guardAt (h : Layout) (first : Bool) : Tail := .loop h.frame.loop .top first :: h.frame.outer
def head (h : Layout) (i : Nat) : Tail := .block ⟨h.frame.head,i⟩ :: h.frame.guardAt

theorem compare (ok : Index p f m xs i) (run : At p f o lower t (guardAt h first) m)
    (enough : t+3 ≤ 64) :
    ∃ u, At p f o lower (t+3) (head h 2) u ∧ Index p f u xs i ∧
      slot u 4 = some (bit (decide (i < xs.length))) := by
  unfold guardAt at run
  have one := run.top (by omega)
  have two := one.advance (by omega) (ok.measure ok.bytes) rfl (fun _ _ => rfl)
  have measured := ok.keep (by decide : 2 < 3) (EchoReceive.numberFree xs.length .Usize)
  have saved := ok.here (by decide : 2 ≤ 3) (by decide) (word xs.length)
  have three := two.advance (by omega)
    (measured.less measured.value saved (by decide : 2 ≤ 4) (by decide)) rfl (fun _ _ => rfl)
  exact ⟨_,three,measured.keep (by decide) (bitFree _),measured.here (by decide) (by decide) _⟩

theorem accept (ok : Index p f m xs i) (run : At p f o lower t (guardAt h first) m)
    (inside : i < xs.length) (small : i < 4096) (enough : t+6 ≤ 64) :
    ∃ u, At p f o lower (t+6) (mid h 0) u ∧ Index p f u xs i := by
  obtain ⟨a,checked,s,bit4⟩ := compare ok run (by omega)
  unfold head at checked
  rw [decide_eq_true inside] at bit4
  have branch := checked.choose (by omega) (s.choose bit4 h.frame.yes h.no) rfl
  have test := s.less s.value s.limit (by decide : 2 ≤ 6) (by decide)
  rw [decide_eq_true small] at test
  have next := branch.advance (by omega) test rfl (fun _ _ => rfl)
  have prior := s.keep (by decide : 2 < 6) (bitFree true)
  have flag := s.here (by decide : 2 ≤ 6) (by decide) (bit true)
  have kept := next.advance (by omega) (prior.accept flag) rfl (fun _ _ => rfl)
  have final := (kept.pop rfl).pop rfl
  have decision := prior.here (by decide : 2 ≤ 5) (by decide) (bit true)
  exact ⟨_,final.step rfl (decideHead decision) ⟨rfl,rfl⟩,prior.keep (by decide) (bitFree _)⟩

theorem decline (ok : Index p f m xs i) (run : At p f o lower t (guardAt h first) m)
    (endAt : xs.length = i) (enough : t+5 ≤ 64) :
    ∃ u, At p f o lower (t+5) h.frame.outer u ∧ Index p f u xs i := by
  obtain ⟨a,checked,s,bit4⟩ := compare ok run (by omega)
  unfold head at checked
  rw [decide_eq_false (by omega : ¬ i < xs.length)] at bit4
  have branch := checked.choose (by omega) (s.choose bit4 h.frame.yes h.no) rfl
  have kept := branch.advance (by omega) s.decline rfl (fun _ _ => rfl)
  have final := (kept.pop rfl).pop rfl
  have decision := s.here (by decide : 2 ≤ 5) (by decide) (bit false)
  exact ⟨_,final.step rfl (decideHead decision) ⟨rfl,rfl⟩,s.keep (by decide) (bitFree _)⟩

#print axioms compare
#print axioms accept
#print axioms decline
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
