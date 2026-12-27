import EchoInnerSlots

/-! Only the checked range adds tickets. All three local paths leave
    both host destinations unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Inner
open Schema Raw Full Goal EchoFrameCall
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {m : Calls.State}
  {a : Spans} {j l : Schema.Span} {s t mid : Store} {obs : Machine.Obs} {w z : IOState obs}
  {xs ys : List Int} {fd : Int} {acc k u sent fuel : Nat}
  {b : Budget} {base : Meaning} {out : EchoBuffer.Result (IOState obs)}
  {x y : Machine.Memory obs} {op : StmtKind} {act : Advice}

structure Ranges (f : Func) : Prop where
  lo : TicketTypes.slot f 20
  hi : TicketTypes.slot f 21

theorem Ranges.returned (h : Ranges f) (s : Store) (u k : Nat) :
    Preserves f s (EchoFrameCall.returned s u k) := by
  have start := (Preserves.refl f s).put 19 (bit (decide (0 < u))) (by decide) (by decide)
  have pair := (start.put 20 (number 0 .Usize) (by decide) (by decide)).put 21
    (number u .Usize) (by decide) (by decide)
  have measured : Preserves f s (awaitFrame s u) := by
    refine ⟨pair.width,pair.receive,pair.close,?_⟩
    intro typed t mem
    change t ∈ [Data.Ticket.mk 4 [] 20 4096 0,Data.Ticket.mk 4 [] 21 4096 u] ++
      (EchoReceive.put (EchoReceive.put (headState s u) 20 (number 0 .Usize)) 21 (number u .Usize)).tickets at mem
    simp only [List.cons_append,List.nil_append,List.mem_cons] at mem
    rcases mem with rfl|rfl|mem
    · exact h.lo
    · exact h.hi
    · exact pair.typed typed _ mem
  exact measured.put 22 _ (by decide) (by decide)

theorem Framed.preserves (h : Framed p frame m a s t w xs u k) (who : EchoReceive.Caller p f m)
    (range : Ranges f) : Preserves f s t := by
  refine (range.returned s u k).trans (preservePath ?_ ?_ h.branch)
  · change p.fns[m.live.fid]? = some f
    rw [who.active,who.fn]
  · unfold path
    split
    · rfl
    split <;> rfl

theorem Count.preserves {v : Full.Value} (h : Count p sender m j l fd base b fuel w z t mid xs u k sent acc v)
    (who : EchoReceive.Caller p f m) : Preserves f t mid := by
  have ret : Preserves f t (EchoFrameCall.restored t v sent) :=
    (((Preserves.refl f t).put 26 Full.empty (by decide) (by decide)).put 26 v
      (by decide) (by decide)).put 27 _ (by decide) (by decide)
  refine ret.trans (preservePath ?_ ?_ h.update)
  · change p.fns[m.live.fid]? = some f
    rw [who.active,who.fn]
  · cases decide (sent < k) <;> rfl

theorem Moved.preserves (h : Moved p shift m mid t z xs ys u k)
    (who : EchoReceive.Caller p f m) : Preserves f mid t := by
  have ret : Preserves f mid (EchoWriteback.finish mid ys) :=
    ((Preserves.refl f mid).put 4 _ (by decide) (by decide)).put 4 _ (by decide) (by decide)
  refine ret.trans (preservePath ?_ rfl h.advance)
  change p.fns[m.live.fid]? = some f
  rw [who.active,who.fn]

theorem Steps.preserves (trace : Steps p frame sender shift m a j l fd base b fuel s w xs u acc t out)
    (who : EchoReceive.Caller p f m) (range : Ranges f) : Preserves f s t := by
  induction trace with
  | empty => exact (Preserves.refl ..).put 19 _ (by decide) (by decide)
  | wait h | full h => exact h.preserves who range
  | short h sent _ => exact (h.preserves who range).trans (sent.preserves who)
  | next h sent move _ ih =>
    exact (h.preserves who range).trans ((sent.preserves who).trans ((move.preserves who).trans ih))

#print axioms Steps.preserves
end Makoto.S1.HostLive.StaticFlow.Worker.Inner
