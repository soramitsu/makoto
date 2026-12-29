import GateEntryResult

/-! Segments of the Gate execution on a *given* adaptive oracle. In particular
    the host edge reads the exact live buffer. No extension or choice of
    replacement oracle is allowed when connecting successive segments. -/
namespace Makoto.S1.GateRaw.Entry.Fixed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {obs : Obs}
  {c d e : Node} {v : GateRaw.Answer} {tape mid tail : Machine.Tape obs}
  {s : Store} {a : Host.State}

def Segment (p : Schema.Program) (f : Func) (c : Node) (tape : Machine.Tape obs)
    (d : Node) (tail : Machine.Tape obs) (v : GateRaw.Answer) : Prop :=
  ∃ (ds : Drive.Events obs) (bound : Nat), ∀ steps fuel, bound ≤ steps → Drive.Finishes p d v →
    Drive.run p f c tape steps (ds.length+fuel) =
      Drive.push ds (Drive.continuation p f d tail steps fuel v)

theorem Segment.thenDo (first : Segment p f c tape d mid none)
    (next : Segment p f d mid e tail v) : Segment p f c tape e tail v := by
  obtain ⟨xs,j,before⟩ := first
  obtain ⟨ys,k,after⟩ := next
  refine ⟨xs ++ ys,max j k,fun steps fuel room ok => ?_⟩
  rw [List.length_append,Nat.add_assoc,before steps _ (Nat.le_trans (Nat.le_max_left _ _) room)
    (fun _ bad => by contradiction),Drive.continuation,
    after steps _ (Nat.le_trans (Nat.le_max_right _ _) room) ok]
  simp [Drive.push,List.foldr_append]

/-- A segment consuming no replies cannot change its tape, even at
    hypothetical request sites that the execution never visits. -/
theorem unchanged (h : Typed.Decl p f g sp gp) (hosts : Drive.bodyless p = true)
    (path : Typed.Walk p f obs c d v) (same : c.stream = d.stream)
    (tape : Machine.Tape obs) : Segment p f c tape d tape v := by
  obtain ⟨input,ds,bound,feeds,run⟩ := Drive.realize h.main hosts path tape
  obtain ⟨used,eq,shift⟩ := feeds.suffix
  have len : used.length = 0 := by
    have size := congrArg List.length eq
    rw [same,List.length_append] at size
    omega
  have ident : input = tape := funext (fun i => by simpa only [len,Nat.add_zero] using shift i)
  subst input
  exact ⟨ds,bound,run⟩

theorem request (h : Typed.Decl p f g sp gp) (live : LoopStore s a)
    (ty : Typed.Typed p f s) (n : Nat) (w : World) (tape : Machine.Tape obs) :
    let b := change a (current a tape)
    let t := HostLive.write s 1 (some 0) b
    LoopStore t b ∧ Typed.Typed p f t ∧ t.locals[1]? = some (number b.status .I64) ∧
      Segment p f (atMain (atCall sp) n s w []) tape
        (atMain (.block (rest sp) :: inLoop sp) (n+1) t (Host.charge .random w) [])
        (Machine.tail tape) none := by
  have place := live.ready h.toShape
  have check : Machine.check p (frame s) GateLive.kind = some (f,GateLive.site a.buf) := by
    simp [Machine.check,frame,h.main,place,Machine.writable,guard]
  have done := (GateLive.round place live.one (allowed a tape) w).1
  have eff := Machine.host (rs := tape) (w := w) check done
  obtain ⟨next,typed,status,_⟩ := Typed.host (rs := []) (n := n) (w := w) h live ty (allowed a tape)
  let b := change a (current a tape)
  let t := HostLive.write s 1 (some 0) b
  let c := control (atCall sp) n
  let z := control (.block (rest sp) :: inLoop sp) (n+1)
  let start : Machine.Memory obs := ⟨frame s,w,tape⟩
  let stop : Machine.Memory obs := ⟨frame t,Host.charge .random w,Machine.tail tape⟩
  have ctrl : Advances p {} c z none := by
    obtain ⟨g,found,noBody⟩ := h.host
    refine Typed.advance (op := .next) ?_ rfl (fun _ => rfl)
    simp [GateLive.kind,Raw.plan,Raw.invoke,found,noBody]
  refine ⟨next,typed,status,[⟨stop,{},none⟩],c.ticks+1,fun steps fuel room _ => ?_⟩
  have act : effectAt Raw.source (Machine.engine obs) p f start c.live.stack =
      .ok ⟨stop,{},none⟩ := eff
  have shape : (Machine.engine obs).shape p f stop = true := Typed.frameShape h typed
  have stat : (Raw.step Raw.source p ⟨steps,2⟩ {} c).status = .running :=
    congrArg Prod.fst (ctrl steps room)
  have go : (Raw.step Raw.source p ⟨steps,2⟩ {} c).state = z :=
    congrArg Prod.snd (ctrl steps room)
  have free := unspent (.inl stat)
  change drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ (1+fuel) c start = _
  rw [Nat.add_comm,drive]
  simp only [free,Bool.false_eq_true,ite_false,act,shape,ite_true,stat,go]
  rfl

end Makoto.S1.GateRaw.Entry.Fixed
