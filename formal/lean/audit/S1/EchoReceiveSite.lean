import EchoReceive

/-! The original declarations and actual argument evaluation of recv.
    Shared handles are held outside the ordinary store. The ticket guard
    allows range records left by earlier iterations. -/
namespace Makoto.S1.Raw.Full.Goal.EchoReceive
open Schema HostLive HostBuffers
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def localType (f : Func) (i : Nat) (t : Schema.Ty) :=
  f.locals[i]?.any fun d => !d.ghost && decide (d.ty = t)

def declared (p : Schema.Program) (f : Func) :=
  decide (readArg p f ⟨[],[],[]⟩ (.Value (.Const (.Int "18446744073709551615" .U64))) =
    some (.scalar .U64 18446744073709551615)) &&
  localType f 0 (.Int .I64) && localType f 4 (.Array (.Int .U8) 4096) &&
  localType f 5 (.Int .Usize) && localType f 10 (.Int .Usize) &&
  (f.locals[5]?.any fun d => d.isMutable && decide (5 ≥ f.params.length)) &&
  resultSlot f 11 && independent f args 11 (some 4) &&
  p.fns[29]?.any fun g => decide (HostDispatch.metadata g = some .Recv) &&
    HostSignatures.accepts .Recv g && g.effects.all (fun e => f.effects.contains e)

def put (s : Store) (l : Nat) (v : Full.Value) : Store :=
  {s with locals := s.locals.set l v, tickets := s.tickets.filter (·.dst != l)}

def space (s : Store) (u : Nat) := put s 10 (number (4096-u : Nat) .Usize)

structure Free (s : Store) : Prop where
  width : 16 < s.locals.length
  owners : ∀ (l : Nat) (v : Full.Value), s.locals[l]? = some v → v.owners = []

structure InputsOK (s : Store) (fd : Int) (bs : Host.Bytes) (u : Nat) : Prop extends Free s where
  socket : s.locals[0]? = some (number fd .I64)
  signed : Data.inRange .I64 fd = true
  array : s.locals[4]? = some (HostLive.encode bs)
  used : s.locals[5]? = some (number u .Usize)
  ready : EchoBuffer.Ready (integers bs) u
  slot : available s 11 = true
  tickets : clear s 11 (some 4) = true

variable {p : Schema.Program} {f : Func} {s : Store} {fd : Int} {bs : Host.Bytes} {u l i : Nat}
  {v : Full.Value}

theorem putAt (h : Free s) (le : i ≤ 16) (v : Full.Value) : (put s i v).locals[i]? = some v := by
  have := h.width
  simp [put,show i < s.locals.length by omega]

theorem putOther (ne : i ≠ l) : (put s i v).locals[l]? = s.locals[l]? := by simp [put,ne]

theorem Free.put (h : Free s) (i : Nat) (owner : v.owners = []) : Free (EchoReceive.put s i v) := by
  refine ⟨by simpa [EchoReceive.put] using h.width,?_⟩
  intro l x found
  by_cases same : i = l
  · subst l
    simp [EchoReceive.put,List.getElem?_set] at found
    exact found.2 ▸ owner
  · rw [putOther same] at found
    exact h.owners _ _ found

private def intValue : Full.Value → Option (IntTy × Int)
  | .node (.number z t) [] => do
    guard (Data.inRange t z)
    return (t,z)
  | _ => none

private def copied (f : Func) (s : Store) (l : Nat) : Option Actual := do
  let (t,z) ← (do
    let d ← f.locals[l]?
    let x ← s.locals[l]?
    let (t,z) ← intValue x
    guard (d.ghost = false ∧ d.ty = .Int t)
    return (t,z))
  return .scalar t z

theorem readWord {z : Int} {t : IntTy} (decl : localType f l (.Int t) = true)
    (slot : s.locals[l]? = some (number z t)) (ok : Data.inRange t z = true) (p : Schema.Program) :
    readArg p f s (.Value (.Copy l)) = some (.scalar t z) := by
  simp only [localType,Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at decl
  obtain ⟨d,found,ghost,ty⟩ := decl
  change copied f s l = _
  simp [copied,intValue,found,slot,number,ok,ty,ghost,guard]

theorem extent {u : Nat} (bound : u ≤ 4096) : Data.inRange .Usize u = true := by
  apply (Full.rangeEq ..).mpr
  simp only [Full.Fits,Data.signed,Data.bits,Bool.false_eq_true,if_false]
  omega

theorem checked (decl : declared p f = true) (input : InputsOK s fd bs u) :
    prepare p f (space s u) kind = some (site fd bs u) := by
  simp only [declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨literal,sock⟩,buf⟩,used⟩,size⟩,_⟩,dst⟩,apart⟩,g,found,⟨op,sig⟩,effects⟩ := decl
  have h0 := readWord sock ((putOther (i := 10) (v := number (4096-u : Nat) .Usize)
      (by decide : 10 ≠ 0)).trans input.socket) input.signed p
  have width : bs.length = 4096 := by simpa only [integers,List.length_map] using input.ready.sized
  have buf' : ByteLocal f (space s u) 4 bs := by
    simp only [localType,Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at buf
    obtain ⟨d,atSlot,ghost,ty⟩ := buf
    exact ⟨(putOther (by decide : 10 ≠ 4)).trans input.array,by omega,
      d,atSlot,ghost,.inr (by rw [width]; exact ty)⟩
  have h4 := readWhole buf' p
  have h5 := readWord used ((putOther (i := 10) (v := number (4096-u : Nat) .Usize)
      (by decide : 10 ≠ 5)).trans input.used) (extent input.ready.fits) p
  have h10 := readWord size (putAt input.toFree (by decide : 10 ≤ 16) (number (4096-u : Nat) .Usize))
    (extent (Nat.sub_le ..)) p
  have deadline : readArg p f (space s u) (.Value (.Const (.Int "18446744073709551615" .U64))) =
      some (.scalar .U64 18446744073709551615) := literal
  have hs : args.mapM (readArg p f (space s u)) = some (site fd bs u).actuals := by
    unfold space at *
    simp only [args,List.mapM_cons,h0,h4,h5,h10,deadline,List.mapM_nil]
    rfl
  have avail : available (space s u) 11 = true := by
    unfold available space
    rw [putOther (by decide : 10 ≠ 11)]
    exact input.slot
  have clean : clear (space s u) 11 (some 4) = true :=
    List.all_eq_true.mpr fun _ mem => List.all_eq_true.mp input.tickets _ (List.mem_filter.mp mem).1
  have types : (site fd bs u).actuals.map Actual.param = HostSignatures.params .Recv := rfl
  have sel : selectOutput (site fd bs u).actuals = some (some 4,bs) := rfl
  simp at effects
  simp [prepare,inspect,kind,found,op,sig,dst,avail,hs,types,sel,apart,clean,guard]
  rw [if_pos effects]
  rfl

#print axioms checked
end Makoto.S1.Raw.Full.Goal.EchoReceive
