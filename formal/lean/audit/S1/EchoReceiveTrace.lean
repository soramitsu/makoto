import EchoReceiveOps
import HostEngine

/-! A data trace on the host machine. The answer to the If selects
    either the break instruction or the count and buffer-size updates.
    The host call consumes exactly one choice from the incoming tape. -/
namespace Makoto.S1.Raw.Full.Goal.EchoReceive
open Schema HostLive HostBuffers
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def beginOps (span : Schema.Span) : List (Nat × StmtKind) :=
  [(10,.Let 10 remaining), (11,kind), (12,.Let 12 (.Use (.Copy 11))), (13,.Let 13 stop),
   (14,.If (.Copy 13) [⟨.Break 0,15,span⟩] [])]
def continueOps : List (Nat × StmtKind) :=
  [(16,.Let 14 (.Cast (.Copy 12) .Usize false)), (17,.Let 15 total),
   (18,.Assign ⟨5,[]⟩ (.Copy 15)), (19,.Let 16 (.Cast (.Copy 12) .U64 false))]

def path (span : Schema.Span) (exit : Bool) : List (Nat × StmtKind × Advice) :=
  ((beginOps span).map fun (n,k) => (n,k,if n == 14 then {condition := exit} else {})) ++
  ((if exit then [(15,StmtKind.Break 0)] else continueOps).map fun (n,k) => (n,k,({} : Advice)))

inductive Trace (p : Schema.Program) {obs : Machine.Obs} :
    List (Nat × StmtKind × Advice) → Machine.Memory obs → Machine.Memory obs → Prop
  | done (m) : Trace p [] m m
  | step {site k a ks m t out}
      (run : Machine.perform p m k = .ok ⟨t,a,none⟩)
      (next : Trace p ks t out) : Trace p ((site,k,a)::ks) m out

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s t : Store}
  {fd : Int} {bs : Host.Bytes} {u : Nat} {obs : Machine.Obs} {rs : Machine.Tape obs}
  {w : Effects.World} {k : StmtKind} {a : Advice}

structure Caller (p : Schema.Program) (f : Func) (m : Calls.State) : Prop where
  fn : p.fns[7]? = some f
  active : m.live.fid = 7
  views : m.live.views = []
  types : declared p f = true

def plain : StmtKind → Bool
  | .Let .. | .If .. | .Break .. => true
  | _ => false

theorem ordinary (who : Caller p f m) (localOp : plain k = true)
    (ran : Full.perform f s k = .ok ⟨t,a,none⟩) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ k = .ok ⟨⟨Machine.put m t,w,rs⟩,a,none⟩ := by
  cases k <;> try contradiction
  all_goals
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,Calls.perform,
      who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside,ran]
    simp [require,Machine.ordinary,pure,Except.pure]

theorem assignment (who : Caller p f m) (h : Free s)
    (here : s.locals[15]? = some (number u .Usize)) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Assign ⟨5,[]⟩ (.Copy 15)) =
      .ok {data := ⟨Machine.put m (put s 5 (number u .Usize)),w,rs⟩} := by
  have decl := who.types
  simp only [declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨d,found,mutable,localId⟩ := decl.1.1.1.2
  have writable : Calls.writable f 5 = true := by
    rw [Calls.writable,List.getElem?_eq_none localId,found]
    exact mutable
  simp [Machine.perform,Machine.marked,Machine.ordinary,Machine.put,Calls.perform,who.active,
    who.fn,must,bind,Except.bind,who.views,Calls.inside,Calls.write,require,writable,
    copy here (numberLive ..) (numberFree ..),set h (by decide : 5 ≤ 16) (numberLive ..),
    pure,Except.pure]

theorem receive (who : Caller p f m) (input : InputsOK s fd bs u)
    (w : Effects.World) (rs : Machine.Tape obs) :
    let a := site fd bs u
    let r := (rs 0 a).val
    let t := output fd bs u r
    let out := HostLive.write (space s u) 11 (some 4) t
    Machine.perform p ⟨Machine.put m (space s u),w,rs⟩ kind =
      .ok {data := ⟨Machine.put m out,Host.charge a.call.op w,Machine.tail rs⟩} ∧
    Written (space s u) 11 (some 4) bs t out ∧
    Received (integers bs) u r (integers t.buf) := by
  intro a r t out
  have prep := checked who.types input
  have marked : Machine.marked p kind = true := by
    have decl := who.types
    simp only [declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
    obtain ⟨_,g,found,⟨op,_⟩,_⟩ := decl
    simp [Machine.marked,kind,found,(HostDispatch.metadataIff.mp op).1]
  have call : Machine.check p (Machine.put m (space s u)) kind = some (f,a) := by
    simp [Machine.check,Machine.put,who.active,who.fn,prep,Machine.writable,who.views,guard,a]
  have ran : HostLive.step p f kind obs (space s u) w r = some (out,Host.charge a.call.op w) :=
    (completed prep).mpr ⟨(rs 0 a).property,rfl,rfl⟩
  refine ⟨?_,(HostLive.safe prep ran).store,window input.ready (rs 0 a).property⟩
  rw [Machine.perform,if_pos marked]
  simp only [call]
  change (match HostLive.step p f kind obs (space s u) w r with
    | none => .error .invalid
    | some (out,w) => .ok {data := ⟨Machine.put (Machine.put m (space s u)) out,w,Machine.tail rs⟩} : X (Machine.Change obs)) = _
  rw [ran]
  rfl

theorem freeAfter {old : Host.Bytes} {o : Host.State} (before : Free s)
    (done : Written s 11 (some 4) old o t) : Free t := by
  refine ⟨by rw [done.length]; exact before.width,?_⟩
  intro i v hv
  have h := congrArg (fun xs => xs[i]?) done.perLocal
  simp only [List.getElem?_map,hv,Option.map_some] at h
  obtain ⟨x,found,eq⟩ := Option.map_eq_some_iff.mp h.symm
  exact eq.symm.trans (before.owners i x found)

#print axioms receive
end Makoto.S1.Raw.Full.Goal.EchoReceive
