import HostFlowWrapper
import HostPrefixProof

/-! Recover the four released postconditions for every allowed input,
    observation, tape and sufficiently large budget. The proof uses
    the generic selected-body rule and the actual decoded contract. -/
namespace Makoto.S1.HostLive.StaticFlow.Prefix
open Schema Raw.Full HostPrefix HostBuffers HostPrefix.Specification
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {key message domain out : Host.Bytes}
  {b : Raw.Budget} {limit : Bool} {n : Nat}

def head : Wrapper.Head := ⟨4,10,HostPrefix.args,0,1,span,span⟩

theorem recognized (h : Signature p f g) :
    Wrapper.recognize p HostPrefix.body = some head := by
  obtain ⟨tag,noCode⟩ := HostSignatures.bodyless h.builtin
  simp [HostPrefix.body,kind,retKind,Wrapper.recognize,Machine.marked,h.callee,
    tag,Wrapper.Head.kind,Wrapper.Head.body,Raw.Ceiling.scan,noCode,head]

private theorem fit (xs : Host.Bytes) (bound : xs.length < 2^64) :
    fits p false 64 (.Slice (.Int .U8)) (encode xs) = true :=
  Static.hasFits rfl (encodeSlice p xs bound)

theorem admissible (h : Signature p f g) (legal : Legal key message domain out) :
    Static.Admissible p f (values key message domain out) := by
  constructor
  · rw [h.params]; rfl
  · intro i v d arg decl
    rw [h.locals] at decl
    match i with
    | 0 | 1 | 2 | 3 =>
      simp [values,HostPrefix.locals] at arg decl
      subst v d
      first | exact fit _ legal.key | exact fit _ legal.message |
        exact fit _ legal.domain | exact fit _ legal.out
    | _+4 => simp [values] at arg
  · simp [values,encodeLive]
  · simp [values,encodeOwners]

def promise (key message domain out : Host.Bytes) (w : Effects.World) : Machine.VC.Contract :=
  fun _ f c m u v => c.ticks = 2 ∧ u = w ∧ ∃ bytes z,
    m.live.store = written key message domain bytes z ∧ v = number z .I64 ∧
    bytes.length = out.length ∧
    holds f.ensures ⟨integers message,integers out,integers bytes,z⟩

theorem decoded (h : Signature p f g) (decl : declares f = true)
    (legal : Legal key message domain out) (obs : Machine.Obs) (w : Effects.World) :
    ∀ c m u v, Wrapper.contract head (values key message domain out) obs w p f c m u v →
      promise key message domain out w p f c m u v := by
  rintro c m u v ⟨ticks,t,⟨s,a,first,ready,_,_,post,_,r,accepted,rfl,wrote⟩,rfl⟩
  rw [HostPrefix.entry h legal] at first
  cases first
  change prepare p f _ HostPrefix.kind = some a at ready
  rw [HostPrefix.prepared h legal] at ready
  cases ready
  have reply : Host.Admitted obs (requestAt key message domain out) (HostPrefix.initial out) r := accepted
  refine ⟨ticks,?_,_,r.status,?_,rfl,width reply,keeps decl (HostPrefix.contract reply)⟩
  · rw [post.1]
    change {w with history := w.history ++ []} = w
    simp
  · exact wrote

def check (p : Schema.Program) := Specification.check p && selection p [7]

theorem fromBytes {bs : List UInt8} (read : Raw.decodeAll bs = some p) (ok : check p = true)
    (legal : Legal key message domain out) (input : Calls.Oracle) (obs : Machine.Obs)
    (w : Effects.World) (depth : 0 < b.depth) (time : limit = false → 2 ≤ b.steps ∧ 24 ≤ n) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∃ f, p.fns[7]? = some f ∧ (∀ s, holds f.requires s ↔ 3 ≤ Seq.len s.message)) ∧
    Machine.VC.satisfies p 7 (values key message domain out) input obs w b n limit
      (promise key message domain out w) := by
  simp only [check,Specification.check,Bool.and_eq_true] at ok
  obtain ⟨⟨core,decl⟩,selected⟩ := ok
  obtain ⟨f,g,h⟩ := acceptsIff.mp core
  rw [h.caller] at decl
  change declares f = true at decl
  obtain ⟨unique,good⟩ := Wrapper.satisfiesFromBytes (input := input) (obs := obs) (w := w)
    read selected (by simp : 7 ∈ [7]) h.caller h.body (recognized h) (admissible h legal) depth time
  exact ⟨unique,⟨f,h.caller,needs decl⟩,Wrapper.consequence h.caller good (decoded h decl legal obs w)⟩

#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.Prefix
